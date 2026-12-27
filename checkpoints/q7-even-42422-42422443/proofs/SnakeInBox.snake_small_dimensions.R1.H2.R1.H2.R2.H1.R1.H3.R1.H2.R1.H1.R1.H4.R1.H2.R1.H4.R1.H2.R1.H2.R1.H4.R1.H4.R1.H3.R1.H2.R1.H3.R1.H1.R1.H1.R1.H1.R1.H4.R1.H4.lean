import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s25361 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 88255274414894044227608610) (lf 864776894657429532) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7047159817) (lf 927853679062138956) (lf 7047159817) (lf 7047159817)) (node (lf 7584211023) (lf 891789699013197836) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3506557) (lf 2885902347) (lf 2885902347)) (node (lf 11745452175) (lf 5637505064) (lf 11745452175) (lf 11745452175)) (node (lf 102157552558725185994768402) (lf 891789698409218060) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 7305712384087305895972) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 7084360451406527102992) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 837768490630152236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990912328639266970) (lf 120953259155548) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9445872513900345131228) (lf 1098976173398753330) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 95663149137944) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 7084369478396991160372) (lf 68723839311931) (lf 68723839311931)) (node (lf 1941733) (lf 7453313342881852227592) (lf 1941733) (lf 1941733)) (lf 3293461))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 7896017197248293535772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053955576194228362) (lf 1135020364117213262) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8657969261) (lf 738671706776043540) (lf 8657969261) (lf 8657969261))) (node (node (lf 42334217805837) (lf 1080976071694614604) (lf 42334217805837) (lf 42334217805837)) (node (lf 131954281660560) (lf 1080962874132037672) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 860278799299035172) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955257345633878072) (lf 7969885242734605287460) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 83418980840616371454885892) (lf 927820693713305616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 102260219002924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839352759550854397980) (lf 8707493781512778776584) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105595) (lf 120953259130940) (lf 2105595) (lf 2105595))) (node (node (lf 990878240020267148) (lf 918839882200645656) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570745373) (lf 8855364995867386429492) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121032807) (lf 891787499989942280) (lf 8121032807) (lf 8121032807)) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378440740) (lf 8043645193033766928412) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 130306960629963) (lf 1135026961187029076) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846315699) (lf 9002812830075578630164) (lf 16846315699) (lf 16846315699))) (node (node (lf 918820095555379332) (lf 79170474541072) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339638579237) (lf 1135012667535654952) (lf 31339638579237) (lf 31339638579237)) (node (lf 972895731106496662) (lf 972882534013272102) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389615707) (lf 828753594928267302) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 819740897712504856) (lf 14429642899) (lf 14429642899)) (node (lf 31339638497305) (lf 113255335444524) (lf 31339638497305) (lf 31339638497305)) (node (lf 17248788697) (lf 6272631650169745866760) (lf 17248788697) (lf 17248788697)) (node (lf 8657969217) (lf 8707854110164899299410) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 1080977167783411736) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705568800) (lf 8043744286519220420662) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 9003074032256896827400) (lf 15906726091) (lf 15906726091)) (lf 3309867))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403964965) (lf 963856087936303132) (lf 59926403964965) (lf 59926403964965)) (node (lf 130855776895118) (lf 134153237332063) (lf 130855776895118) (lf 130855776895118)) (node (lf 139104664461493) (lf 945837292588253204) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187857) (lf 810727101253877776) (lf 1187857) (lf 1187857)) (node (lf 64325524299813) (lf 138546787287080) (lf 64325524299813) (lf 64325524299813)) (node (lf 16644776150) (lf 990900776048754758) (lf 16644776150) (lf 16644776150)) (node (lf 68727329366109) (lf 93465468174378) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 131948911853592) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 1135039055815114796) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 7748380183268449107976) (lf 1876131) (lf 1876131)) (lf 3260675)) (node (node (lf 12953329809) (lf 85764860084252) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 927847081992372288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016382146554406048989228) (lf 7969741114352389636108) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473719)))) (node (node (node (node (lf 90119) (lf 3260747) (lf 90119) (lf 90119)) (node (lf 98967120789636) (lf 963856087935975452) (lf 98967120789636) (lf 98967120789636)) (node (lf 50032947060747) (lf 981896874993287244) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194343) (lf 8117513225325939146764) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 136347495268392) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 990868890211549196) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 828752495416639524) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 8043591143241168617488) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 963869282075574316) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1099008059235991647) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 1098979471933276216) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663780156267462668) (lf 98961684070424) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 9297996781644673400884) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876133) (lf 828737105206640648) (lf 1876133) (lf 1876133)) (lf 3424537))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 7084369465202851627036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241755211) (lf 8855419053356566134862) (lf 6241755211) (lf 6241755211)) (node (lf 140753663541484) (lf 8117306064141126238228) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 81000834017453136398098442) (lf 981902377450422358) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32439150206995) (lf 918834384642424872) (lf 32439150206995) (lf 32439150206995)) (node (lf 1761367) (lf 909817291058266148) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 8117513238520078680100) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85771907383428) (lf 963849490866536464) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813353) (lf 918839882200645676) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853149) (lf 6272559592575707807752) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 7748542346939895201862) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 1080969471201902616) (lf 270351) (lf 270351)) (node (lf 516155) (lf 1116991671688134708) (lf 516155) (lf 516155)) (node (lf 8121098345) (lf 8707773004689676255240) (lf 8121098345) (lf 8121098345)) (lf 3195173))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 7600977378459460927516) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738445) (lf 8855419057754612645974) (lf 14832738445) (lf 14832738445)) (node (lf 68727597867093) (lf 828743702276407316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154239495) (lf 1116971880478343184) (lf 3154239495) (lf 3154239495)) (node (lf 33538661834773) (lf 981896874993221672) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777753) (lf 1098983323579875366) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 1062940778772791334) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 85767544340504) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023593) (lf 1135020364117164076) (lf 66524816023593) (lf 66524816023593)) (node (lf 14765719712) (lf 7305649318299359805448) (lf 14765719712) (lf 14765719712)) (node (lf 17249050817) (lf 990910672257384536) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564823) (lf 119852807913496) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 8855301948771138011194) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 7748299120674179547148) (lf 16846250187) (lf 16846250187)) (lf 3457325))) (node (node (node (lf 1677860873) (lf 3408249) (lf 1677860873) (lf 1677860873)) (node (lf 33538124849165) (lf 8855401011470265925660) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231057) (lf 860278797419986952) (lf 5302231057) (lf 5302231057)) (node (lf 1117027414004498612) (lf 1098959680724336660) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956873) (lf 1116971880478474256) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 1117012562409111592) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357961242) (lf 945866978798223434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 891806191687614506) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 100059182366744) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 9150395804158429397038) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 6789167505832317108232) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 319523) (lf 864776894657396764) (lf 319523) (lf 319523)) (node (lf 117661570228358) (lf 9150512907644345892928) (lf 117661570228358) (lf 117661570228358)) (node (lf 139104396091627) (lf 765688909446594572) (lf 139104396091627) (lf 139104396091627)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3260753) (lf 1106053) (lf 1106053)) (node (lf 1026919682161262724) (lf 1134992876326191132) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233316286277107722) (lf 8043744298613848326220) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 972854492306014220) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 918823943845543952) (lf 13624500363) (lf 13624500363)) (node (lf 12953444497) (lf 95663149137960) (lf 12953444497) (lf 12953444497)) (node (lf 133055538421906) (lf 81370236289044) (lf 133055538421906) (lf 133055538421906)) (node (lf 2039929) (lf 9002839860469435924516) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 819734302656217104) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957927) (lf 864791188308672556) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 6272523563778688778248) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056879) (lf 972878681561825336) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230797) (lf 1116991671687872536) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977629) (lf 8043645206227906461748) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449927719) (lf 909801896486076424) (lf 7449927719) (lf 7449927719)) (lf 3375389))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 7527109337371195686940) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710733) (lf 9298239990318203011150) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 747678906030800916) (lf 7718199347) (lf 7718199347))) (node (node (lf 112709673787531) (lf 1117012562409111619) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945179827) (lf 1135007169977434152) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215151126) (lf 90166933577764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284696) (lf 972867686445547556) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 98966516703364) (lf 8043744265628499492880) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953558553) (lf 981890277923356716) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353229) (lf 7305577260705321746440) (lf 16980353229) (lf 16980353229)) (node (lf 2023615) (lf 8707809067571555745862) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 963882476215304216) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 9150666023434607001652) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 8707809033486695284744) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 8855355975473992138780) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 9150666044325327929434) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 81370840268820) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745239183) (lf 6641530507245635469328) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 113255335444520) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901719) (lf 97863514972210) (lf 8120901719) (lf 8120901719)) (node (lf 16846315707) (lf 945847188192903206) (lf 16846315707) (lf 16846315707))) (node (node (lf 84626873552489231146975240) (lf 2953117720) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297269) (lf 138546787287084) (lf 136901614297269) (lf 136901614297269)) (node (lf 876645) (lf 8117306057544056471560) (lf 876645) (lf 876645)) (lf 2105585)) (node (node (lf 2214830097) (lf 981902372551442456) (lf 2214830097) (lf 2214830097)) (node (lf 1867980) (lf 1080966172667183162) (lf 1867980) (lf 1867980)) (node (lf 68727060930667) (lf 6125057699778824273932) (lf 68727060930667) (lf 68727060930667)) (lf 3440943))) (node (node (node (lf 79174032212100) (lf 3539321) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532865973856059428) (lf 9298239962830412316700) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 925773) (lf 945830694914506760) (lf 925773) (lf 925773)) (node (lf 8121147507) (lf 747687705076613156) (lf 8121147507) (lf 8121147507))) (node (node (lf 720655664502898824) (lf 864770297587662864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 99517816152213) (lf 1135043453861691432) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003542139091) (lf 1098989367538212938) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852565098911132447113276) (lf 1062942977796407338) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627467) (lf 113254932512792) (lf 12550627467) (lf 12550627467)) (node (lf 855786745484361882) (lf 927837186387722286) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 765686710423339016) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 1368227) (lf 981870486713860124) (lf 1368227) (lf 1368227)) (node (lf 729159) (lf 1116998268757901376) (lf 729159) (lf 729159)) (node (lf 139104396091597) (lf 828739304229896204) (lf 139104396091597) (lf 139104396091597)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 6862999529118679597084) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813212455051) (lf 963883575726997582) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855513644349823500462) (lf 1062926485121990668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 85766403620892) (lf 24740957921293) (lf 24740957921293)) (node (lf 12886327440) (lf 918833285130780712) (lf 12886327440) (lf 12886327440)) (node (lf 64327135158293) (lf 972858889748545556) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 90166933291044) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801155093) (lf 918813494458548240) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 1080963973643681836) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995575837) (lf 7453115184498247565320) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007711) (lf 111057654333500) (lf 1007711) (lf 1007711))) (node (node (lf 720662262378037388) (lf 981884780365135896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723839311901) (lf 8855355988668131672116) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 74773770502152) (lf 16577781959) (lf 16577781959)) (lf 3490077))) (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (node (lf 57728185999397) (lf 7527136358968959959068) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285601153036) (lf 1117010363385823316) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662515) (lf 801722101559345172) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 810727101253746704) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061900174174208146) (lf 918839882200645672) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748119) (lf 860288695038050342) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315055288) (lf 1062939679261524004) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5838675991) (lf 9298239956233342550032) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 927853678659469356) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135028616763637916) (lf 666607518621007880) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067569) (lf 1062960569982451786) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 1135019264605519896) (lf 1319067) (lf 1319067)) (node (lf 11806208975238779568160) (lf 8043645207327418089526) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 8707836055084459556872) (lf 7315742763) (lf 7315742763)) (lf 3424553))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578863022218) (lf 7896134290838605381660) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 105014769737770) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576181) (lf 8707754996888236507156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 7895909104260166680592) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 1135020364117164072) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 6980100156) (lf 5973385241) (lf 5973385241)) (node (lf 9298289549712696230074) (lf 1098969576328986662) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210760) (lf 112155286634520) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1116998273120780468) (lf 1080983764853276716) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 106994141370981130044981282) (lf 6272640657369000624136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 4362346513) (lf 1117012562409111576) (lf 4362346513) (lf 4362346513)) (node (lf 15302492292) (lf 918839882737614912) (lf 15302492292) (lf 15302492292)) (node (lf 68727060930605) (lf 7305649320498383061004) (lf 68727060930605) (lf 68727060930605)) (lf 3326259))) (node (node (node (lf 9664798852) (lf 3391869) (lf 9664798852) (lf 9664798852)) (node (lf 11142328850567594852390) (lf 102258474057768) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1513271052682756112) (lf 1062924286098661384) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 7986798679) (lf 765702103586127908) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 1080943082922672144) (lf 5570207763) (lf 5570207763)) (node (lf 134702322458773) (lf 1080959575597105196) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003542139035) (lf 1098993765584724050) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067180253) (lf 972875381952970802) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 131948911886360) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 1116988373153251374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 801715507442368520) (lf 7852630117) (lf 7852630117)) (lf 3457297)) (node (node (lf 29140078370853) (lf 783712100156801052) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047012361) (lf 8855419045659984740416) (lf 7047012361) (lf 7047012361)) (node (lf 1135039063399416012) (lf 76972793757708) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3506497))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 918820090991181852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477237858288320520) (lf 8855365009061525962828) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 7584210991) (lf 8707754992490189996044) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3539325) (lf 5033517067) (lf 5033517067)) (node (lf 16040452267) (lf 117653515894824) (lf 16040452267) (lf 16040452267)) (node (lf 102158438002440724053245970) (lf 909804096918732812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 7969795170742057713700) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 7527082309176361648144) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 864790088797028396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126020867820241050) (lf 1098999263142862940) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153060609606975724) (lf 990893079265771576) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127537679366701088780) (lf 819754091852234776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064504365) (lf 7896026217641687826484) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676901) (lf 7748461248061741924360) (lf 15906676901) (lf 15906676901)) (lf 3326229))) (node (node (node (lf 729663413244969092) (lf 3408215) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1035927981531652258) (lf 8855247889082935050268) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053962173263995018) (lf 8043744299713359953998) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13577380161132323242088) (lf 7305649324896429572116) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 80999653353768227677749252) (lf 963883580894396494) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16107700368) (lf 1116991671687872552) (lf 16107700368) (lf 16107700368)) (node (lf 12544308438262711230546) (lf 860288694903832612) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775554777) (lf 891802893152731172) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99516339626131) (lf 7896134284241535614992) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 1080966172666970156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788972978204) (lf 9002641686692668473352) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105591) (lf 129749620686908) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489035404) (lf 927847081589604376) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 95507501207548606221221916) (lf 9150512901047276126260) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 66527500754985) (lf 8707754990291166740488) (lf 66527500754985) (lf 66527500754985)) (lf 3473695))) (node (node (node (lf 1220741) (lf 3211625) (lf 1220741) (lf 1220741)) (node (lf 10920940896786378440712) (lf 8855301932278463594524) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121509793849485) (lf 1117024657037197396) (lf 121509793849485) (lf 121509793849485)) (node (lf 16309182643) (lf 828743699323617300) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 963849490866044944) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 927853678659469352) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108004270019068054) (lf 990896932522786854) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8389615675) (lf 828753597881057318) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 864776894657298456) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119913) (lf 981897974504865836) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832836769) (lf 6567779555349635563528) (lf 14832836769) (lf 14832836769)) (node (lf 17249050873) (lf 1062964968028962898) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1117005965339246616) (lf 1269903) (lf 1269903)) (node (lf 12953526433) (lf 9150566945342316298294) (lf 12953526433) (lf 12953526433)) (node (lf 15906726059) (lf 6051198665889813790732) (lf 15906726059) (lf 15906726059)) (lf 3375405))) (node (node (node (lf 1677795335) (lf 3342709) (lf 1677795335) (lf 1677795335)) (node (lf 33538124898317) (lf 1080949679992766492) (lf 33538124898317) (lf 33538124898317)) (node (lf 130855776862350) (lf 630578720997998600) (lf 130855776862350) (lf 130855776862350)) (node (lf 1135043461982863588) (lf 8707809040083765051412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140957193) (lf 918813493921382416) (lf 1140957193) (lf 1140957193)) (node (lf 64325524299797) (lf 981902372551442472) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 108858631249990) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 1062942977796046890) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 136347495235608) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 1135043453861691436) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 747672311913824264) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 1319057) (lf 783712100156768284) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 7896134310629814681664) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630434348) (lf 747674510937079820) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3506487)))) (node (node (node (node (lf 155659) (lf 3293515) (lf 155659) (lf 155659)) (node (lf 125356406513826) (lf 981870486713892892) (lf 125356406513826) (lf 125356406513826)) (node (lf 99740291233317385855918146) (lf 1080976068271833164) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194319) (lf 945832894541742092) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 138546786959400) (lf 131403384971431) (lf 131403384971431)) (node (lf 133055538446547) (lf 76972794044428) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577781943) (lf 7969822192339821985828) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 8855247882485865283600) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1080962874132037676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294605) (lf 5460866824533992112136) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060609204256988) (lf 7969885253729721565240) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736230924) (lf 963869282075574296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860077) (lf 7600923348458071916596) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 8707691939896383438856) (lf 1892455) (lf 1892455)) (lf 3473689))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 7527091322972686172188) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315497035) (lf 9150566958536455831630) (lf 7315497035) (lf 7315497035)) (node (lf 1990771) (lf 738671709728833556) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017453136196747268) (lf 1080983764853276707) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 63225878470707) (lf 981884780365135912) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587207) (lf 945846088077295652) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283577) (lf 945846088681275428) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 98966516703378) (lf 981863889644453904) (lf 98966516703378) (lf 98966516703378)) (node (lf 31339772813337) (lf 927847081589604396) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766861) (lf 6567707497755597504520) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056431) (lf 8707773038774536716358) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 1116998268757737496) (lf 778273) (lf 778273)) (node (lf 516151) (lf 1135006070466052148) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 9002920909869565952008) (lf 66528037642281) (lf 66528037642281)) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (node (lf 32438747488267) (lf 918820091528314908) (lf 32438747488267) (lf 32438747488267)) (node (lf 15906480269) (lf 9150566962934502342742) (lf 15906480269) (lf 15906480269)) (node (lf 68727597867061) (lf 891794094777925652) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 1134986279256260624) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 1080976068271767592) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401685) (lf 990885382885965866) (lf 5973401685) (lf 5973401685)) (node (lf 16980599003) (lf 1098969576328626214) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 963856087935844376) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 117653516222508) (lf 66524816023577) (lf 66524816023577)) (node (lf 140752254075040) (lf 7453223270889304653832) (lf 140752254075040) (lf 140752254075040)) (node (lf 17249018097) (lf 1062968266563846232) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564815) (lf 131948912214040) (lf 1564815) (lf 1564815)) (node (lf 614467) (lf 9150449853951027707962) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 8117234002149041668108) (lf 16846250155) (lf 16846250155)) (lf 3522861))) (node (node (node (lf 2751602697) (lf 3424633) (lf 2751602697) (lf 2751602697)) (node (lf 59927477723173) (lf 9298122869240100470812) (lf 59927477723173) (lf 59927477723173)) (node (lf 925775) (lf 801715506838388744) (lf 925775) (lf 925775)) (node (lf 1135041812513980596) (lf 6272640672762163413028) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731940489) (lf 1134986279256391696) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 1135026961187029032) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357895706) (lf 972888576562495562) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 8707755008982864412714) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 102258474057752) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 819750795330633774) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 765686707470549000) (lf 1925283) (lf 1925283)) (lf 3178765)) (node (node (lf 352291) (lf 918820090991149084) (lf 352291) (lf 352291)) (node (lf 126457663250566) (lf 9298086860234290741312) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507057873101) (lf 8707628891700623392780) (lf 132507057873101) (lf 132507057873101)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 7527055294175667142684) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9150566957436944203852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 8707836057283482812428) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 89619862028304) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817455) (lf 1135002771930857512) (lf 16174817455) (lf 16174817455)) (node (lf 48933972369429) (lf 891794096455729172) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077785) (lf 891802890870947876) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29139004497941) (lf 8043645186436697161744) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 927841584031383596) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398229021) (lf 6789032397843495747592) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056863) (lf 1062950674377801784) (lf 1056863) (lf 1056863))) (node (node (lf 88521223348365) (lf 864791188308672536) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 9150449850652492824628) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 945830694041911304) (lf 6912794663) (lf 6912794663)) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3244381) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 8855274910680699322396) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628109) (lf 9298276019115222040654) (lf 7315628109) (lf 7315628109)) (node (lf 16577896691) (lf 7969741118750436147220) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 702640708586242064) (lf 86321394720901) (lf 86321394720901)) (node (lf 6863008549520194945170) (lf 918836583665713192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215052822) (lf 1098968476817285156) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284664) (lf 8707836070477622345764) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 9150566924451595370512) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 1080969471201902636) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832738461) (lf 7453151213295266594824) (lf 14832738461) (lf 14832738461)) (node (lf 1958079) (lf 1062958370959196230) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 981896874993221656) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 9298239976024551850036) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 9002956938666584981512) (lf 1925227) (lf 1925227)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 837765199679471754) (lf 9150503880653881835548) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 9298276025712291807322) (lf 5302214727) (lf 5302214727)) (node (lf 112434676543674628493180980) (lf 1062930883168141332) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892722831) (lf 7084252365015470014480) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286629) (lf 981897974504865832) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401625) (lf 105015709335608) (lf 5973401625) (lf 5973401625)) (node (lf 16846250203) (lf 8707836071577133973542) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054144109948558278664) (lf 98959536488472) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 136902151184567) (lf 981902372551442476) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 738665112659066888) (lf 876647) (lf 876647)) (lf 17248952513)) (node (node (lf 4362346525) (lf 1117010363385823256) (lf 4362346525) (lf 4362346525)) (node (lf 1671300) (lf 8043744288718243676218) (lf 1671300) (lf 1671300)) (node (lf 68726792478765) (lf 6272631652368769122316) (lf 68726792478765) (lf 68726792478765)) (lf 3457327))) (node (node (node (lf 79174032212100) (lf 3187075) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532865973856010252) (lf 95660598984744) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 630801) (lf 972852292678778888) (lf 630801) (lf 630801)) (node (lf 8121147495) (lf 8707610890496253411364) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 918813493921415184) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 864786790262095916) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439131) (lf 972892974609006674) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792886373586534460) (lf 1098971775352242218) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111115) (lf 5637505048) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078634) (lf 963865983540953134) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315726437) (lf 8707628889501600137224) (lf 7315726437) (lf 7315726437)) (lf 3326221)) (node (node (lf 1400995) (lf 1080949679992406044) (lf 1400995) (lf 1400995)) (node (lf 860231) (lf 1135012667535818816) (lf 860231) (lf 860231)) (node (lf 9298240007368016167116) (lf 8707691942095406694412) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 7084360458003596869660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 981897974504915022) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 1098955282677825548) (lf 1974385) (lf 1974385))) (node (node (lf 42333143965709) (lf 131948912074796) (lf 42333143965709) (lf 42333143965709)) (node (lf 16107700398) (lf 927840484519739432) (lf 16107700398) (lf 16107700398)) (node (lf 64327672078421) (lf 81370840555540) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 1062939679261163556) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801187861) (lf 8855355968876922372112) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1135007169977434156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 7748263089678137262088) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 115455700910140) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 1116992771199516696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33538661785629) (lf 9150503893848021368884) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577781927) (lf 1062924286098374664) (lf 16577781927) (lf 16577781927)) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 7600923335263932383260) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738507) (lf 1135024762163740756) (lf 14832738507) (lf 14832738507)) (node (lf 16577880275) (lf 7305712375291212873748) (lf 16577880275) (lf 16577880275))) (node (node (lf 918813498284261508) (lf 864770297587499024) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 105558753935400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 105014501015590) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410180837560) (lf 1098968476817358884) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 5838659591) (lf 85764591550488) (lf 5838659591) (lf 5838659591)) (node (lf 35737953542185) (lf 112155823800364) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 8707529810309797806088) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 1098989367538286666) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319063) (lf 113255335444504) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705601592) (lf 9150449851752004452406) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 9003001974662858768392) (lf 7181262891) (lf 7181262891)) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 8043708243428550230044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532684431) (lf 105015306608690) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028069) (lf 9002902902068126203924) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 8043483056850111528976) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864357) (lf 119852807913512) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426865689) (lf 134148203995196) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072701) (lf 828755793951522858) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 113254932480024) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136351858475188) (lf 1117012562409111596) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892581) (lf 6789149491433807593480) (lf 1892581) (lf 1892581)) (lf 3195139)) (node (node (lf 10805813393) (lf 1135026961187029016) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 8043699256020504772672) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 7969732107153134878732) (lf 62129722466349) (lf 62129722466349)) (lf 3424565))) (node (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 105557411594280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 1098953083654496264) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 8707628904894762926116) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 1116971880478507024) (lf 5570453523) (lf 5570453523)) (node (lf 828761849185206420) (lf 1116988373152940076) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 120410684874907) (lf 990910671653404760) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 97863514685490) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537050976269) (lf 136347495268376) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 1135002771931168814) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 9002812823478508863496) (lf 7315693605) (lf 7315693605)) (lf 3490065)) (node (node (lf 24741763391493) (lf 810733698323677212) (lf 24741763391493) (lf 24741763391493)) (node (lf 860249) (lf 9150566950839874437184) (lf 860249) (lf 860249)) (node (lf 1135037413930598604) (lf 1062926485121630220) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 88255274414891845003001860) (lf 927827290380140572) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 9298086866831360507980) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 7969903243938975268876) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 119852807585832) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020455122562727954) (lf 945832893937762316) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 801730900605157412) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 7600869285471334072336) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 927840484519739436) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1126020867820175514) (lf 129749620686943) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1153060609606975708) (lf 101162049568824) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 864790088797028376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 7084387492795500675124) (lf 33539064504349) (lf 33539064504349)) (node (lf 2007269) (lf 7969822176946659196936) (lf 2007269) (lf 2007269)) (lf 3375385))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 9150395794262824747036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212746) (lf 8855401038958056620110) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194349) (lf 7748371182666264117268) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000833945388945089052676) (lf 131948912214051) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1135006070465789992) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 90166329311268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554745) (lf 8707755005684329529380) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516339626117) (lf 8855364976076177129488) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1116994970222805036) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 6051198663690790535176) (lf 14832853197) (lf 14832853197)) (node (lf 2105583) (lf 134148204068924) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 105558753935384) (lf 270363) (lf 270363)) (node (lf 95509714830349899516968988) (lf 963869282075836468) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7047274537) (lf 9002902895471056437256) (lf 7047274537) (lf 7047274537)) (lf 3490079))) (node (node (node (lf 1351813) (lf 3178861) (lf 1351813) (lf 1351813)) (node (lf 10920940896786378424328) (lf 9150449837458353291292) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 130305886871693) (lf 1135039055815114836) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 7305739396888977145876) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 981863889643962384) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 112155823800360) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108004270018969750) (lf 105014501376038) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8255135803) (lf 972868784883204134) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 918820090991050776) (lf 14429642887) (lf 14429642887)) (node (lf 66524279119897) (lf 1080977167783411756) (lf 66524279119897) (lf 66524279119897)) (node (lf 17248755873) (lf 6789140484234552836104) (lf 17248755873) (lf 17248755873)) (node (lf 17249050865) (lf 1098993765584797778) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 1135020364117164056) (lf 1564827) (lf 1564827)) (node (lf 17248559289) (lf 7527136375461634375738) (lf 17248559289) (lf 17248559289)) (node (lf 16040943819) (lf 6272559594774731063308) (lf 16040943819) (lf 16040943819)) (lf 3391789))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (node (lf 59927477723179) (lf 1134992876326518812) (lf 59927477723179) (lf 59927477723179)) (node (lf 647245) (lf 666607518017028104) (lf 647245) (lf 647245)) (node (lf 9298276040563618513076) (lf 972858890352525332) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035172900632860393480) (lf 79170474672144) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987297813) (lf 1080981565829988392) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 1062958370959122502) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 1098971775351881770) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 138546786926616) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 6715425586424339398702) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 8707610875103090622472) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 1581217) (lf 810733698323644444) (lf 1581217) (lf 1581217)) (node (lf 118211393151111) (lf 8043708263219759530048) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824868412175078228012) (lf 765688906493804556) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3522871)))) (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 1080949679992438812) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 1117004865827668044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 8707809035685718540300) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 810743593928343592) (lf 131403384971407) (lf 131403384971407)) (node (lf 119861130453138) (lf 1098955282677751820) (lf 119861130453138) (lf 119861130453138)) (node (lf 16577650871) (lf 828752498369429540) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 9150395787665754980368) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 1116991671687872556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 6051162634893771505672) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 891813888269008952) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 981883680853491736) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 864790090139303988) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 9002839845076273135624) (lf 7047274567) (lf 7047274567)) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 8043600157037493141532) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996941) (lf 9298140911126400680014) (lf 5167996941) (lf 5167996941)) (node (lf 7852679251) (lf 8707601874500905631764) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000834017453136398098436) (lf 1080983764853276739) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 92487031301390908245950482) (lf 1080963973643681832) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003799) (lf 972867685841567780) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641107641) (lf 8707809048879858073636) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 98966046916740) (lf 1080943082922999824) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524279136309) (lf 105558753935404) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733389981) (lf 6789068426640514777096) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056383) (lf 8117513257211776352326) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 927853678659469336) (lf 221207) (lf 221207)) (node (lf 516143) (lf 8043744285419708792884) (lf 516143) (lf 516143)) (node (lf 7584161833) (lf 8117513223126915891208) (lf 7584161833) (lf 7584161833)) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 7896125283639350624284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306960629901) (lf 9298140915524447191126) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528305913909) (lf 909808493555843092) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956875) (lf 702640709391581200) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 1117004865827602472) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 93465468461098) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980598971) (lf 9002902911963730853926) (lf 16980598971) (lf 16980598971))) (node (node (lf 48929945329673) (lf 981870486713761816) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279021593) (lf 131948912214060) (lf 66524279021593) (lf 66524279021593)) (node (lf 17181671584) (lf 7748371176069194350600) (lf 17181671584) (lf 17181671584)) (node (lf 2105593) (lf 1098997064119681112) (lf 2105593) (lf 2105593))) (node (node (lf 855771900466610318) (lf 136347495596056) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 680003) (lf 9298023806540972556346) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 666609717644263436) (lf 15772246187) (lf 15772246187)) (lf 3359023))) (node (node (node (lf 2751668233) (lf 3449251) (lf 2751668233) (lf 2751668233)) (node (lf 59926403915789) (lf 9150566931048665137180) (lf 59926403915789) (lf 59926403915789)) (node (lf 647185) (lf 891787499385962504) (lf 647185) (lf 647185)) (node (lf 1135043461982748852) (lf 6789149506826970382372) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10805715085) (lf 810727101253910544) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 1117024657037197352) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825607806998102042) (lf 990902975072010314) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658288700) (lf 945849387216158762) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 105557411594264) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 864786791604420654) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 7305676339897124077576) (lf 1990819) (lf 1990819)) (lf 3244301)) (node (node (lf 417827) (lf 927827290380107804) (lf 417827) (lf 417827)) (node (lf 126458200121478) (lf 981890277923520576) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104396091621) (lf 828739301277106188) (lf 139104396091621) (lf 139104396091621)) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 783712102706954268) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 9150666036628746534988) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 990868890815528972) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 1080943082922860560) (lf 1155085) (lf 1155085)) (node (lf 16174669969) (lf 819754091852234792) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045651) (lf 909808494965243924) (lf 64327672045651) (lf 64327672045651)) (node (lf 66527500640313) (lf 909817289648865316) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46731190542357) (lf 9150449830861283524624) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 100061195714604) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 630578718649188360) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 9003074058645175894072) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 918834384642424856) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221912093) (lf 9298023803242437673012) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911047) (lf 972852292208787464) (lf 16040911047) (lf 16040911047)) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 9150422815860589019164) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241755149) (lf 981902372551442516) (lf 6241755149) (lf 6241755149)) (node (lf 16846332147) (lf 765693304540315668) (lf 16846332147) (lf 16846332147))) (node (node (lf 112710479126669) (lf 79167521751056) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929061901273753084066) (lf 1080966172666970152) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441748167) (lf 860280998456541222) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 990882084955062308) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1677910023) (lf 9298140877041540218896) (lf 1677910023) (lf 1677910023)) (node (lf 31339772715033) (lf 1116998268757737516) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 7748299118475156291592) (lf 16980353181) (lf 16980353181)) (node (lf 1153058960071049406) (lf 1098987168515031110) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 778263) (lf 1080976068271767576) (lf 778263) (lf 778263)) (node (lf 1564847) (lf 9298276004821570879540) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 8117540244724680163336) (lf 7449976939) (lf 7449976939)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422562) (lf 9298077833243826683932) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 43435743043599) (lf 9298276037806919712880) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028083) (lf 1098959680723976212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 7526974222785304559632) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 1080977167783411752) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882073) (lf 120952655151164) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250171) (lf 9002983976757023670310) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107210772) (lf 100059182333976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136902151184565) (lf 1080981565829988396) (lf 136902151184565) (lf 136902151184565)) (node (lf 942183) (lf 8707601867903835865096) (lf 942183) (lf 942183)) (lf 2105537)) (node (node (lf 2214797329) (lf 1135024762163740696) (lf 2214797329) (lf 2214797329)) (node (lf 15302492292) (lf 9150566947541339553850) (lf 15302492292) (lf 15302492292)) (node (lf 68727060930661) (lf 6789140486433576091660) (lf 68727060930661) (lf 68727060930661)) (lf 3522863))) (node (node (node (lf 9195012228) (lf 3219847) (lf 9195012228) (lf 9195012228)) (node (lf 1433647) (lf 98959536521256) (lf 1433647) (lf 1433647)) (node (lf 7583932433) (lf 990866691188293640) (lf 7583932433) (lf 7583932433)) (node (lf 8121147479) (lf 765702100633337892) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 927820693310373904) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 927837185984806956) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003542139083) (lf 990907373118521426) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 828760191998033970) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 117653515894808) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998078618) (lf 981880382318870574) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 6789203534629336137736) (lf 7852597349) (lf 7852597349)) (lf 3408145)) (node (node (lf 1466531) (lf 1116978477548240924) (lf 1466531) (lf 1466531)) (node (lf 581641) (lf 8043744292016778559552) (lf 581641) (lf 581641)) (node (lf 1135039063399416036) (lf 972854491232043020) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 7527082315773431414812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 1080977167783460942) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211053) (lf 6272631656766815633428) (lf 7584211053) (lf 7584211053))) (node (node (lf 42334217707533) (lf 95663149137955) (lf 42334217707533) (lf 42334217707533)) (node (lf 16107552912) (lf 98961684070440) (lf 16107552912) (lf 16107552912)) (node (lf 51133264076821) (lf 1062930883168428052) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643491687329514818043960) (lf 1098968476816998436) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83417800140907063963435012) (lf 9150503874056812068880) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 864793387331960876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718491165) (lf 8117197971152999383048) (lf 68725718491165) (lf 68725718491165)) (node (lf 974943) (lf 118754235842620) (lf 974943) (lf 974943))) (node (node (lf 990879889489084564) (lf 918836583665713176) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570810925) (lf 9298077846437966217268) (lf 68723570810925) (lf 68723570810925)) (node (lf 15503777959) (lf 1098953083654209544) (lf 15503777959) (lf 15503777959)) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 864776895999770652) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906480331) (lf 1080983764853276756) (lf 15906480331) (lf 15906480331)) (node (lf 16577880243) (lf 7969795161945964691476) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095555379338) (lf 918813493921251344) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482805) (lf 1080969471201902632) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 909832139229970470) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 9003074047650059616292) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 85764859985944) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542169) (lf 1080976068271767596) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 9002677715489687502856) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 972892975212986450) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319055) (lf 963883575726948376) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 963870381587464246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 1062924286098735112) (lf 16040960235) (lf 16040960235)) (lf 3522857))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 8855364982673246896156) (lf 33538124898341) (lf 33538124898341)) (node (lf 130855776895174) (lf 105015709261880) (lf 130855776895174) (lf 130855776895174)) (node (lf 139104933028021) (lf 909808495569223700) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892968591) (lf 9297861653864642740240) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864341) (lf 131948912214056) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901657) (lf 909835982755938374) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084797) (lf 828755796904312874) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269787) (lf 5637472280) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 1135026961187029036) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925349) (lf 747672308961034248) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 12953329821) (lf 1117024657037197336) (lf 12953329821) (lf 12953329821)) (node (lf 5839118407) (lf 9150503900445091135552) (lf 5839118407) (lf 5839118407)) (node (lf 68726792233005) (lf 738667311682322444) (lf 68726792233005) (lf 68726792233005)) (lf 3359031))) (node (node (node (lf 2885787659) (lf 3441021) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 112155286667304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 666609717040283660) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 6789203550022498926628) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 1134986279256424464) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 1135002771930857516) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 138003407790235) (lf 118754235899992) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653533) (lf 1098976173398392882) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 138546786959384) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026797) (lf 9150566940944269787182) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 828737102253850632) (lf 7852564517) (lf 7852564517)) (lf 3178773)) (node (node (lf 29139809902597) (lf 819740897712635932) (lf 29139809902597) (lf 29139809902597)) (node (lf 729097) (lf 9150666030031676768320) (lf 729097) (lf 729097)) (node (lf 1135039063399366860) (lf 1098955282677465100) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 548869) (lf 548869)) (node (lf 88255274414894044026257412) (lf 85767544471580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033081294923) (lf 963882476215369804) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 909804097522712588) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 16040452263) (lf 131948911886376) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222074355730) (lf 972854491702034444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 9002812838871671652388) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 810727103401459728) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 98961684070444) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 134148204068959) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606910172) (lf 1062950674377441336) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 918833285130780696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 7896044232040197341236) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547813) (lf 8117396129536604045320) (lf 16443547813) (lf 16443547813)) (lf 3408153))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 9297969746852769595420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 9298122896727891165262) (lf 1679437) (lf 1679437)) (node (lf 17248952557) (lf 7969732111551181389844) (lf 17248952557) (lf 17248952557))) (node (node (lf 81000834017446539126980612) (lf 131948912214083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 864791188308672552) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262711230484) (lf 891802892548751396) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775325369) (lf 9002902910864219226148) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 810733704834072708) (lf 9150512881256066826256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 1135009369000722476) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353243) (lf 6124985639985762959368) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 1099008059235991612) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 981890277923356696) (lf 270359) (lf 270359)) (node (lf 532543) (lf 1080962874132299828) (lf 532543) (lf 532543)) (node (lf 8121032805) (lf 7969903241739952013320) (lf 8121032805) (lf 8121032805)) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 9298023790048298139676) (lf 1400875) (lf 1400875)) (node (lf 15906611405) (lf 1135043453861691476) (lf 15906611405) (lf 15906611405)) (node (lf 66528306159669) (lf 8117396136133673811988) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3154239499) (lf 1080943082922508304) (lf 3154239499) (lf 3154239499)) (node (lf 33538661834789) (lf 963882476215304232) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108003719927611542) (lf 1062954526560845862) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980599027) (lf 91266444918822) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 927827290380009496) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 1117005965339246636) (lf 35737953443865) (lf 35737953443865)) (node (lf 17181671640) (lf 738665109706276872) (lf 17181671640) (lf 17181671640)) (node (lf 2105597) (lf 9003074072938827055186) (lf 2105597) (lf 2105597))) (node (node (lf 1237135) (lf 117653516222488) (lf 1237135) (lf 1237135)) (node (lf 1153027620231119008) (lf 7600923351756606799930) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 666609714691473420) (lf 16040943787) (lf 16040943787)) (lf 3440941))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 8043744272225569259548) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583948877) (lf 738665112055087112) (lf 7583948877) (lf 7583948877)) (node (lf 1135043461982863540) (lf 1062930883168501780) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731956877) (lf 1080943082922639376) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 1080983764853276712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961290) (lf 1098987168514957382) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68726792364093) (lf 8117459198623085019178) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 98959536521240) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 810743596075876398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 9002758780282980319240) (lf 1892515) (lf 1892515)) (lf 3326211)) (node (node (lf 303139) (lf 819740897712603164) (lf 303139) (lf 303139)) (node (lf 126458200178887) (lf 8855365002464456196160) (lf 126458200178887) (lf 126458200178887)) (node (lf 110016824881924623227781164) (lf 7305676342096147333132) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 1116978477548273692) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291179273090748661770) (lf 1135019264605585484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 9002956940865608237068) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 927837185984806952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133055269986450) (lf 860278798225293332) (lf 133055269986450) (lf 133055269986450)) (node (lf 9150697582724241866934) (lf 8707691955289546227748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 9297969740255699828752) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1135006070465789996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 6124949611188743929864) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 945857083797553208) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230805) (lf 1080962874132037656) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977645) (lf 7896071253637961613364) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274535) (lf 891787497708158984) (lf 7047274535) (lf 7047274535)) (lf 3522841))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 7084387479601361141788) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625469003) (lf 9150666037728258162766) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 9002749779680795328532) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720907) (lf 1117012562409111587) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816619602099) (lf 1116992771199516712) (lf 102816619602099) (lf 102816619602099)) (node (lf 103366625961301253300994070) (lf 105014367158308) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956054201) (lf 9002956954059747770404) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 810733704834072708) (lf 1134986279256752144) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558569) (lf 963875879145439276) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 666607515668217864) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 945864780378947654) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 112155823800344) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 9150566944242804670516) (lf 1581247) (lf 1581247)) (node (lf 8121032745) (lf 945830695518486536) (lf 8121032745) (lf 8121032745)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 8043699236229295472668) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062970472097464460) (lf 9298239994716249522262) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727329169461) (lf 972858889278554132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956871) (lf 702640709660016656) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 1135019264605519912) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106603545) (lf 972875382422962226) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315739) (lf 7969939287029645459494) (lf 16846315739) (lf 16846315739))) (node (node (lf 48932092846089) (lf 1080949679992307736) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288719541) (lf 136347495596076) (lf 106115288719541) (lf 106115288719541)) (node (lf 17181638816) (lf 7969732104954111623176) (lf 17181638816) (lf 17181638816)) (node (lf 17249018049) (lf 1099008059235991656) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830105) (lf 138546787287064) (lf 2214830105) (lf 2214830105)) (node (lf 15369609349) (lf 927843783457488954) (lf 15369609349) (lf 15369609349)) (node (lf 1941613) (lf 8707529812508821061644) (lf 1941613) (lf 1941613)) (lf 3408175))) (node (node (node (lf 79790579942186610048679940) (lf 3506553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723149) (lf 9150666010240467468316) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583948817) (lf 909801897895477256) (lf 7583948817) (lf 7583948817)) (node (lf 2023543) (lf 747687702123823140) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 819734300642869264) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025331) (lf 1135039055815114792) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439179) (lf 111057654505546) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 990885383489945642) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 112155286667288) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 918829987132964910) (lf 138001260044443) (lf 138001260044443)) (node (lf 1089999768121016482) (lf 7748398197666958622728) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3260685)) (node (node (lf 1351843) (lf 85767544438812) (lf 1351843) (lf 1351843)) (node (lf 1035945575865442438) (lf 1080969471202066496) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507057823949) (lf 7748461250260765179916) (lf 132507057823949) (lf 132507057823949)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1335429) (lf 1335429)) (node (lf 30239321546759) (lf 6715425576528734748700) (lf 30239321546759) (lf 30239321546759)) (node (lf 129206509478091) (lf 9298239989218691383372) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040714415) (lf 9003001976861882023948) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143932939) (lf 85764860043292) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174817425) (lf 864790088797028392) (lf 16174817425) (lf 16174817425)) (node (lf 51132995624981) (lf 945837291984273428) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943320) (lf 972867685371576356) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46730922074117) (lf 7600977371862391160848) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107859607) (lf 963870381587218476) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556749) (lf 7305541231908302716936) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007727) (lf 108858631045180) (lf 1007727) (lf 1007727))) (node (node (lf 121506572181645) (lf 100061195714584) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311917) (lf 918833285667848244) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911015) (lf 990866690986704904) (lf 16040911015) (lf 16040911015)) (lf 3473693))) (node (node (node (lf 11074084997) (lf 3293533) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 9297996768450533867548) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315496973) (lf 1080981565829988436) (lf 7315496973) (lf 7315496973)) (node (lf 16443662547) (lf 8707628896098669903892) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093893) (lf 79167790186512) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 1116994970222805032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415315) (lf 860285396503117862) (lf 135804250415315) (lf 135804250415315)) (node (lf 1121531563521802424) (lf 9003001990056021557284) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3691192343) (lf 9150666003643397701648) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 1135012667535654956) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053652125) (lf 8117233999950018412552) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067577) (lf 8707836091368343273546) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 1117004865827602456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 7600923349557583544374) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 972852293282758664) (lf 7315742795) (lf 7315742795)) (lf 3375401))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 927827290783072284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 105013293342740) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641320629) (lf 891794097059708948) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706443) (lf 702640712344371216) (lf 13892706443) (lf 13892706443)) (node (lf 64325524332597) (lf 1117005965339246632) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901717) (lf 6979838012) (lf 8120901717) (lf 8120901717)) (node (lf 16846119099) (lf 1062940778773151782) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252196339615170568) (lf 105557411561496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565532897460) (lf 1135024762163740716) (lf 105565532897460) (lf 105565532897460)) (node (lf 942187) (lf 9002749773083725561864) (lf 942187) (lf 942187)) (lf 3162371)) (node (node (lf 4362346521) (lf 1080983764853276696) (lf 4362346521) (lf 4362346521)) (node (lf 1867908) (lf 9298239979323086733370) (lf 1867908) (lf 1867908)) (node (lf 68727060930637) (lf 738667308729532428) (lf 68727060930637) (lf 68727060930637)) (lf 3162419))) (node (node (node (lf 9664798854) (lf 3375485) (lf 9664798854) (lf 9664798854)) (node (lf 11142112669538808283150) (lf 100059182366760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 925713) (lf 74773770788872) (lf 925713) (lf 925713)) (node (lf 8121147447) (lf 7305676355290286866468) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 79170474704912) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 95663149137964) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733373595) (lf 115455701016658) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 9002839868166017318962) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8043618171440365453450) (lf 119852807585816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998013082) (lf 1080959575597416494) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258149) (lf 801715504489578504) (lf 7047258149) (lf 7047258149)) (lf 3440913)) (node (node (lf 1351717) (lf 1134992876326158364) (lf 1351717) (lf 1351717)) (node (lf 5973270537) (lf 9298122889031309770816) (lf 5973270537) (lf 5973270537)) (node (lf 1080994218402152652) (lf 990868890009960460) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3473729)))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 810733700471226396) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300426) (lf 1117005965339295822) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584194665) (lf 6567779561946705330196) (lf 7584194665) (lf 7584194665))) (node (node (lf 24740957888517) (lf 963875884313002048) (lf 24740957888517) (lf 24740957888517)) (node (lf 131954281660560) (lf 981883680853491752) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610133) (lf 1098959680724262932) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445145505848) (lf 7748524313849688014884) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 83418980840614172431630340) (lf 9298077826646756917264) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 918836583665713196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788973043788) (lf 630578721601978376) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 115457138689183988937637950) (lf 1062968266563715132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489084556) (lf 102260219002904) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810909) (lf 7896134304032744914996) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108016365720617126) (lf 7748524298456525225992) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408159))) (node (node (node (lf 1155205) (lf 3260771) (lf 1155205) (lf 1155205)) (node (lf 10920724715757726105608) (lf 7896071240443822080028) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13758980237) (lf 1117012562409111636) (lf 13758980237) (lf 13758980237)) (node (lf 16846315731) (lf 801722104512135188) (lf 16846315731) (lf 16846315731))) (node (node (lf 918820095354028164) (lf 927820693310210064) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33538930286643) (lf 1116998268757737512) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108004270019068102) (lf 945860936248999974) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389615723) (lf 765703203097755686) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 810733698323546136) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 1135019264605519916) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 6125057697579801018376) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 990907373722501202) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564833) (lf 981897974504865816) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601568) (lf 1080963973643927606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 1098953083654569992) (lf 16846266603) (lf 16846266603)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 9150512887853136592924) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813011087502) (lf 115461539487826) (lf 113813011087502) (lf 113813011087502)) (node (lf 136905641205941) (lf 7969939277134040809492) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842263877932630150) (lf 79167790317584) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 136347495596072) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885015) (lf 945864779774967878) (lf 16711885015) (lf 16711885015)) (node (lf 70926889558077) (lf 8707691958588081111082) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1946378251) (lf 119852807553048) (lf 1946378251) (lf 1946378251)) (node (lf 136352328261812) (lf 1117024657037197356) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990885) (lf 7305658325498614562824) (lf 1990885) (lf 1990885)) (lf 3227907)) (node (node (lf 1319069) (lf 1135039055815114776) (lf 1319069) (lf 1319069)) (node (lf 5839052807) (lf 9298077853035035983936) (lf 5839052807) (lf 5839052807)) (node (lf 110016824881924623630630988) (lf 8707601870102859120652) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424567))) (node (node (node (lf 5033271307) (lf 3473789) (lf 5033271307) (lf 5033271307)) (node (lf 11745452199) (lf 113254932512808) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222141603906) (lf 860278797688422412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 801730897652367396) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 783705505637187600) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 819754091852234796) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126020867820241098) (lf 1098997064119607384) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139104664527069) (lf 9002902918560800620594) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569877) (lf 918829986595848216) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026781) (lf 6863008549512073887796) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 7305739390291907379208) (lf 16443613413) (lf 16443613413)) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 837755296490553372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 860169) (lf 9298239982621621616704) (lf 860169) (lf 860169)) (node (lf 1957999) (lf 7748524300655548481548) (lf 1957999) (lf 1957999)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p25361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21042ac41b78f4a06da3d0c7a3036d1e763d081b68ecf1e740db400f8ece003a3b0c761001d1d7e3af800e8eb71d6c00747578eae003a1d4c1e70af23ea21b2c3a906c90d9e1d4836689db14ec27644e98a7613a2258c53d096112be29e84ae896714f4259440d87961032208c3cb0821102e1e5840a890b0f34242500f83e6403a802c3b120093fd61d78ff49fef0ec47fb4fbf8b3a3efa01ec1ef00793f862dd8fe09f2f15ec7cb4fad87523eb27b2c0411ec90a3e1da828e841707bc105425383e6094a12bc1f304ad09560f982549eb307d47ac431d87660c72190c3b306410c8e1d9832286f30ec41bc437387620dca1b8c3b106e1089e0f88226844707c4111422983e208a212cc1f304b10ace0fa82b2856f07d415b422183e2088218dc3b306350c7e1d9831e857707d415d42b583ea0ad215cc1f50571096e0f9825a878f0ebc1e34feb83e63faa17cc58705f13f7e0f78fde9f130ecc7c44f5f80863d7a80cc11517511e2643687888f3f1e7c0db47b990da1ee280bc7e3104f20ec41347df90da1f7a80ac16b0331083e11082230022156c1075013872e2c32808c2971219403e140808b04ad40367dd87b69087160442140d98bd217b42b740d581b20354011500b83a60dfc804c161030905ce0b980cd03991e6e3fe879aa00f06141378182a00b1b341b9500380720f5a7eec6090c0e15ba435c86d10d52f2e5e58fdd12ae0ccc4aa4fdd86960ce45534bcb869a0cdc1a4899283032f2c7ee817f0302342a7eecd3702f634725e5cd2f1a2a05f46cb4b25806a01c2557c5891fb929163218bca93372abc4cd4a35964a291451a837d141d2f2e086848e964b2f2c59a837f1649400601d80789f0700fc7c1437587620dd25ddc43b07b12abe5dd834706622aba5ddcabf066a2eea7ffc04507b1266e4cd8963065e26aa7fec10309213fee01a81290b37006c03842ad8b36165c39a41ed83da0ab25e5c389072a2f2a7fcc103091d3fde36683749feb1d241e34ff38b0608327b3c03500e91f367b387cc9fe3030c13e437787620dda7f7c3b10d9a0dda7f6c16b033d3fae2e6809104b13fa639b864b0dd9093e7f2824e8c231854308856e849f07ac03e824e9fcf1d442a74b5b96b629b404c89329fcb205c3b54fe38e521c8435c47c1879616ec3e08fe183d6020c1274fdf8b1201141074f7981f200c417284991efe1e067bc811e841320e43c0403d807a08223c1c7ef0f053f76022820c9fb714cc2a64dbb9b76128424b8db29b7736b424c8dba9fb3158c2b286d89eb716747ad4fd7823606127eac0d308c13f4e1d7875503ca0f1a7e8c7550a993f3e43c887b10a53f1639d83bc85f307bc17c8fc49f9b01f47cf4fcb8af21b8c2f24fc98af616e40f5807d1f2e093440b87a69f871d547e14fc7810609323ebc8730fad3f16020820e9f8707942a74fc181a603c2186c3ab06193efe1888f5a9f7b0514011816703993eee44387cc9f6306fc0e580f08f2721ec3c946c98cee3ec2060c6c90d8e15ba05ec0bd00260302112c1f104493d6e0f88f5a9f73058c2754fb78c06085413e470b81ba1c2a7dac08908453ece01e820c9f630eac10a860304fa06cc1874faf80763dac0114fad8d8a05941b24fab87621b54303873487ab0ec436b87348347010c1ea41a1834206e40d148758aee08123b4c7a910ea1da27d4c2e104d6081a7d3c42b0bc91aee36687348d6f1aec39186b69f4b21243d54fa39042221c3c24fa18476080a7cfc027086e038c0534f9d8b72099c7c34f9b8ab22114439883c9f331b8425086529f2f079c017826d040d3e562db85e0909321944244f938c360a727c8c5610aba095a7c7c2e11f1b1b8c3294f8b80463dac07780709f131a340a3831e9f0f187c2f04f858032004c0394f8388920f627c0c49901f204827bfc57d05ca081a7bec68d028e130a7bdc1211ef31eb43bfc84f0efd201640288730ed53dde01f83d49eeb04e433a8f7382b23dc634f8f6f8f1a20ec43745e7875604dc33b830f0d3e178e3ee888710cd04c63658502825704c400a812a80f3021c05c407780f2004403b45518bce15442f141279ed6049a7b6c5b7085e17927b4c5cd01221082002c00500063da27b5c0ff01fa0732385c61708c11c2638487210e153d560fa82f31ea93da631782ac9ec309fc14e47bf9ec21efa7b3c88710a11ffe43988048eb31d643ff481790e61efa3b1c763102d210e22383d88ebb1d744214f6583de0bd410447c1881e1d943e04f63900a3d8643988448f6b21d43da4f5f8b0a0f62405c1ef041104be080812e8ecb1d94405420d83de08323d9c5891bb91de643987b2842307bc10845fd90b21de20a2c141028a008a2fcc5fd0aba17e209fc143027e008a7aec16d0a053d6e02d8226877f0e9c1df4f5985da040415b466d81320392333c66d0abe199a196cf591eb60d1419689929eb73d645dd832b13553d6619f8327067a266a7aac1010c720ada77bc18f032a0732748c1bd0386067a101c1e704050b5e16b8ef71eaa3a741608efc85af3a4416b82bf05a63a1a7abc7270e4205ac1ba4f55858a0b6c73f4ef79eaa3a4674882cb05c239f2748ce91058e3bda7aace891dea0b3c7844f5380a6015c0e64f51807e3d42014c0291ea6009c0158dc29ea700a4692802f1a1500a6014802d006234327a8c43f07b1) (q (ReplayFast.packedGroup 6 0x26442338b9b203a02d439381a11d223dac84a80f093231ddc6fb890d1c8e2a8c4c88b0c95471ddc5518b0d9f9a2ed2551cdf7121a1ddc5518b9b1c8e0a5c5c9873b161a17742848529175e1b0481c4e4795462e6c2388bb09bef2a8c2398b9a954714cc3bb4991852e2642512cf6b025926468098b928f2300d47bc802280e33de403847778eee37dc3c881e30a9a1d1c7238bb48f231ddc5c98a2520e628943bb8b931bee26445518bb1203202542938baf02c641845cd850903a642140c3870d0f2211944148ba3105e182c2028fd4a03341845cd81e308ca2e8c7e08ff180720f4a551caa31fe13ee63c487f507812a8e29889918a1228943bb8b9303a62ed41cc90470ff21e647dc8b9b132202545514ba98b9a11824c8ca250eee2e4c1cc899102562ea408a8dc701422c327dcca250eee2e4c0e98bb5073242426fbca25121a37dc7dc90191736026c4c88ba90256146408a80bd1b9540664868477176240463a285f1211d3ee66fb8531017a1ddc5c98a2520e637dc486853117362ea4512809b132204ac08a8dc69bef2ed44869011144a1ddc5c981d3208e1fe43cc839913223ee46fb80952032062a6fbc90d203637da808ca250eee2e4c0e990470fe6217c3fc87990fde1cec1cc8509208a2e6c04d8aa3831640644c847778eee0a5c5d88aa320c23fc62388b9a95471ddc5128ff1007a2a8c58680eb052e2ec45da9011074217642fc8d9b1d3608ec7914ff18eee0a5c5d881e1144a3f4c3aa8fc30a9a0c942648509161a40ac830852717362ebc5d480a108ce058c5d18fc11322017c0e7811502b63fc40c1502b961a0a5c5d88bb5074217648088b9b0bf202846fd5011961a0a5c5d88bb50bb20e84551875503c215342848525175e058c23585ad206a2e8a3bbca25121a40443bb8bb4a023079423b8bb10ea61534298901117352da62f886288eef079423b8bb10ea6153423b8bb10ea60a4c5b480c3161a0e8404c8aa3078e0c940e885091f861324815866d0eee1dd44c887890f2605640d68186a12b00d40965039a072419a849c55d0ad219a22c3c58704154246823873b0ff21fcc3f7879910be4112847c7070e5618a2846c5310a99422e08a8182a113077c299906ea10f11f42735085877e061c841c7990ff13f363a38fcc9f7b02cc7de416782ce05a40115081826e056283fc16d033d1dce3b9884ca0fb1a1439a463d8c7a1cd283dc60504f541e60ee8feca0ef1d943d150758d96149c38350478732411a839c395161941c60b086c306cd41be3a8854ca0db170c12a506b8b0a0f5a834c73b20cf0efc377906590be1fca831c03f07a541863a385312039417e1de8fc902b1417609f8320a0b71b5c2835059822a055282bc67b20ab04f4259505390521e423cdc79b110541460b286c506cd13ae0b284eaa09f06bc072504d809e0892825c58107a1412609c8158a08f1cec1df50458a1214945d78ba902c61b04274818509321bb2808c4732021410e2c1820aa08316741f6503f838603c281ec1630a2a40ee36084ea9c8f28945c98aa313220d7c0958ba9068e045428d8e46a073075c4c850378fde22027edc1df1fb540d636087390dde220443f87ef10ae13ac31184050bfe3f52819c1750dae1412818c11503091e3e0a9878f106140be0e9902d8e820efa815c067132140a6294854ca04f183431450258bfe09ea7e6c5351f99408e3f983bea043022405f501f8ff6216a80ec1e30a99406e04c8b0c9fe31e4c3c34fcd83be15327e4c78d0ff13f1e0b186c11f8b11f42744fb98a362ea27d4c3fb07fa09127ccc60504f93e3e36084e8833702d40cd4f7f83be153a7bcc04b009a07327bac60b08c52f2e00c80709337182c314488f806e202a446cd250932355a445c10d0c860ae2444c6ed0af21bba364c3370d91221e26a8f748bcf0ce42f3487b8af23e6243cc57d1f1d19b60e8866c8f83020c3e04875875a3fc2439cbcb133521b61d38fc490cb079c7bc485984da3f2241dc5bb1f8d20e61338fcc905f14ec7dc47fd80623dfa209c1e710e907fe0f381fe87830e9c1e0427b875a09ea126c1eb04990c3e1e58412843b0eac18741e983d2087210dc1e9043509f61d6827c84ef0eb413b440f8796103a185c3ab061509e61d68278840b079c102420183ce0802103c1e7040d0ef61d383bc87770e9c1dd43b9874e0ee2241c3cd09050f861e483e088ff0f3423f4487879a121a240c3cd090113ae29d84ea89cf14ec27347fb8ffa1fea3f2c7fd0fc91f563fe87d48f971ff43e547bd8ffa1ef23c7c7fd0f1d06de41d81b68f3320ec3cc480f9076203a3f7c83b105d1dee41d877a8f1b20ec3c6400f8fde003a3d8c7ef0f611dce3f787728fb31fbc3ec4837907220da3b8c8390ee1206641c881890af216442b480390b2200a3e9c8590fa51f2642c87c88f7721643dd481f90da207a3edc86d0fb520964368824900321b4400485f90f621e2415c87b1055207643d881c8fd321ec3f447c590f61f1241ec88710791d9e44387669053221c4144821910e20823f3c8870fcd1f7644387dc909f213c42f4835909e20d23f6c84f0fd920ce4328832900f2194403476d90ca1db23d2c8730f491d5e4398756902721cc409471f911e1c7a442c8890e3d2106446871e907f222c38f483d910a1c7a2acc83f0ab11e9641e85588f47) (ReplayFast.packedGroup 6 0x323c108804307b2047464782111ebe434c39687330e4e16046628629198e1c0430f8cbb182d08465578ca1084e08440178c7f0896331c2bd85b3197631a43ff884521ea1792634caaf194208440178c7f0896331c2d981c521a61cb421f8505197a00ac6348001084e330c08e8c8f0822139465f8ffd0abe400a108c4270422331c2c0844b087a31fc65e906d18fe32d455790fb194141b665a807f0f5e1dc405380e3200631a265acaaf194241b412f8cb48423109c8698cc3155e328410882bd21de31fc21f8cbd19763db487ad06d04c232d27b6c57b040e3e947b64cbba1a632ec66150ef8b662abc650857b21a6330c10882bd04da3e5c3d588490bca32ee3738cbaa1d30ed41d78298a1c7014403a50d3a1a6047464790d580860f4a869d0d5023a323c5578ca104220af42138043108610ec2248cc7197a31fc2bd85b3005e3e5c03f8cc98f4e1ebc3d587ff0ee2212420780a708de178265cd083030932de3d787710155047665b811d199232e42c08cc70b6615742508cc321aa43a466287ab1092126465f8aaf194215f430f85e1084e10dc2158c7f197a13bc7da4cb987a232dc08e8cc9200631a42508cc31f0631fc87487af0ee2435465c411d8e4e06fc08e854c998312d40a5c05107d9047687b8211057a052c5578ca1006243a43d7820921de047265cc43b088e32f4663849d80fe3e7a0a5ccb7155e328401881151976438c0a58cc1093a05346618c6921d243fc2c280390f5e31fc5dd83d90ee232f4213807f0155052e0a583b3075e1ab41ae414b9972052c5b28c68996f43dc8698cc321d21eb44278211057a2abc65080310f5e082409090f5196e3324877ccbb02f643fc63f4cb7996e084415e90ef0ca60e6465d50f5955e43d465050fb84220af487a8206a1a743dc5578ca10062084415e90e921a61eba874caaf194200c487490f58aee3312874caaf1942084415e90d5040d434e10490d2996f32dc65d50d3a1f60482349c693093e194265bd0d521a6043c0df81c5075e32dc63f819902f6280265bd0f521d232da87ad0f5197e44045578ca1198a43f4664821105de32e411c90d3021e06fc0e283af18fe06640bd89e8a20343f46648aaf194233142bb8211057a43548698031040e1ebc10490f72206048424b9100a20743f466490d302fe440666190ff8b0a3e0a87ecaaf194233142bb8211057a43548698031040e1eb442787af0412043c1d883af0c8a43bc18190f5197e3e0424c865321cf0e3458e47e38fc61e340aa50d3991e084487382ed196e32ec3998727076a0ebc86986290535439e65c8aaf1942331411c90d5075e29ea86ad0e3197541b65578ca121ce41b486a50fb82fe32ea87cc6370cc543be31790ef196d43de07c80f7197e32dc87ac3b10766043432182baa1e717042f950f180720f62877c3b1076618ac31682bb021a32fa2d9c5b90b6632d2874d0e321d107fe0ff90ed8eda029a875c44b07b1434e87183b1075e2c7483690d2a1c72abc650826b04ba438a3eac60304f21c7e3ea871ea1d30ec41d78b1d21a6439e1d883b521b5439612a82530aba004c10650e3998e32d4836c3b1076a41b25c4c37f171143863b980aaa1bf01f405545b387620ed42d985b704b6024465e476d8eda1eaa1acc3b3075e1ab41ac5017a02e42b286eca1b14320e0451350db810e094a86cc5530b61435e2c0844707a13fe625a8ff8a19b00d45bfc10302592d962c2900284232dfc65b821116c9391e42787ac96ff3f7c65083b3075e391c5b2c3b3076a43345b283b116fe3f7c6508aff049232d412a82530b86021c86accc704da31fa869c363196943361d983af06ae43341d790cf1971434631b8ffca19f433c19783351309433e4a98331152d43361088cb707660ebc8668ca11c8f0b0472350cd842232dc1d983af219a33241628e46a19b084465b83b3075e0be464782c31c8f0d5c65c421187620ecc15a82b31c8e157c31c8015191e084466482e51941432e1d983b52193013c1104faf89aa3eba31ec6410c79431e36186eea18b1d4480e50c383c63f9a860c1c10a0d067e05a81db033d42fe0ba86d70a0542f606680cf004542ee3a690b0a11b1d1c84650b982c242de3618364a16b07947e850b38d160c8a858c1df0a9542be0f1854ea15b19ec09e821ca0e30e8412490709f5f04e433a84b08fd71f7c3f541f3810e07cc7d750ab867204dc33b821ca1533c846fc817d1ca1429e2d48af0a14b051c2634b178cea1a6a085c13702722c5a083c10b020e0732851c1d707261cec19e83bca1431cec360851120cd427e1d8816b039942760b58376924f249c2368477185d249e49b846b124d426e03490809753095c3078ba8a133185c06e8462976b04f45da505186fa09248285097808604b2848c08720e7170c12b44eb8d8a13aa822c1630a1e3f5a81cc1c3201e0dda81ac033017107a602381e8a05701a40ac501b835a0d9a80cc113039e0612809c6c10ddd3d9e3c687e29d230a9c7d64e4782020aca6fbc14709891f963f2871e976b19ec1864bb1882a2ebe39087250a0a070c2304ba38f36061a5cdc7890f392e4e3cd86ec932300ec05c490d82c613a23bbc77713222434551c1df20dd24365d88477121a2a8c5d180d30eee076c4c8854d0e4a118c2388b9b016a3f040d08b0d80a23d9a551c77703b6))) (q (ReplayFast.packedGroup 6 0xe40218d3d111a0ea41f98d308753011401c80431a4a09b4316857d03ce00441e683a9092a34dc21d8d330b6e053442c88450b161ffc22883ea8753011401c80431a4a09b4316857d03ce109c0128011079a187c64788590b6e34cc21d8d370dc2154442687b1075234ba647c26d0c5a15f42a9858b0b1e174c1f68d27108a213425488130f62120c7cb80fb05b634ac7df8d2c911b003c1e848798e5e18a242ccf9b0ba51ea61708269040d1de62be82e104d232dc103472d85c605ec7c045a38b8617da2aac27f20e50fde2bb820704060b3416c822f1af636346b3831107ee159411344139b3a0b7c0bd8f7b040d086e17281e70ffa104c12f822f1ae6359413f82570ac60892031c5cd0845003e01f8039008a010c00980110ab615c42ae85850b020f3c00780630932086c2aa8dc1111a348c3d9826d1f2e1eac42485a30aae174e21b8f868b473e5c3d588490f4e204c13680f9029a36ac21184e3090e12a41f6859387e636922aac0110026018c24c83ff043514e621b80e3015911462288096843715742ad8f4f1d76386c6df8f490435127603f8431014d086e00885391f2e1e9c409877903ce03e40128013079a127476c80470eae01f403f8ef31e76108c271855904ea086c2aa8593090e3cd425483ec8ab3004c12b449d8022127229cc22d1db21276112827504fe216477940638aba018c7338e691c5634e46e6872d04da3e5c3d387af0ee2127472e842309c63734409862d0ab63e7c0058e57090d018e2ad83ff1a76349469e8d0b04da018c7cb87ab0f5221243ae85590c3e14e22acc22f1a4e089413a827f10b234a229cc571086e15442f0864921b105362db861f191d003e0a6800f07fe14e204bc07f0b6e025a29ccd3b1a4a34f4685862d00c63e5c3d6884f10f234ba031c2e11a5d003e2ae85710ab60094009801100c60ffc0078d551a1a0f7e75e8d46801f18b407c83cd03ce0b940078d2107be120c24284a909c60fb42118d171a3216342db84e50ab23474427877f0ca63e04255c6db02f214e21efc2e503ce206c3b188130f62217420987fd0ca619442d185d30ab1003e172862d001e206c40987b110ba104c2d78650801f3df431680f90906121425484e307da108c6d18da9095601fc6dc83df001d3df6172862d01f2447c7cb87a70f5e1eb44098209109e12147c086530d2621ec27181790db614e46da4ebd85c63e340bd886104123e0275ac311044d1ed6366870280c7018c1ff8d2280c703e42b88025079a3ad475e8dc10476018c16f8f268eb71ed43ad40639d7a079c6e0806304093ad601283ff1aae1ecc07c8d571f2e1ebc104812102f636723d9c2df1b390fde15e82d9056e0c446c640978862103a031c7af0412047c0318097158905362af855b004a005400883f7029a1ecc7a78ebb1c363ad47a4c2df1e493ad607c80251f2e1ebc104812102f63c923d9c0f90ae2009431687b31e963ac47088db703ce09b417291210ffa12143d787ad09c608244278f810ca621ec0bc86db0a723d223d9c0f90aba15c42ad802500221ecc75c8dbd1c320b947be862d01f2009400980110906121425484e307da108c7998f39009201fc00747b38c5a03e42b8855b1d6a1ecc68f9121090612a41f68e0187ea3802890c2e51efb206c3c187b1023e01b4102400f85ca079c31680f9079a1d5c007885d10363df275ad11f1d6a0b8c74c4eb5a23e354c31680f92242120c409885d10f63ad42a1843701c60fd448c8ea31f820faa890d11f09520fb41fa8ea2a23f18b407c81e704da0b943fe87a70f5a204c4278f7d89061944254869109c10fde7338e691c5634e46e6872d07ee395e25483ed07ea395a396c2e11ca10fde136862d1f2e1e9c3d788130ee2120c0058f9e829b132423d83f707da12a47be911f0e5a36f40a68f4ea23f386c68f814d829a447a396c0f9224205346df872d1aa5448607c911f1d7644843c0c7811f2d448615e82cd056e3c0288fc0f90c5a120c40d8783023e0af416882e5056e3a121fbc3f71c023a8c7998f351b4209b40a6886487ef03e425583f71b7a36fc6a98d1f0e5b18b40f3826d09061cb43fe511d8cc21c0a852c68d2149446e39f9119877a443c34d51178afa18bc10281ed0fae1e9a842d0470ece1fc2420c1d32109206640c8840a22b15fc33551138b8217ea888c6ad0ccd443e3fd8870a21b1cfc885c69b10e21fec1e051098e7e0f02883c399164d040e0818128a20b1574881c5690cc5440625a83eca1fb109c05f50fb8eae1df287bc015003e02ea87ac5b90bc13e3624c862d1f1908462228210a1d309b410150cb840216ce7d285e0823b16cc08e844b0e661c9c31490f4823b04748658fb121d143d61da83af053543be3738f6ca1a7158c2fd50cf8afe198c2b485f2a0db156c2b185f6998f3dbc0aa4cc58afe1bfc3314a95a19e2a52661c5690cc932fe008801b025932f61d883b3076a088400d82bb0aca088a114c2b50566159400d8228997701f40534cb587620ed4650c5cd0122096a2d9c11d07660ed42d9855b0445323e21585e098ff16e43d24c698b76103a2d9c5b302391da63b48202903314fc06581b6812f1e9c3d787570412025c090472d90321eba2d9c3b3076a0f640088220842317047da411d823a323c8698cc3008608442d98433198e16041ec45b3823a) (q (ReplayFast.packedGroup 6 0x46d60ae82a51fed46a609c91a923673e8c0ac51b188d611c459c4141828212428d4c4dd027246a28d7c2af1fed46b61578ff703820c8a186c137061946ae7e49134a3530f748d3c6750965469609b81549c773c047154e239c76388a8d1c5270a09468643690652025467e33b83390d3d2e6e5cd8154a33b04240e6519b8cee04dc7b94aff867a0cc457f519982b23dbc34d5197828e0c828cac4df0d71464e26b86490d412e86485846d174146460dd854ea31f11dc23588f4a31b13742f3518b83a60e64436518990561fca8c3c02f230a32ea054c02f015246163b682029747058c5d19012a307044c0a8421b83ee086c69e82cd1af506260c481a5031544760188202834f1cac392911c82b71a84437878d02af056c0d38156a30306b40c2517f8e7e417a8bec34d135145ee26884d7138d417e0eb905e9d4311241e94e819d423ac2711cea71c460b44740517998161764607485b8a561c023e5c7cb10b5089e02d822480af015c11351778bb2176c5674f718cee3dc484d51758436355a8b9c1d722e30ef48b7d10f0d3d45b63258b16a2d7016425e83eca2d3095c8b3c013003201d2113c317044d45961ee84b2a2c7040415b5161902e20ea8afc119140d02b633b869e815302b400080a8964f28441bf8b26a2bb0bb40cc515b82d60dd241fc83f0d3d45664358854a2af192c19f8f08a2ab0a2c30c50fb810e02ea090d0fb0241454e1898105056d45460ed8198a29f2a1c56585dd15dd2b0602883ea93d32b041d089e8a29b08948a5c01904ad44e6046825680df00ac03750cb8af6432a1efc42b07bd434e2bd90d2a02f04f480b476f89a21dba88bc2cf222d3af62bc8ebc8a73009c29c45d38ae6174a84dc1d5213543a608491389f8f00bc8744651876219421fbc1e707ed05362b9814c841f143c7e341ef83de083a7dbc3ad1f6d45161339144a2930e548174dc18056370285cc38d21710d6617b8358a053077c814504783a6411a7e8c1e11fa120ee0f5883a8ffb079c3fe4f7581a63dd2750c3fb07e63a828a3c0171fb9408601f843f2041451603e85b90499450e27784229bef1a346fb51418c720bbc334430d8cee0c3289fc52915453cbe0ef854885bb0b6416e8d569b3f3cbc1ff83f31b3d3cbe79783f51b5d44f602c83e8a27717142124e838b2a0faa71ec0550399389e7418e3d058e389a741c2df05923a0a77fc1db019e073271dce3b059e0b3472d4e3b9c760b9477f4f01a2763c041728e3ea2770b3c1668e688ed30474117822b19a501be116876900dd44e60e2863d057144de06981cca26b075c0aa513383a607640eb88b2906720cc40a5131a26244cc5c68113134944ce08d8115130944c64a18a1b023228f2510c37b06fe2882897c60f0add2ec62928415176244b62a681b9037a141439584608a9707943aa854aa25718e433144f7811e13dc2115129810e0962893c6cd055e0dd40e0831aa24b076c05a8fc0a24707741e34fff8b123ffa332c6390cc93dee0188f7b0409448658b90eb9042219a86cc4470c51405e80b84aea1a709b40a6507b806e083275ac311056e006c75a50678072359a0f6c0f703d9391e7238204a08300c408f503f9092177a7f9c2ed10b13e8604382569f1b00fc1eb4c7f83d615cc63f4f87867a3df60aa8fc907793d2600f801302513bce020880a9db315447d28f969ccf0af40954e5d88a6211472bc7ff012d166e01a859b025937062bb8fa09b7315dc10146318c620c240f64db58b8609626d5c78502b1369e5cd81529b4b00d46b3c04f00e935462e185f49a9715dc695c02f040d34a631c810105e60ae2693c697107f21ac41f4d23807e160487547618ec61d823afc75f100e025a443c34d110d34662ad90d29993111c0d1c581034532de00a848c991f159415b4865a0ca1baa42cc10102591e0e31c866a8f03032c83d477f806e3fca3bec2e504091de602883e88edf19d409c873f06960f043fa8789104a21ac0ac84b307f21a7a396c6d702ea0dda35dc73b0d82419a349c05b208119463a286ba820f041c247458b837240fa254c74d20390fde13687fc8753097c6b9421b84360b3c1688d24843734ac1728d42815700e40228025002a004423d888d084e0ea410d8d57015636ec223843b1b8236ac136857b07be0fdc6df43df80fe16dc66440ab808a00e410d8d57075203e44468427004a0f7c6d5807f1b3a0b7c134817b01560484228c77f0edd104e2b4825887bf011401c821b1aae0ea407c888d004a10f46e0826d0af6104a10dc3a9111a109c01c8045004a18b424c821b087a111c1ef81e705ca12a40be84511f021dfc3d687fd04d23642254c57d05ca126431680f90b16206c43184830ca212a443282691b2d12a634884a909aa13846da458b8f061cb46cb4451893218b407c817d09ca3e0424288130ef90f7e07c8d4b1aa205f42728485102a20cc290421b875200e40228025002600441ef8d551b7a15f417284990c5a03e410d87a70f5a204c42784830ca21a4c254869109c236e21efc3a9093218b407c888d007200942bc83df05ca09b488f8f970f021e9c3d687ab1026213c424848310f6194426a8db71b6a10ec0a68da687bf00e402280250af20f7c1d4c039008634e401c80431a7a0114692888d084e00fc01283a91a7610f42238d3300fe34bc0c087788753) (ReplayFast.packedGroup 6 0x498601a91e8a4831604801522582b23f267e483b8a28b013c93641f197b20e5452541a79e4a3b2c1178e9c821b043486181a6821b498c0d3860b0c121cbc0f8924103c64184862852701e248e491284e1098e2abc1e8855f021907c60d382970c4a1cac39281f1228a0d720f8d263034e189414b923924fe07c4930527f86a249fa941c1e31f814a062cb8222a03f407c9265155855e401230cc59722a9069e30c81a720c20f4293fc72b0e4a1cbc1ae870305de0c8a8c0c115230149f653d895106962a2293dce8f1be6097c76f4e7584ce09bc73a525fa4be099c1368d409c0b10dc2158e04a28b19743814fe590723f948a24e6d9cda3b5c75c822d1b7939b67368d55045e3592736c23b1cd949e66c283ff1e21407e80f9242a4e32bb455e834b12c1492e03681588c33492c0f09263052216f47e0861924e149de1f98d70a4eb16bc2d68c428edf075c3b74c69810631a2939d23b16652c865968a0706fe2c82688c25d1a2149c683085f69bc737741168de2a4df07847fa524ba4c63b0c14d4eb78e561c943824ea984c63502687cd0f045e347a6e8cddd046a3742714cea91c52126475b4ec381a239c60f180f09a7f34fc1ae4ab992b22b341a58ab89cdb39cc11a8eb89ab70c1492582fc9a7f0c4418142318462356c6a98d3f046635126adcd5b047208ac6b14d5b9ab63622118ce6d047a08c411b8e709cdb3b0c73682351d193b0e11d822d1d8549b62cb8224a4d71cac3814d5b845e356a934c03b23cd35666b8822f1ab1499e3168652a4cb49946cc8d47045e3572932d2651d3208d47375265845a08ec763406f8b5648d2023c04700dd498e83090629d7f198475f52618e561c9438181a71d7f19647ee4ac39d7e11c42358ac29d7f2b2c56ac46515a939ae75f8235047639aa75fce79045a3afa92fcd1104c2343292ec25f1de10ea669083a91aa90a2e1459222821b3ff408682fa8c87190c08641ff80fa097c0ff42058af6081292cc72b0e4a1c0c0d39258a4b71cac3928706a4b319648975257a4ae11c42358a48a4af29442328a5ca4ab3c4c1368e8ca4a737e41368e98a4a337ec771825f1d352c7e1bf8395163d48d639f923507812f161c48bc4a47748ec506837d1465493e2bb9186a49b1d041e0524b820204a2924c21d1dea09e2845c1cf211545668ac8622a48f215c3115245889a03c2921c7410c454906392872f247f1974359523d8e82188c80f902ca4770e541bf8b22a30f097c8c352398376071c07852378d82058c28a84e8a46b443c34e509b89ba426a818c51b206148ce1c28387148d3bd63e987e08317044c0c54e5f88fa397a469c1d7039e234a721ce431dea0b34744523190be1ba2086c10d092124569189233122a0d1445d5233867a0cfc46452318eee24041a588b8a43f0abc90f8374a33b06e42a6517b89c2430a8aec16b22ba0dd28b9c10523390ef639f83bc87df16541f7517181a6117a61cc73f22e1274e39f91728997132c26984dd09b230e2265d17b139a132c4e9522f8b2a0f9a916c0cf0286017230cc55b0c3148ae5ff8a43071a2f22906c64d2396273a1bdc37b07220e4c51b418b87224834841818a8c33157430c51578726455a914c03f0171489e008801301bd489602a83eaa447171c12b5221811a073290fc1c1063d48760088019017d486e00f8128a41f0ce490752198a6a431290bc34b242d48269048784a42f136c901521580320faa909c5c704a948461ca81150a3246028efc1390cea136c1a291dea41f1cdc0e784db022a19249004a9d822a2a72295c4890a56140a822c391208942b61078b308bc7085485640ad8bc602b2906c1d307220ef2905c1d3073221b488791eca413058c3b352078aca15a430c520582260e448c0c1cf23020ef2203cb2b1652101c5985203822a075c1cc851b10da46063fa87f90f121e648c05201826e19dc66351ff867a1dda580c1bb098527fe4ff89fb06fe2c024ffc39106f627fa8fec31f063a050c112513986e644e41ba479b8a361e6a8fdc4df1bed47e608a8cc6a3ef05ac1578374a3eb07c40fa831ca3e7171c7d05181a30205528f8c72b0e4a1c0a442c53d041e1b044158884a25f184c89751ef941a0e645b051ed8e6e192434d51eb8a6640728f4c73323cf3dac0944f7d867a3df28f2c39f1401478e7b79134a3c347844bd84d9169d478626e84d712e53df60eb8f7ca3bf04643268cc6a3b716a48ed4f7d82260e447be51dd807604a28edc33301591b16362816509d1056e08c815aa3b316a42d78a86a3af04642d5873d09b6056e326815a8d43457c4b38973023624f234ec6a10e1e1a728eac6490dd9474e326864b15c105062628141097d47460458256a39f123c28351cd823227ba8e5c6490c9626223cdc6ed0f3606128e4c13920bd471e3278776894f145c08c864f094e05528e2c97108ca25ba8e1c1150c92056a40ec85f2025129e253881d0f0d470608a8188998f331c34d4b3988da11cc59c51bf803e006c06f51bd855e3e2271dc1470645388e0f2908c843738ec71183f9043545d609e84b0944746f48ba8a22a37b044c08a8ba6a2eb0464531515fa2ea457c4fd5175822604545834f0186a61aca71dcf011c7646f475d421b843645d28dec2d105ca3a123f2c3ab0cf61f9485651bb8372140a8dcc47d096146de26e84d91885)))) (q (q (ReplayFast.packedGroup 6 0x187c03980f3001e336c1e98427001a31bc6768ca919ba33ac2248c83223e2c3464a400d8c5a0f3429d853d0b6e102c408880d10121d9437187b10ec611fc243864f001a000c3d185a5040a3292079c61f0b1215742b8855b0a4603cc213862f10f6102c40887ff0dc2211420c90d3089232046318be79982321a43dcc6f19d6330466e48118b6e102c7b185de883331d46708419029518be213861f19d2337c2db840b10f61ffc385884521a605342ef8c8504c21b842248fa1199503ce2ad862e80e70fec1ff83f30ab6339c07980730c5f0f4c7f8801118da31cc8808c7080e7156c2c485230abe0f3c21d80728a47319c6538cad198232aa039c4270c3e204443d841500e618bc5f3814b0832148c6798643199d2f9e638864318d521ee1f38ac118e612d46384811990231b46708cdf04da1b844088ed880e701cc6398be718e101ce30f8051029610642918cf31ffa01cc64c884f05ca21ea291c6e100a2187c29d84b5190a09b42a88073109a20d43d885230ffa3e5c0bc8e67192d106667a84b519f503ce30f83ff07e615842ad853b0a7a18b40078cdb07a6109c21d8c7519c20144560807308321d8c079802299cf10fc8314cdb8866147a659c74b0c5103ce0798486993f006c0944c93884e418a646c7510c5131ee070861b054531861358fca806f00dc8714089811202ea617c53d180d2f9e25a848a881b14fc29d840c9067321463e8c811ff2321a2e9c53b0ba511fe29d853d0c5a11fa28fc53b0a7a18b424a851f106611fa52ed2510251147e29d86e1092a147a4e0c01b091d204615e82e5219a324a2e9c6e10a3d068e0d184270ba61604684843720c632322e9c1a30903109c1e84085810a0224230440b8a7e14ec2db840a881b01fc2064479806e01d20d1d2df0346327c01c92a31a1211e46468a5d19fe0f5c2ad8d0707e6187c6738051029612d467c84810ec601ca240c481092e0f4c2248d0288f3068c64f80392546342429f853b0a7a0f5c1e992a11a0e156c65983f307f6187c1368ce719fe01440a584b519f203e403987630902121c24b85571a06174c21d88451cae33c2039c53f102211e40708072890314ec29e80f90901068e68381a30853010c1eb41a3885233c40d1853f0a7616242c08cb31a1216dc20587ff108a05341358cda885310a421d90d4885343542148c61082a270252ec3fb1a0d27066848d030086341c30f8c7b099242d4087871d0a7e06ac0da871314ba2a8c7ed8be713821d34617834b198d2976081812901fe140c09887210e5618a452e8c1d0a3630c263dc5471e5e152439081032375318621f84291a12010c29f853b1a0e187c6308c292112486c9544c6188523424683861f0a7614f420c8c6121fa3122630cd07008631841eb92dd0ac231ec971845907ca3e2a971c3f319cd4b863a88546a1fb1d444cd44298086160421e83d8834710a40d18cf0885310ac21490fc83474b840d18c8ca5c310dc21a90fd9a12332468141a3884e022487e81971a0610cc0d18d08a1fb010c87e52df98f64b761ff8d06882316dc2085213a426328423052db8a4e42d28cfc3b30d061cd27b8c4dd1ee1221e0ea8067110d167626e919e80c70244031405b80b6167296cc7510c1615340de8462a5af238403489528b3b16741f552d580da01ac45c44c58d121312969c63d0569471e32491c6a5a318fc31d8734a59f18d43198734a59b07441d08099030d0de63668378a5970e5c1df40d58246049406a4f9981963e627d1c115099e05547d184b0a5931e4c3f983b8a58f19fc33e856ea58b170c89452c38e9e0d5489152c18e96036433e86550d654afe1ed84b2a57b19d426a869e900b12744028096a57704e433a873f07821fd43c4882510d644d47d784990d35469e09c84d5234d40ae0ea902aa5731c3c1e047018e861c02918c73d0eaa4ae4311871b0e2e1a5c2a688690a1248c295cc85510d61a7495bc3251fa54ad61d9835d10e61da465152b383f209ca958c7450c514abe34084c4816f049405b81a0a55b0f9c91792ab8b321cd2954d2a5084a474e2ae83d69743474c5d052a78aba1092952c44f254716041eb52a18b120f5a5d0c77715be193c5784905974211dc2358904a53f14cc797529d8ab60f5a02ac05507d11f360ec83be84fb1f3413e51038afe440c2fa529b8c6e122a94cc5a90d3d4a5e039804b00a2118a94ace7904ca3a62949d0b505454a461f383ed00aa1182947cadf0b522b72037c34900dd45be8b783c0974707441d08099174546362d7918ca51b1cac3908628a5171d342a74a71870229c275ec02d1d7918662e3861891a7075446951a38d96468a186c33906193f1e2bd8fc6a32f1a348cb42278b3a089a88fc499223d1f561d687d4a513185c305829aa4f741847f8525d868e0d244e64bdd8b2a15ba55ccab924f649745ee527b86920d344d0526b9ba649ea92ec347136d494600a801b00e91c166e99250821b1c14330900302192c5658a821515ed1c16392870524d5379612187b90fe9374e6e98de4963f2ca458f8a029ceb3ae492e8e189ba709bc132826b1ba5379673a8dd704c2379273ac26d1ce9007600b801d00e94a1e0288e828f771eec3c5528583ae407a93fce991bf2097c7704ec59e3a3b141178e968e0b1c9438286ff20391c16086872b0e4a1c14421c0391085) (q (ReplayFast.packedGroup 6 0x42d2206c3251f12266419b895e881714ec08a840b064a0d2c19c8f891772448c516440b8012191438e853b035606d4389869b10de1e340ac902b00be102c46d901d2506110c7da440b9fb60f42102c1410e1611843058009040a14ec24488ab115a137c62883ff0b4e1684206855f0c562d941e88c6f084e16dc83b840a881b00242068205801218dc31c855f0c5612041024489801218dc31c862b08e2081430f840d87fe103431b855f16ca0f5c1e8844718e2010c63a849718c910365b28c78840b14ec29e8cef19a233dc07d8487102a201c2058205081a34146669091191505060048489098a1cbc0a086372322130a0a0c72f0c1e00240a0858507ae005c5ee44c58012118423181c907c6105e2c283d707a2005c20b44898912118420a84bf89820f420e4d2cf0c6e18cc0e484c28913130400484bf0c6e183c30984890add13062c28008897f1cbc26084be8913005c244842707b112263058bb1114242bc23b8890801f224c00784c50e5e44bc24484c2898b1b3c39a84610d0a10742b7402588e23002007c5650ace0f8c897845d08c610740e384c50add002600780250012400c63b83fd19f9130639584572182130a22cc1c308b2141a25fc4c1097e071c39784629007076c7e0476386723dc22a9d28b0d022c02290c9b308e6231220bc4170add106622e845f0e5e0c3e0e384c683470f7c7cb410382ea416a007c30f0a7e14f40078419020630645d88c0708e211fc0398c368207009400481a30206150c2a9410382061d342a680090ec61066081874d001e0c3c0d1853b036206ac389853d186a274420c8c110a4214cc2a1853114ce31343278bad0dca2fd41cc90310f26408a372c355078d177e3a386e48207003c18780090346040c2ef87638a4a0f422efc53b0a7a312c20c8c110a6230d43248c4c883314f429d853f184611c42398c4900e624c2081c00f0a420c3c0818baf2259040e00780250012068c29f853d0bbd003e0128009034610642a988090346002401284c9061e137c20c800f0ec61424292853302063f54401853b036206ac0da89d914da24cc08a806902a61e1c3c98b5b030520260d18009004a132426f8419001e1d8c29d87251fb6154c2a185250206182c4018c5113b229b423b81151266326c06991e924c200ec0784803804a068c29d864913b6126c57541038a7e14ec08147638a62154a372c527233a468a20cc41909be1324012853b001e149461f89c909362b6a369c92b08ee30f2367c6cf0da615ba20cc4df004a002429f90b50c5e106460f8bb107a1106601284c909be42d4187862f20661c7429f81ab001e2ec45f089bb179e0d2c20c8c3900d20e0449090611841174e3058460861f0c3c00745758afa125437282e124cd0c3e18780250012068c29f853d0aea10542e985df8aa630622e9c5d30aea105418780250012068c29f84df0aa6307a2e9c575082a0c3c26480250012068c29f8d01216a154c5f089bb0ba6177a3acc34715d118be264871d0a7606ac3898c3f13922fb41a5916e8aeb0c3c29090b50aea13240128009034614ec6808553187e174c4e48bed0bbf33dc1a584b508320fd467145d3804a068c66d843d1a09126e036849a8b4b034c2314575861e137c29045539a0212842148c9a8a431324012853f0a7606ac0da853d1846148462490c515464b644988a6707b6274461a8069022a054c3c588030805148e968848a8a4314f429d90b517ea132401281a30a42312c61a853b0a7a1c740da87130c9231347e689d114ce04541a591e30d3d148629d853d095211dc498451f9fa62fd224dc34d083111fe239892888331c740d581b50e263dca1fbc72f08ae131a187c43b001d040e61586491859011613f8226804b0c3c08181a30aea00248018f8307a20f5c21d80250086011429083ff18de3194633826d07be0fda187c10300120c3c2138433086e3ddc644430f861e0024801847e861f0ffc00481a3061e1284801849a861f068c2ba81030c3e1b84408851f0a460f6c20c84c90012174c41a8837109621842a885df0aae194c15e8fdf200631bc6338f5105ca09b4187452380120fcc1ff900318d910661fd80090a45040e00784270832112c223843d0205148e1ff900318e5040e00481032006068c23f84a107fe126e2148c6488ff0ffc63a41038012068c801810308fe2054403849b0a41040e80181030a430ffc6314103a006040c24dc40d07fe31ba081d003101220d41ff8c7118ea400c29d852102f205f4632804302051066004900307fe31e21f8c74d0a8d0f863128734861f32144198c8118c615945f342f185e22162102c53f0a76020c2dd830e81e71d1c85740738c163f52007c3d10013068c2c080091a0a0fcc1ff8ce518f20036028803900e900262c4855b0a760034658800919fa0ff41f88c7719c62b0407980730876105468086e10936003c62040f399fa0ff47f88c76801f1d1c2a34009801a157c00480f319ee003c1e940f387a63fc400a8c77091e0fd425a8ce2801316240068cb10abe15c429f853d084e0f3c039843f0876322c680826d005e147c3708cf701e61e9c3d787ab0eb21dc441b88490ba617942a884a10aa611dc64d80a71ff200241f08ce281e70fdc7cb8c9b057a2dfa039c42719de16dc20587ff108a318466c400d8b1215c41f983ff07f6) (ReplayFast.packedGroup 6 0x331a0b3c45b0dd502de1a58399016e21941de40b78012191438e81ab0e26187c1fb400f801e1d343a380b70816002205bc00f0e4e1c9439180090c8a14ec2b686390c6e092c3a687510e8e1d540e384c90a82151419681cb07ca12f41848667061e314c62889d917f611c423b8759182624cc901913714da02dc0b3430f838e0024322800f0c72092c3a687470eaa1324196853b061e0c947c4841906960ccc4cc4419934e0ce45dc430f801e1d1c3a68009038e191431c824b0eaa132419683090ea21c7429d81ab036a1c4c34d886f0f1a0c3c4d38bf9198e46648158471022a017c4898bdb224a2902196c71d0a7606ac389853d189a2fd462584190b4244620e3c00f0eaa1d3412581c70659106629d853d07320e045338f5717a5105e376906507790cb629e853b18962fd44e885a10a7a14ec19684db18690cb6004830f8c8a1c740d587132215071e00780090c6e1c9439184c30376071c2a48461087604a2125c00f0e421c9400486370496117422c84608497105409441cb861e118a0e4c57f0be503ee1a99122804316ac311400f801e008429d853d186a2ec460380fb08e230da07dc00f01f60084004853d0392115c49441c98a7a0084007853b186a2ec460380e108fd003e07d8021001214ec00780e10392137c0e58bb10a621b4c12583088397003c23b84730392137c00480fb0992008429d8c090396302c293824b875e121a0e4c009049603ec007854f08e606ec0708021001214ec3698c090c1614c40e484170832198a007c021001214ec196854f215e06ec0de81bf12561614007432d804214ec26484df065a272461f841d15b50c2629d84df187e272426480090c8a1c740d581b50e262fb4184862e883b16bc24d430986960ffc8cc40fb8042002429d901d01f6092c49540fb81f6151c26f84c9216a008400486450e3a14ec0d581b50e260c245d881cb8012191438e81ab036a1c4c23989af17b2072c606430997da272461f81cb80d2072a07dc0210a7614f461a8021176203ec61741cb8696466207dc021203a14f423f4021801214ec29e80fb03960c247e6802114ce148429392db203a28fc46c894b08ea0d2c534860b082e1072010c0fb03960c242b380090c8a130439584c50a9a42d40dc85070a0618dc24780210b0a44ba283c71d0a7606ac0da87130a7a16848fc89d0898b13041848fcd01f6002429d853d0a4e14c437f88a9182249642838bac89830c240e580fb0a7614f426083250c1e149c7e984c48c1f03ec0e5869109c2151a2d0c53b0a7a13165fa834b13a11306260830903961a4407d80090a7614f420e83af216a4b6c96785310dfe19a46088fd305ee274408a84c4883b0c2407d80090a7614f42d08bf5113e149c2ef840d083a1534319856f037a166423145a18e3a072c38980090c8a03ec18485670d3621c43fd81ab0781159e29d853d0992136c2a3852713a10c2629e830901f614ec626902914d6072c00486450e3a06ac0da871313aa136c08a8cc7064a0d2c7e98bf686130cb400481cb0d221304331912b01f6191429d853d097e109c7ed85210b42153c2648309259e182c624856717ea2b8c5a985ab0bb248c2184c71d0a7614f41d783b3023a316c5fa8bc10612482a2d3c34f1fa5168629d853d03ca2fd42b3d21713a1148629d853d14ce2ec4526451f8c6a18dc7ae44878c164b3c20b8662820705d40818a45090d141e08d812b098b002464e843721fe31f2244c175090f1b5c1ba445b91061fec1df418b867a062a0e5c0090496072a22bc0d308ad103636585270e6a06fc2a64141873205020e5c0fb0a7614f462589d109b2072c7bf90af14ce24c408a806919323fec63941cb8a7603ec29e89d10012191438c81b103561c4c356840d039624c480e8457189211c46088fdb20c2299c62681410732147a22bc60b0c5211842bf86ff0882444a0e5c0fb0012191438c853b036206ac389853d08e611dc6088c491fb6182c3148a670be2072a206c0fb0012191438c853b036206ac389853d037a034c2a6893108e630447ed853114ce072e626814107422d4a07dc0090a7603ec0de81cb01a60cb4206854f09be1534499847718a2182c9678cc50c51106634080090986124400a906a882f15fc314440d8d2203ec0de80090a9a10342c28129087614c487c8418881b03ec0de854f0a9a1a440e5800908b612ec96787350dee102e2c2866287ef0f04887869886b306ec0cc40fb81f60cb6004824b976204a210cd19907fe274a0a0c51b172640c2094c58507a103ee094800901f60504230860f040b16141eb80170add050607d8129082e0022094c61307c6118a08bc18f025103ee0a0820509be14ec00486370c7218ac29e8359115e22c44ec83f7259e0ed41d983b1023a32d462f8c5b18b20cb45be8bc317aa086407d8487022e092c3b043f78a76002431b860b07ee31440dd84710a9a10ec60943598e2606d40d5853b0e3a002431b863909921914205832d259e182c22b83f7214a06ec2a68359198e275c238843b13650d66206834d06722aaa196c6370c7218ac29d853d075e0ecc08e8c5f18b6315c07d848706b2206c62e87d9065a18c2205c53b001218e42af85690992102c20684891f6a108c2908013003201d4941448980121c7429d8fdb129a046c4c6865913b6482c4d384818876))) (q (ReplayFast.packedGroup 6 0x9de3a7827383c20f1a138c5d910fa21dc43f87b91f761f2411f8f9904e6017c4dd80951f8106be4b9829113020a5c4e5860304ee273c39c81af004225241d085d91fa60d3c1a98989139a25740fc85ab04e109de14881af03c209dc1a98ff484f31c0c2c38e9884ef273414b89cb12e606bc4ae89810c061cf42d58021129207847fa834f13120e6c0fc82710bb641844d7427184e21f2c31141af835e06d614b89ca835f06bc4e789730e92265c0f081b50dca26244ae832903f20d9c13b871b0b5a09f410a8279201a09021b3c74903c21b944c483af054a0a9c4cf86cd1fee40147fa808d0522488c83987350d4a1c0a13bc1af139e06d44ae89970e9207843728989065209dc13ec291130109de30182150a0e09e20dac9cd035e273c39e89970cee1d24148898112ba180c10a85ab066e492413c81b50fa23eec3ea886b10a21af434c86230c8a173c38141af835e25ca027c755009d06be14b89cb0bb200844a483a10e72265c0f0895d0522260410a860304f21f3c7dd87c510a209c431181f90b5626244e681658e9e1b92027c5092039008613b89cb052605944d78021139a4b0c4c4895d12e607e47e689cf073a260414b88c10e9e06bc4cb8215009e173c13e803d1cde4a04314427d9fbe374c73781ef844608842b1914a809f25744c08997042a26244b981f904fa013c10581ef0b063b22027cdd71cde088402780e31a8d09f64c4895d12e607e401e844b1d3509de01089cd258626247e689cf0c36257413b89af02ca175c14889730bf223041ce81f9013a3a6c01e8dfa84ef00844e6874f04ee14cc01089cd0e9e4072010cfd304fa0d3c4cb8367052600821b3c27d13960d3c4cb83c500420a4413bc8c108ea09da13ec9731f9a273c4c4839d23961a44333827d12ba0d0c784427d92e63f344e78989073a472c348866712ba07e40ee8e9d101600f4105852b002637f42ae858302d6096479382671dc909de7ed89ae846b16ac792402182ca26bc0109089139500864b983251f9a273c39b89810bb2180c4ae82150b56008413e862282cb05944b941af8e9e03ea0b2cfd31f9a273c2ee895d13020774192816513120d3c9618997139a085433b8737035e267c01085210fc21f4c7db82351395008633b82150366030c10e88c10fc20a5c42b89cb0c0600820d7c38b0d86092413b81af03660d9c3f5821c82cb0f147e689cf0bba25744c0839d03f215044cf86c3049209c43e187e706ce059481489c88a8325740fc8fcd139e0e7415e85dd084e07740b5852b1d3617e414b8473118114ae7b2803d0331147e129808b8116488211ac9cf12ba25cc14986910a3e14ac3338989239607e41ce8e9d111e202c1058d9d00223c942ad8235044a3b2a295c4c90ea6448c19287370526260414b88c1018625744b981dd069e265c33b821504ee267c29087dd10ce16bc34f452182d60c2c10e82a502660dd41b8909f0daa403a28fc1dd1fcd09de1c582490d8609dc3e887cf0fbe1fa480d821c8a0f3bd41854503869e465a245c4f10915068e2bd81a2898b08548c644c38b56090a260c157097f075c7dc44b78b82108a258c1d72575126e6ef825d1bd5121e1378dd488ff190c86882fc814700bc103876d014511661a4917c88af27741a38bfc834700bc13681a2885b3814709842d1e6d11462ed85dd1889107679785331fe1106e1da87510c1a1cd220cc683063d10362bd85b31f8d102e1d883b305da0aca1fbc36d21d10ef63b990de865b1dfc078430f83d601f43ab411f88a2047a125c0e3230d08662be8e4724cd081607c84990c5a12120e5c58121e5071e0ef8fe683631bac38b8622835705b40ef852903390506287890c816f1c3c386847d096213a44158822801f48240aa40098a7e0024007853b016e14f461184c909be30ac4df841d15a5002625f8525216a02dc00780090c8a1c7429f81ab036a1c4c12584df0282268c5f48be1036228ec0e38115064a0d1419c8b8b176e3e248de82f3178e32441c48b2a836312fc29280b70496137c0d88008828302dc12584df097e1494004814103633f3428f840a828302dc12584df097e149485a800f0012191438e87190a7e06c40d581b50e2608140e58c1f14be05044e141cb816e12fc29284c9001e0024322871d0a7e06ac0da87130396251c1a5919907fe48d20e5c0b709be42d4264800f0012191438e853f035606d438981cb137630841a583990431072e322871d0e3214fc0d881ab036a1c4c0a089c50732146c66a41418282072a102c0b70496137c25f852500121d1c365908d037214ac10286690afe1c1a184c4771839081605b824b0e8e12fc84681b9026212dc20680090cc21b2c29585df0836418429290b507ae08148a38615053d092e25f8525216a02dc264800f0012191438c853f036206ac0da87130a7a228c60c8be309c21d342548fdb137a248c52c84771efa05046128b9f184e3afc5b441cb984230cc5f5834b038d02de00480b70396149425f41cb849616142a4854703721d3487c81ca816f002405b8713035606c429d853f0e32003c0948c1b1f862f9432285310a6630b452d8141137d02de29f800f0a763f0c5f280090c8a1c640d587131e5e151c4df8a5b0e9a1d443a38c2b185202dc616424b8e8e149c2a341cb8a061c842a341318a4e04c20e3c11509b6) (q (ReplayFast.packedGroup 6 0x4b244de4127831a049a5cfc70b1751029e0058003014d18ee2b2863b209a0c8a5c9d0ed1a952e2601980eb01772f2c05d4b7d9f2e00bc8764b698c5a31fa5adc01f04b12d4e2d485ad13e913b6009801f025911563fa87f9104a1fbc0db84af08aa13b2580c3d307a200442ad83ea93bb14cc85d48938c9e146c37648158a4e40723b4c76913b90c7e1a78815243e0c7c390889287c3189c1f0465f8bd617bc2b7418b8e76147404d818a8caf197c32b856e95c70a5c4394ad382020bcc096485b8d96216a35ac6810d6926960b189a4955713548e44aa78e9a3f6a54bd0b5053d29163aa8fda833714b40b6819a86eb016471e417582ea1b5c85f8a4506e9066e0ed819a85a33a741688e7e94e302cc8a849a38d86268a536c73b0bba0e5c8d04a6b844e1c2c02d4a678d961c0a52fc72f0e4a1aca52dc119067a133c09c91ab077129660218b7e8b2b16549554a418732462c83286f08d2f1c6c34b4a3f8a4a3f4251dc6b9196528ce7358d591a8128b60eb922493bb047465782331945251e0e2873482b7136c0ad486183b20f0231fc399128d13461cb886085630edc158444181a61102245c73d09a110661a8841886cf18fc24540db81b60d9a138c02f04e1154e26f8552839710f40e5440b8202102a253c4d9094d276e2be911e82b70d140ad49d989a646a20ffc02f03fd275e0e790308317075c0c549d58e7e476a4e9c33d24091f9629e87e493a30d348eb49c58e6e464a4e1c34b22fd26fe19c909a937b074c82249a78e8e41d24d2c5152031183e39c860f2025268e0b0879a93331d145b4498f8a5a41fa4c6cfc30545257e0da8d0f1a1925363a6854c9297019c0ab49478a2a2102379c7390bb21baa00bc0170ac20f5a378c6f30e1a1bc2499c34f224520563948723102a0dd2498c11502322872494c4b50d25248e1ba83711227172c7d0490da57a43ac8d348d984fe0a6a458c6a30d521cd2457c72f0e4a1ac2456c67f0b3d22ae14b835c9153162c0cc48a3a0c20a8a450c06d1a7121ee33d887a913f1d0c91f489383760f1a1d4d25f075122461d381632109144e3418320801f14ec08a800e866719dc199869a84fb058c289839504f913fe27f881983721c842a6453f8a7e2062446c73d0b521d8a443c1d72499220e39f834b230121ee23e917490ef0d041a6877685ff0abc17f4865871a402240cc605103106be1cc81ae8f9b32e43e648618e760eea425c1d302c60612420c6c10e761bb241bc26d1d2d20d6341831c86f705ac1b840bf889a02fa158c2b106f50c6e015857b0b66080a105c2af063a0c6c394820a90670edc151454587363f5a2a0c5450a8106d60da8dd0902b06e41e3481186aa3f4a406cd151a223432405c73d0b56221a3cdc11b0c9e1e6a404c745211d201e305845c88330abc20c47eb8c92136c90042b187320ac21bdc2b106f62e223f4c35123791f867298e9b05ca3c9a3efc7df05c215023efc7df1c5e0b2c70f47df85920b8c74346fd8dfa1be439a4441888211823ecc52509211f2e157835e8f931664346814a8f87023c21247a98b321a040a547758c164a1a3b0c1e325151d6619e832b154d16f62de85bf0e691c761a28a968e33288c4a7811b131d1c4e915871314660e645eb471386fe29c2383c1971e5d1b962ae8cc28da719ec09c91b320a91ae639787250d711b3e12b82530cdb172c1ba466b80fe029a330ce2b05923a1232cd12b05f518d63a385310a8d18ce01089a48c63182c1f7462f911a0f4a315c74d09be42ba30ac6e90c1f3f3c31145f38be6237c03688b68be701ac03489508bcb1a3471d42a7870e0a9c74887eb1769177e2e484f50845168604885cd04ad15b62c2866a8acf13bc2484545859e0b841728e388a83150416682df1df9150672a82c71c8114ae15e8ba0828311f438b81408a43133434f44d18cea134494c450784ca17943df8fe086cf182c1f2846281af094c06b921286170cc484042b1a1ba0dec9198a2e850b18f415d427d8142210213cc285044909c62be87a8846b16dc7d3420b83820dd20d7c73b02c61454420404f8d0e0c8419182b106bd00864ae804f118208d402788c1035e272c035802112920a4c4c080c312e619b43ba8793041506be4b98271139e1ce40d7427183ca09c484689ae84e3013c23a88c08417013c46080211292079485a908d0a12149410589ce846b11cc4d7420b9392058c96641b58476378a0d7c04f118200844a485d908ea11bc4d789bb176205bc5d189c882df142485a404f92e60a440b789cd035e091c0108949130209244cf82970e5a272c4e4873d0c0606d410589cf009e0e842ec901312ba21fc2d5924684170a5c4e5860302de273439e81af048e07843a491550d9a40147fa8997054a0bbc192895d042a19dc38185ab0616173c92387e0836b0a5c4e581af130209244cf816f139a00844a48989073606d44ae81f90b561b343a4827920863a620dac021129226241cd8297139605bc4e68667241a08d44ae416f83c21d3c372829112ba26240da89cf12e607e40108949073606bc12381e1130209244cf8fef200a3fd40b78353056e265c2b2855f042a088c1058e6e836b25cc0da895d131207e40108949073e078413b832506a6265c1b3827d042a09c21b3c5d90e7226240108949073e013c0d78247218e404c4cf872d1391) (ReplayFast.packedGroup 6 0x1dfc3144cb587c216f42bf86f50bf51ae630386090d7132c602c829514e6084c1138f991eea29fa657ce8b1e2208ec6c24cada18a1d4486c4cab805e2e4a654c34b09610d261a48b35068e25ea1a4c349069a25b257dcafb1f322d1a258ca7b1512254454184b11501297601a8a5c994f29ec4a8833114ed087610a821d1dea3e6244fd2c10cfe227a156c6070c12195c52f411d823a0ab2652d13d1949291e8628a47250516562ca8c4a8883182c220899a994b089c85983e692eb25b40368a7a910b22140858a2c910b0e9c4b9897512fa25a44bb893d0cf61cec4424c9d8c52266c89d4c8980a21dd41f68d190c5131de26490c2984b075c52d405980b2322463b452d9d8208bc78240939582159400b852d0db205ac84f809322a200d46124c89888e4312641c25f1ad5289e6328a1b072e289a63bd04b00b131ae1c48a1a98130df41ca8a3085770db408482ba94330df41ca8a18979f37b4744825f1db52b8e2f685e90c4e4b1c60486f507c1198e2bf8662935715fc38248ab842a405a43bc3e31ee91f6609b8a2c8e0b4b3c331434390ee1c1419d834313551c1638287768e4f1f648524705869a0d244c24631827228b22acc58121e10fae1d881cc87534a54135929504c23b82175c99b2559083639387330c51035e6448d5480b3325438280590e9618a43ba80590e9618a44cd8c9d052a1c1406b8aaf1cea0ffc1d440d7a4460064741405990f20a543828227052e035c10688ab06be0bac02c8322841b083406b8c9d10f20a543828227052e31dc439832100b348e402c8478841b035c14a87050b421564106807307d5035e64e849b052e18c41ae8bcf24720a5c14a8705044e21e43e580d718d518c643c82950e0a089c5719197064201643188c8c95c7327414b8c8315c63c4c5e783ff194932765578c9c90f31c8c43c420d802200647c8820c8ab3156c2b18559041932766e98ca7052a32343038c9c994f32343ba87048f970c843e58322994b0a5c571835d19012f3e38282950b4201cc560856322d11c165e780eb192e2abc5e780eb0ea218a414a91f30e09325601f8ea121892f3e5e78c97179e3252651c42b1c0d32768e88e70992b325464e4bcf979e2abc24d87510c52181c14a9168979f1d443148607052a2abc5e74c9984c209b46f44c8b96ca1aca5e7cbcf04c209b48b48c8a991332246b94c91992235041328d46992309ac1308d6a8e0b1c146488261193132466b683ff1dd11c16382826119211c161fa927689371c1424d826304d239ea5eacddb17aa37d263bcc771be532765578c9b9922326675183ff1a9132461f983f51aa52f3e6488bcf07e631e264bcc971e660ffc6d14c9787e60fd46de4c9584da325468f83f31a2d32561ff8e009923459c647c2570aba400a645cbcf07e637a2644c25d1b35321e5c18c85827e0d725e6c3ed07ce4874523c44300e528de5e68a37145e0e2c5234c8395c60d749354bd39e3e2f4c7594c819a2635141368d8a98ff09a46f94c7d84d609b46f64c799bba099c73c4c7584a6052428f4beb86ea2fac0e6420ba1ca3d94020820b041a156c63a4c7798ee09bc1318ede98ef3c1c1338eda98eb15748a64c738766051c34681cd06de1cd2638c95312ae0cfc4b14c6f9d6208f46a741b5a4ca39b4135826f036a3432636c1470d1a0abc1914a3786fa0e5c51b4bcd872a0e841c48bcc98d7095412985632429319e3a2870298cb0e3c1cd839d148d03062f485ed018230fa3f1c1370fc642aa631c0432545317e03488e898bb1a1c1914c5b811a096262cc73d0d3d315e96786688adf0ec439a8fab0add314e0578fbc8ad716f436c45618ad615842fa414980320522628d2d1091d3136511871913952ebe3a78bae98970dd41f64c499ea60882620cc8f07d530fe34387348d7322bc35c865706ad30e63418351113d30d63a1919e98670c6439a4c2f8b7e15be368856e8d1341f4344856e8d1f158c34746878d161a1c2b745c98b921cd2355c4db23d91a3e2b4868e8d4b1a9435587348293007c0a44c2d89b604640ab4c2b8c7a3d62614c6a70d5e1cd2613cfab04ad2f265218389179130960a2913c982730946098d98984b304c611c3f51e2d304e1f983ff1b1d304678283ff1af9302696386b2980f16f437e85fa97f72fec394889e97fb021c491825297f719745fcc7430e052fde39487210d652fd669f835e93d327a41ca839713ed247648e89190c92247a5f5c4bd07d12fa60808022970703b407381cc96fb2df45c188b9023622ca5c1c115023223425bec8c1120e044c46b424f849e32ea3bec57d00621df2335c02f230a19aa4c5cb8f13160cc45c1466b805e19aa3b5c26d16f90c3e65d830f0ed52f9e17082e51c992f9631e82b6979f2f3c5f28e0304be3baa5f2c26104da379a5f1c6e70aa1141e2dc8506884b13f42124bdd9bca0f0212dc36f04b52f6e03f8b7c823f00b408f849c97af1f846eb8e931d2a3884016880588a620125eac26b17a709a47094bcf9bb23a941338e768fcb08543f24541a17a03c2168c54105a238825e5c5a5252d2f1e1d581371b4d0c7e157831e9787404c81b8f8e978309fc2d04bb9831a07325dbc60b08c21c2c8e84bb589b641625d7c6831e012eb62d5834d0d392ea60e9833d23052e8e0ee9014840315ec1004ba18e6e47524dec1d30722))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc8de9235163619240d342b18ea2078c86190c500e63dd44cd84410b8217ec68c84f70b0645ac3b49136855b078c8448ff1192a162c31840c18ea240a48448073133602160429167096d02fe3a8804f0126016400b80c1017e0d1c19d832f0e4e0ac44b3896921120ec415686830c5232d435940bfa186137c02c80170126013c06084c9017e1c9c10681d700da04e40ac87850f1220843fa83c10e1e1cec8b284b316920f6c7ba40bfa186137c02c8017009e03043a8908907c247140368ff1017e36241fbc3f31afd0f863a8902921123dd4644808481b31d140498017052e182c43b899b01b217b436386850ade41f451a85af19a503063a580c107c21acc32a865b0b0e3f743b48ae30c510f863988ae310f108461fb8b4e819f178c4fe40c1913e2fea027c297019e0d7c1ae832500b2005c1088b3512da31dc03685af01822cdc39b804f1402470c596404f809e45ea175c1cf1769084614b80cf06be0d74192809300b2005c14a82110d1a051c63b80c1027e013c393806d03ae13041e087f50fe21ee44358fbb02961f2c109822704863dd42d78afa829728d459085af022a2714508404f802e0a5c1ae835f01821d440f190c5028e1a341d982952052052c0749251039a013c85286430c761242027c2270eea013c2b58628856325f41c0896a8423033c8bd420d94120e645ab414b829648e42c580f103323bfc066812582460494011414b815e02cc0c88c86810b1d44039860b2506266c04284b681831d4486283b3021a18a4060868b0df904fe39f873b16c5033e3a5829700b208344ba90c30d4e137c597814b017e3dd45958aaf192a0f841ee8d490b16368409f822f1abd02fe0f190c505d608441f383e90022006406780f1089a02fa0a5c20d052e016486184df165e2cb4356829515e61d2c049916724a2052c7ba8b2b0c0a0f7422a82b1166e2054830841f1662101c246847d1e51115679a8aaf20ce3a9c1178ecc85630c9436e864f0dbe2c0c1a887e51621083635c8c770e960c940498059041a430c35681e308aa4a343148c670c0e32542c580f1207218c439382b103ae01b41a8810b02b21e243fa83c10e762c9a318d08921aa066222ac625195a412a106c6311eea0e9c63b832501260a5402c80ef21861ab48628779041a4a346338ff12112149439381d7007201d47bc815d08aa2bf45a88a1116922d5c5ae80cb0272003a22ac1d7074e0e6439d8a09140e281450583c10a7a04e423e86c108a91de642190c48e4f25f41cc893c8ad707144a3816b0ad518c631886b989be430a318c74b05d618c435c83e707d2004400c80cf017e43140f19244817f346486281e30a6a02fc07846b98e9608465238073218a4a0c1088815205234645e646318e96459c0a5c14b0ac61de403990c50882322440a84228a5b076c05a80f08a27067c05a858a85d7083494682ea884b0e4c1c88a1087c308346918fb0834f2bdc5a08b151f31024e049805912a2016414b809314f6109454483e1034e0d2c608442587c2069c02c8297012629ec14a89511822304c1988c95044e29dc91c851287c30c940d38059052e024c53d895103ae0ee43f88fbb0fce32c41f08a8906ba31dc609876f07762a0c34684bd0bca1f2c1528a791f5a2a1486281e3192a14947e08b0087c3016414b809314f625440eb8325034e304c63b83bb07c229dc1a88a7509be2a0452d8a8287c30f6c53d81d707721fd4412905709be2a0a1ddcd9507fe3c720d3c059012625440d383e11511069e0d3805f00b20a5c0498a7b069631dc39f83bb15561f643f88a8314ee3eec658919687c3016414b809314f625440eb81a7002e1d2c63b83e1067a0cc453a8a77055a30e4341919f0c522a2c35986bd0b9e1cec322816687c3017c3ec8a770d06322a0d3c32500be016414b809314f625440d3800d18ee28b43ec813914ee47ec54141a78126016414b8a7b064a25440eb83b90fe23eec65887e715120d741af8c770e7e270c1d98aab026606b4541868d0bca1f2c15282ef14f20d9435e86c307c2319c5454093834e024c55780391ace109227cc4f90a5a3a6411b8d988a5b08e411e8d4689f33c14744823b1af910962128e891cde08cc74c44258a5a08e41158ec68127024c0d343bb8e7e0eea1fbcb3512f6283c9018b62827f0a5486281e30ea23d4c93682250c5232b439a86f91a31024e83390c324a2459c09f829706ba024c00b803907a6321402790c50e4e1382049c0e901d603bc09f8297052a089c02890c308f20d741af916724a24ad43ba87c9218a1d4439a83f70c5216fc37c877915822fac8398d190bca109427c8093055e05da1fbc0730882177a09fc13f034f069c14a81fd844e304a0d3caaf24c904fe63b874b064a0a5c14a805901c2017c07586b906a2223c86186ad24a204fc3148775228a069c7f88039025a431426f843b07ee1f845eb82e503fa2f9c6e388051c950fde5818b090c62259a09fd0c30d720d4483386250766156434183e122ce1d2c00b83f7115a197c3208323007204fa1fbc3b301d203bc028888507d22fac1fb85e4910b110486246b980be31dc3a5832500b2005c14b829521921ae43569241251a266c31487030bfe00e41e990c509be4224292888516622cbc5888af3165a2cac23e83dd115513ee27d84f325491ae63a586b91d8a) (q (ReplayFast.packedGroup 6 0x123c265807701d61da4258841d14ba065474040a389c2179485284fb0c8501ce03b80ef22ce0074928803900463de480185850aba013c14d800d21324a8c1e980eb00e61d0c42d87c3089e14dc3da817680e701dc0779167003a494401c80231ef2013480185850abe359c027829b001a4a8c07480eb064a01cc34183510646425415c836906da126c396909d051e22bc26487e10146042c898915f127a25cc4de8976821739441f98e4a81472c3c5838b030f92259a039c07701de459c00e92510072008c7bc90030b0a15746b3804f053603a4075835700e622bc32f828f04b20da48ae8a5d060501ce03b80ef22ce0074928803900463de402690030abe0f4c00680eb0d4e01cc26384fb092101ce35784c906ae0af403b80ef22ce0074928803900463de41e98427200616146b3804f0536003495180e9064a12a437e8fdb087629740bb836104220a0c52e8077009e0a6c84c80eb01c2017c24d80730fbe1854085861f12f101ce1068073100a1b4c05186e31e76386c1058eba8147028c79c863b1de11b4e36987ea900b2d242358b608da70fcc30f8b331632075c36947eb87e6028e7018ea51e5639640bd807f014508461088c288fcb494c79147e1827e2c3c0398b0716061f2690189fa8beb2d042358b4c8ad315a42fa476997a61f245ea459f809e1da210fc60d002e17ac2908687043e167a3efc7d91e45185624d8e9b1dc63c8c7298dfb006218523eccf191bf2082c74c44eb933e13ac4e447d190f24a3420d47cd88ce11d449041959d8a06541178f4d1e7a3d2c7088ebd1cc9065676a8ecf1da638cc75e8de080e304dc5de4035806a06540c780708f9309bc41b40a3805e028c5c9857d1e9d126e6e9849a8f83046c08c89448f670a6481382a28f37013c14d42d18fbe0b423bcc5c11d311dd6031870a87df4a241f7421184220a3a3b4c879251a106c14c435983820d623acc74d0a7e153205dc03301751d1691d8bc924e51cc62bf85f88e4f18242cf46b186be0d5c3a686830d611c764aa832712ad159e1a0875887d7450c2b48566820b042408283eb05690ca61a0833b0652264a37ec5250951172690392ce8b8b17142e446df8226055a36ec5b9049d1b56550846715350d0e1a18c710daa0d2c8ff46d58e3a2afa363c6f70cbd1ae61d0839517291a3e2e585c70d491a2e19d83410c651a262388ad487670ecc61f452f8a5e068202cc059194d11664bc8347150d115e938845908ad016602c8b11066a25b2108c5cb04220962085c10b145a2ccc2358b2a8d0b25e45aa84cf1699197e39487210d61122603184891941194634787348c770f743e046378aee02a22fac55f0be918c65a98a6f0b5e27ca30ac07d172517de52885ab14a515fe2bf86fb0b7a17da2f1cfd9023917062e082df058e38fa2e0cefb059a39422c3c5731f390e1e1c389a28a2314445364583873e224a246c1d30919115639b8454883f075c20f4417839e105a2b7c56f13fd04fe632813e8adf0e3c50c456b868a30b2199c73f066514fe01f8ea08a6b1d1c40a4521802e197a15dc641057513be277843b0aba108c00f855f09210476109811c89ef0b943d944c183a21f32007c1cf001d129639c8614893b0eb429f448d8a76224222ac3390fd511061cf879a884b075c7c3441f899a4aea20bc1391f45103626d8882880f09b4206420d841a2cba1a4c34924f90fde2b1801904490f8656f8abb069625721c6c737082d0dfe8fa905c85fb0d145f842f1867e0cf44e642b1893a1dcc7ca42ad868e0cbc4cb42978e961aca14ace271c9e3a5c1668ef884230dac181420b88622f6a0d3c6750a41052e3448734810b2c3c0428b02827f10948f28b368083010417840d98c1a4a02060cf530449024e31b830280e71c9c4b64059868e0cbc4b4404f8182016414b804f14f6024c4a8807315161d1406c89e106fe0e4453c8a7522aa1b348d7810d0372070c61a8c73151231dc65440d9809e01640399219151501ce0608059052e013c53d829514e6024c1c98399070229d44f08a7903b605ac8fb82af0e421cac36b86d506e2248c542900f048e168463990151fda427c0398a831502043c1058509026629fc23e84cf0f021f443c4881f226a1294192864505f90306027805914ee0a5453983ad052e29ec049895103ae0cc409b90c521861d4426480c11516205429a8a8513c22a041bf8391001e045453c8a75019644d40868a7f0f0a19447ba8821097621ec54140c1a18613243a881e3026e016414b804f14f60cc40eb8093002e0e6439d838113c20f0453c90290fea0ec40b58a81150a1e24412887b226a2a0c087901514e202bc0a28b82817f0dfc8834085873227ea027c04f00b20a5c05f80c11402021459580d9166e41842328b2881b30a5c02c896d039e25d414a8af301260e7c1c68b03163a03641a48b350e6e27642628b2f237a2c4206cc1cf218613248628059052e137c5968b2f022a04e40a984650f0a2ca44148525215902163a890c5009e01cc158899b0882205404240c180b20a5c05f908901822ca42328b2a817f013c14b8059218a430c05f8349027e14d483084e101b247140368ff11b122c041fb413f80b20a5c05f8349218613240278093052a04fc156872703ae0f043fa87f10f1221ac7dd82b100da13040ac813702720834108915f0296) (ReplayFast.packedGroup 6 0x268e5d0899f8e2a47b22c9c99f07fe164a4cfcf3507ea36fa44fcb5f08d62d1a228c45122f10d661ac851f06b2427a189c31305320732328ca0d0a322d322b7c149065e194412b4385a3de2cca1c1c56f07060e1444f41078972041a15cc63d05721cd24c9d0e7166d251e38a86988cdb316c1474413a3a219b428f408f811e104c4a3425b811a251c2e5825a93230fa41f38011253925de2d4869c8ef349d494746b98b0a10a2330c26f1a8d13f61b08d28882713f42114287850e30ca14cc08d06d2104c14c46198c7204220e3d173038d04fe30c8734810b04fc35c8084838f071c90388348a9325dc8ec85488b83170433087788d531aa42004385963a0e14500498d8d260a3c1fb922e87070e0c44f498381e203440bb497b84de37720dac49b03de06d24bbd1d9151125d673a897518f1168e2c085a292eb326473a49219b7e34e41728d52836724844f040e583660392132ce6d1466099493246b98d72289a4b6cc47139e469c61d496b872e41a241ac83517c9236e07f90b48d5324841ce89f68d4723dc46788ef11fa23ec90788b68cb344cc4a145bd8a1a236a0e4c6590609071607c84971ef5049e86781c90d521a8c2de4117838a049a07fc0ff022d161e21b8586883f0d2c20f422180a6088236cc74d0db125a639d92ca851b171c14641f583ea2fa2093c1b9024d255e4ab8dfc850b0cbc14249579dca097c74e494b869a252a4aacdcb1c2e1264704494f869a2a02495cea91a8d24961cd839f16a124861cf839b1515235e5838a1f07422eaa1c1c39b0ade0e0c51748af8202458c32082b2915b14cc0d0471d8e3a2c7a455c09b11ed1dd604d8a7c850b0a1439a42b58eea0fda084c2b7056a04247f7489f8ade2e146358b02851b0a348e8489385b20b4c16d8e54912345cc15948838b561f7a1ddc8830775222e4ef894f073226a2234c88b08ea11a4618488b982e11bc6024885989e0e64534488387f60ff46cc4877925a11ac490485b89aa19d409c912109650a265c38a21171d08861448220908711c4232847312490a9e5678ac9158e2aa455982a715310ec61d88c2f185120de33b8137233120d61d882b290331d1c80e47cd8bca3292334c7cd125a11a460e4229862208a22e4c5c90cd106660e181bd03310db6189831506da251c0e6481587323152402c67722191fae3018601151d1f8626f835e8fbf1cf48ac8c588c83190484e436d839a0db414c45e382f63852112c5e304491f2626f83e88f87429c57747b58f6a146c28c8ace8f6b27dc28b89ea8f370dcc40c8370857732f415d46438c861cb444542bb8446312415d811c820b041415b4769a1323d6c1fb436b869e01ca049c64301261242142c5cb06d62d6c142471d98122f1451c46538bba194a100c5511f4a080237cd03f0f551b663409194867f2734319833f13111b4e51e8bed0a2a2fca34ac8d712561454497463b8fa218567e981768bf714c480845ed89b2135c4db45e9832a2b8a0b3c73b02cd0ae61b582b88b6718544f5809911c5035e64880d68b3316e41d9444d93da0e8456c440194ea1004552400f826e003a200c3a113c90f8641a8236876715ec2d9820686ef36341728d2c86930f8492e8633069a2fc2162c34905b60b146a143499af60b046ab432980220fb211bc32908022a520a5c14b046e3f0c4c6817701a2078c69180f0829708dc226804f02960dda11bc3b302963f0c2cc804f046e2a248ec8a890692254426e8f10846f2abc11b814b23c116fe02787511fce07943d945498b5a2d7a258ca871516175c53e43779f8617cc1a491e11b09052e0a58377089b435c1f843b39f861d343b087b286ef052c3a68377215e26321bbca3b02950c8619080a1013a235a190ca4b0132246215cc5cb0db1053e92a8df08297052c0f18fd302ee03440a780f0847b016c190414f8296053c05a9062829f052c0f1854f0e421c8c079804f1fa60ddc2fc82b9068621cc22b8ab9243e176c51b8f1f1e46366c11e814e857317e47e983b3182249e415c8aaf04d612c21d9c5f913d2083478343778296078c2248548838f45cc15b414b82963f4c0e382a282970ddc3a38fd30f663f4c15181770c1a0ddc3a38195002e17a42f685470df20ecc0a58873099649e20a7c695029e258a1bbc5991fa60a8c31286270a9e151c0dc844d0c7633247e9837706862abc1824377955e3f4c2c084470bf616fc2e18377146e2f3a31dc1951355113622680bc8b333f4c2cf82a28643465c1f3913d0b320c8230ac0a1013a23321fbc61707ed08de11b8cae87ef0374147425584fe07bc0bb831f04aa0fdc12941ef84fe07ba2b3c011193d13ee0bb82a301a20a3a243c19501fb47747a480ff01fa2e0c4c84211890e084463f8e8e80f300ec03c819509f5121e1088c7d090d13ee07680e724d112c67898d8b04763a3a24ec5d915c110762b491148803159c38e43b5810e0cbe141922286530ca41da8985065e260a1dac347066a2e02191d12f1fa906561d78194846f31bc11b82391b6d0ae614d8401155e3a3214dcaaf1a890a668b982b8842337b4744826d1e0d08368bb914e80e72abc039420b839e1272039c073032b0ed40bbc79b0531042e3e9878a814709a470c407380ee03bc075925122ce0074192800d0072400c1e992a30046359c2af85851ef201cc1ae80a31bee))) (q (ReplayFast.packedGroup 6 0x15634983f700aa2632147c2a302ee18341474035832a00d21b8c50910822b9a1b6c4311f2a01fc870433f82d622bc1b843359b1a0b3c6ba40f58c7a03d2194c5b91f3643d218fc3ab074e2c4217ec2fd239a279217ec1131539088e29490b482930524045411d8e521c8c08e822285eb01b40eb87410b5a379403242f18272073c28780c7022a1e3a153c5851f190a7e0bd8060850b0cfc14282f105f90a163bb834b1719089603488e284170f441e9855b065107a625d8594820f041c0e641bf8e5e1ccc75b857f24b506a63569140834f1d2c17a412d87860732085c8ab1675041612f8edc81ff070c0b5866c81eb0db408240d38abe156c75a40cf879a2da2063c1631f890186030893c80cb0d1c1e0406180ca233c03090611406013c2388a0c80c30194467804f141a2844030846b1409018603288cf009e283439c80610eaa033c32280d31412031c85785a507b60204507820b10b502063568fd280cb018495b8061019e034c504813909a640ac3c2882101fe11cc7e18a0514062ec450384e114164a6c356847d1e1e0fcc257406181a6282409c80c7140206fc467810b00c20a9c81587850f1220843fa84b322ca21841ed8a0508e61cec2318a03142206f48464061821604b44fc80d3141206fc46780c303ae0eb409c853d1132225c387871b0cf219ec43087f50ff21fc43c481b71f7621d413d8081050a075c09c9135209203d4030806700ca1d6c0f441238272134c815410b868e2782067c9e101a6282450380cf141e107c500875503ca042c46781d50cea133c033834d20921e143c6882110de3ebc355847d1422282c293854c8217033c5078a0701a62824063804f141a1cf420f8a0113c216ac1a6890d034e0f6c43785a5104e28147d7847d08ce282c51f8a02819f033c467804f141a1d34063810b0d6611ac50285a50f52078c3ac928282170a7c19280cf119e013c506874d01a6282450384cf025a27e4063810b20921e1423880ff105240745018a050a1241840918fd482170c940278a0d0352075c500835506a627848af89fd02ae042c7db40cf844a0c9409689f903aa034c5048a07099e278403390490f0a1f740bb8baf019d0896070874d01a6282450380c700d211b4502822508e6280c5d88a0b08fa01dc0ca85231b050bd635986290cfa19fc29042258e9a031c5fb919f13fa0cd44f0412d844a233c0968a0103ae034c504813913c20d1c269902b0f0a1e2441087f508da0f04502870f257e4262153c0d314120a162678a06844b04b450081bf83ae034c504804f141a27841a388870fea1e240adc13909a6492a096c293141a0a4423b88ce81b7137c7e140d381a6283c06d862b119d036e06d8a0d01a6283c26f86810e9a031c070928b1f86151c2a981bd037e2804284847b0e6a11bc35e84f1140a282c230840509ce20c43fd8887064a286206dc0d3141e031c26f86810e9a4a2c2a381bf0e6a435c94640d381b628440698a0681b7036c506847708e2233c8308a0281b7031c02788cf08e6266450140d381a6280439f81d706960f043fa886b138a16bc4f040d381fe281426e80c7075e07947e190b50a12281c06d8a0d08ee11c44678a030b4a034c7ea90610a4a0f8c8b581cd080a2844505815d0c9240ec142882c81b7281c85a875501fe281426e804f0526036c467847300d2075450185310a4a284439b820b025a19dc4fe89e10b5e056c4fd831f044a140a105c34d13c104b632487370d36466443781370f1a27f42b585a713f5031e0968a0f0e661c942ff8899112e002407f8a050c16185c50689f908ee11c439e85a9075a233c50181e3215e407483084e10a4a132450385091422282c32486c11a4e129433986770ce217442ea89fd0f46051c3b2913702ba082c43788670fde3eec81d8c69081e031c812420b825a283c39280ff140a182c5068471140611dc4678a0720c2284432490af0992082c49e412d8e661c9449e80ff140a182c3098a0d08ee11c44678a0303c642bc315901d01a6418437e812d0992282450385091422282c22f813908fa0f6c62584af02ba208c4158f8e81ff11b423580fe853f01b44f0428590d6082e5d689e08247048c508412d8c2e182c392843b216a407414f4123880a105450586c1210d03fe506804f119d007602181e1075e0c940278fc3216a03fc7f9801d025604b42768f6b0522034c2e3874f06a61a9c142837b0c5640a47e6868923d60a9a00ed0b500863fcc07f801d075e0d3c1aa82f5024603f60cb80fc82470a4400b81e1075e15040788fc12472048c209837125460f4c24d908d0415171e5bf835b1fe613843e690a48a3f010c0f083af14490dbe28f836f04b6171c89c401d808607841d7801d24a2459c46d8790945b013c543846b14fd289e1a9807287c30f841a14a219b8a373c1308dc2943f0edc0bb46ef8e761bba50cc077029527fe29490b093d300bc10149df937e3d9c186450583721412495cdad01563472111c31904452036406892b04d2320a258c88d1635060e0e8809b0305083610684b08417013c1058950827f0c6409f420b951229e453b8a8b13c229cc5438a7f0e7a19dc3618161026e082a3e6c2270f990a1614286ce84a7095c12985cb22b527662e582569387303426e89ae937b2c2c2358b0493572ff40b590da935302d4454c1db1151) (q (ReplayFast.packedGroup 6 0x2fa185c1d7061502fe03080bf1325037e0ca8cbf01be2892226c67708823dbc62c4441839e4692219c113057d0f66152864506050f2e0e989a0875f11dc2358916874f05e41d389af0f82261a1d3c113022a2e5a1adc2c71a550c0e5578302857f0afc7284089887e022215fc2bf07fe34ba169c05f02950ac613090f483130ac472982d3031203ac6e3826d1c420c262c4907a8313062469742d38562394c1698d2f0612187c7284309809e25e416ac06d150d0b4e72882bf87e6003472542b18562109c0c485591a5d0ac60c48d2f0efe388472882b1045e419c71842b1857e0ac46e381891a5e1dfc7108e5101c212949278e34857f062403b8d2e8563112c0c48b891a5d06261ff8e5082770b4c15f82d51c3d03161db8084812f411c3f9885f0ff21fbc3cc87f10e76074c1d3853b0d761b04425903d246e18fc444802d079601fc7ca862d01f20ac442287ff1026025c24180c5091a12b409d883d0eae181444e40e580d21e343bd80e52055061e2368308823f1454360816303a61fe43f987990fde217c4258187207613a43778fe901f2176408f415383a206243ca87970f1217f4072815286b312ac37543458bb2018218ac34522d9042e190810b00c10c4e497892d0bae2462010c0211276046e08d8952824f065437f8126861f12fc89a42d1879601fc3af42a98a46234c32c429588760f62146c24f05520c3a13cc06b00da22f2132c3ab0cee20fa126c04f12c1087613a8fe483c31b842198c16838f47c49584199809e02f20bfc19902fe05f46fc41998bc63c82038c13900e106460e99108827f3b0c0bb40f587863f0400740f186c6141a066c7bf0499032e21d8488803b1a5446e850f1269003e557813f001e19e41e2829103c2013c1d78fc30992064406580e922ce03d428f89bd01e20a5400e80cc81eb0c941aa834f113e0874235873d15ea131458940f181e2032c074813f009e3f0c26483c5052207841d7851f137a0a542a4835b0b820c5407a9287098e1382078d067019704fc02790b5078a0a440f083af019614fc078858b04f231242ad834f06a60c4421489bd0b92194a065c00f027e0644036804f1f86132485a80090cf20a44736926503322d1457c846501962cf451f853320c22d640308b610bea058c0e78115073e2f1c585834f16310666007813f032201b402790b5052211ac30f862123622bd46b18a3f0a66418410a8b4300c22d242fa8b1302c61b040e78441069e2c120c8c04f12f211ac4b8413f801e19e414881e1027e2abc0c880171cda4994132826f003e095c4af855d1f1906465578679052203ac8b38c8f093504fe55783af03c20a441e28017027e19e433e849a827f013c00f81ef13b204fa0a2cfcd24ad02ce18b8c48801f2abc007401f8026007c8b380b2801f013c0079061158502ce0438540803b095c4ec90930e05003e85a8fc30cf6091c00e8017078a0a440f083af019a071c1aa834f001e0664059819101ce244c04381cd028a15ba007c04f001e083433d8247075e078414883c5003a3f0c06681c7069e0d545168679051a0c4c577428d851a11342338acf074227aa007c67b048e0ebc0f08291078a00747e190b5019a071c1a78355145a00242648679064a28fc299800f06261fac39c82d1089a0e844f189f113ea279c1d687810d8219dc38f4313809e258456e89f315da483c55642d18bb20a32007c96515b227dc5708a9315622bac1d680cb001d0a36729846b12b627b408a8ad0838f42d42848291009e2a8436a8359154a2a6c5468a990e721e0451f85330f9e2a7c200881c819b0af4066911105a1033602781c7019a0a344ec8c290e6a0c541ad41c78626071a1accaa50bb229d20ccc19906b119ee33d867d8a7e42d233dc679093628b233cd0d72169190e96d8b60843b2a1c5a28af916be2c6409b86770439131e2f281470c86131a336cfbb0fba1b22330cd0d0cc23552329caaf05a112ae386894687d710dc21383eb1ffe37721f5c613084e10cc70a84ab1c160f6627783d9002600541f544ab884e12ac0948e1a895719b46e68031086638542bd81f70c26173c21382e50ca61264271806312ea1ff43d787ad0412213c7c084ab24cd19b621390d48007000c1034613884e418c309465385ca15e43168499040a206c40987b110ba194c3fe4613886e328a205c40b185503f60ca80fc80cb075c03240c78a1e031a2eac1e30eb1045e0e1811683e706540f945d18e8e299a13cc05304f1129602784a4817300ec05c85c7832606545dc45b3a4a61f622d1c58518ad087e2f7821e8b2b076c629457f86721f8a2b5d125001a169229ec5b300c21dd446f4523839e07440e988ba87eb148c78683f51b11148e1f983ff1afd13c64aa84f1082a125c70744f1892a12846e444e7892a34d225dce29097638bc24b8eae897712542508e2488c74b147f584631b6912be15184a58b46418425240ad815a0c32252c5811aa1118e00992a484c7377473c826324fd04160828e8c852b1d3c15e81e1075e013c13b8a27038e0a5435682d0825b075c1c88fc9175102360ca900f04fe15540f78177011a0c5c096446196821764610445f8ea218a4603854c882b105469e8e6907e6003472d4431a1fa29fa20ac3ff1cd1104e26f92ae881f24ac79f83f91e590f8e0d08060879b0bdc0958fcd2221) (ReplayFast.packedGroup 6 0x23fa01bc03716da0794012874f1302007c47f8b7100b62dbc7118bb116f6153c7ed90b516ea137c50a850902c62dcc09187870f264b3457b405b803e11cc47f4037803e23fc4c081d5004a0edc01b83b90fea1e240918b7309be007c47f847708e611b45b78b710c6a00f45bd4025804a2ddc02d807116da00de01b8af680e3007c47f8af708e62dbc8448e23142a0e845bd405b803e01dc5bc8a910b5e007c47f806b1b3100de1cb8395006d00f65b68b77003e23fc2139089176228545ba81af0a2a026404b403796f63f3450a40259f26007e01b801f12ba075c0278add152200f402d87f90fde01c457080ad13de11c456291eb0e9a1de401240ad88d62b443858405207a2b6c5d88471158901c60278add0e8241847e68ac513de09f429a8ada80b725a48a48ae11f9a27ba012c95d03ae013c56e8741076e2b7c1a484dd249a1fd43fb847110d6215c562869f20c21c6c24e9242803f00f401b83b7002e05dc0f1804f003e0c9419d82ad24ba0d1c4c486830e9a272c012805b0ff21fbc05686171faa18ac8cf84052132153427a869300aa1424275912705720c7202dc9692292273c7e68948804b013c1a389cb24ba1d340e9894923d611c44d7401f803e016c01281d701590096056807108d600942d6924d08d602b43fa886b0e824184230862b203e307c38d84dd0d3d02b623589ba80e349343fa878908d6056c60c405b809e272c0eb81050fea1e2402d815b186d016e02789cb003e016c05689cb03ae04143fa87b90f1201b41db830b02b22efc09991fb0d1a1de4122824303f2084c5d391970f960dac038405b809e272c0eb81050fea01b407e805a820b0ee44b48395188a3f3453140fd809e272c056c4c90ec246da02dc78900b6013c4e581d7061605645df8133047a0edc039868d009e18ac3bc87cb00e32f441be8d98803f013c1db86171faa42641ed801f1396075c036805f186e18ac3bc8c43236e1cfc8cd83c1177e1fd434681470f72090c10983f70f963faa02fc1d70272056c26987850f1220843fa92b90965007e84c83db03c6185c7ea84050e82017c02a84a5003e3fac2e680ad03ae221c3fa8789104a03f43a68071020a47ac8148422820b056c53040fd809e1de426584e101e63d2c2ec896c80e3075c0f1874d0ec21534264850913a601b40ad8159174a04cc20c8070815b0f6c0f189c7015a25241ca902f0fea1fe4412886b0fde122c4e6874d0ec21534264850920ae265c341919f07aa1af441789c8815b16b47e689cf072e1764791405fa132185c7ea80d1009e0edc31583e50ef202b40eb81d312923f342ca89cf1006134402f87f50f7203f2056c04f0c561de484c83e50e82185c7ea80d1076e0f043fa87b9015a03f402f92830b2a408207ec9cd048a130c0fb81f90426262407e83f6815b1d0402783c10fea1ee4315877921320f6c30b8fd5076e02b403682f5048a084c0fb81f907ee1ddc07ec4a51fd631b41ae823101d6053a056c4dd0e820f043fa880100da100a01ec04f006e2bdc5a68a8112e61d04032834703ae1fd43c4880108d601b42d6815b16822d2c315909923c20f6c2014037806e04145b3804f16ee18cc5488341007a16b457b888f03f2003c746403d81fa04145488037015a3bcc01e88a8815b02b401b810516ce2bdc0fc804f16ee049c7e68b7a824f0e742ec86791d3503f601b810516ce18cc50a8113025603f457b4105852202b601b8b6d015a2cb408281db17e20a14068804f17de2e347e6866717e60e7432585d9024e12942fc80b5065a255a093c35f1e2904160828b8c815b2e3459680ad020b28f4095913101fb0e6c0c440ad809e2fbc3a691eb0209014603683410dbd00de05686d501fa2db4596804f17de049c5f985d9006e2f84027846b17dd00de0278bef0c6618ac84c869300aa129455d85ad00da36f401b805108f20652093c04f17de4184082c47117b103f61aa8276815b18cc08284dd05222bdc0278b77015a17642ed8b7b1c462dba056c75504e642d47e1829115220d340278b770b561cf41a78aaf001e2dac33b80ad0bce1f7c15282130bfe18045b892831faa03f42218303024e39b2082c691009e2db45f785a9069200de3198abb00da013c5f7846b08e22f845ec90990e1641845968bf30bb211140758073006e053c6f884af0209111676184451b791b565f8829116f112062fd848089cf2884133826d1c39120671188a2847305841b24187830e21da119cdbb082a139c69b422b80c2074c0e888f0832b065411582391dad065675c82331ce5003e7f8807300ee003c006848122e102ce0ca80b28d4b06548f34149832a052222fc19508bd0dbe0ca836e8117065404541e9832a07a2347c19524d10a660ca82988573065415c4287832a0a1a344c195112103060ca80c08cf7065463a4659832a3bda2d1c1950b4518fe0ca8c508b2b06542ca463d832a1a3a2e2c1950b8918860ca87308c0b065438245f5832a312a2f1c1950d4917260ca8c288adf06547a94559832a2e0a1bac19506e915060ca88b08a7706549694523832a4b3a28fc195255913a60ca8efe898f065431e4173832a05ca25fc1951ef112b60ca8f6a8957065439a41cd832a0732083c195020d12360ca818d024a064c1ba4489987a31145f781af14c5120e179812e8213042480240bf946e)))) (q (q (ReplayFast.packedGroup 6 0x4004043818d032607d40118bfd050212b2025c1c90ccd00360258077001a00e41eb855d25462d9455780eb093603bc03a8d6722ce12fc12c825706d20a44181807307c20842025c00d16ca2abc025807700720f4c00680eb1159012e15f86a1001e0c12006ca5d00720f4c00680b50311003601c83d3001a01d400c804d0096196403b819f02da053c5e587251fb50b0e15f8e4305b20b0c73f40a38fca09ec0518eb884f709ac4bd423184621f4c13d427d8dea09f20c0c1a1030201920ffccab03fe3b821f6c09b013a01821f2c12b22620b721eac2b504fe1da21dec6a102560b721bcc667238e1052169c2d31b0a3c441f9800d1e150cd619a8d4484f3137c4ee422584f208944ac4377944604ac15f43658e7e1cec62a431389ce2884716825f1c6d0bb696a92d6830f04041769096820f3fc4005812907a601c41e8904b0b2600542ae855f192e123c24884b9020e43f420985d1030e0c4c324836508e611c449b4365923a11dc60a431386260ade23b84731815061e0c3891d08ee305a0c3c47308e224e2083c015091e12e424880130842104c2e88107030e249c3248469127211c448f423b8b5e2282083c01509224a343e892270476150c083423b8a0a41ba117c4ff0a0108661598641056d082e10c8f4509423982014cf311e860fe46d8400ba0c6082c014800b1fe218bc86b8f4307fe36c2052c2df05c21052005d04b21aa082c0148129045e18bc7a38f4300163fc46d8400b9ffe3ab411d8fff1d5a15f4706802f1cc612840be82e50efa3dec3d7800b0ee2038c21a80a4845f082c014862f1e81082e25a820a845b00c413582df21dd0806130859880530f4c00883d10ab60fb425a8fff21aa3fc483180290c5e04a41b28201045a08ec30f822f1a3634d427b8d6104da10dc02285991add08b61f58e0b1cc236bc7a280e305ca08b43b58ed100fa011477642019ffe18bc7f883d300220f442ad83ed096a0d942b890d520c604a410083eb1c1639846d7826d01c60f54054420187fe187c68d8db31a6a13dc136843704021b8c6c943659a9a0ffc755401d8d2a007428d85bc811300fc0444345a31e11b45a24097812e01c41e983d109de13cc00a855f239d0bd61de90f485bb392417a8d2d001a0b7217ac3ff1c910b761f98e4484fb1bec2554249857a199c295812b082906560ca8daa848b133c43d42438486224c1bb42439a8a0b746924239936621ec4d8415d827246e2098c2a50471019603282450492013c46a894503aa090c52684d513d6019c82487890fea442451c878510423ebc23d878d10de04e433a829314260eb40618a4b04fa47b423e815d14aa04c4527424984862934032824900ca27ac5288243149a0bd446a880b12890bd6528824500ca090c52686750d2227ac2fb8c5910e21fec17a8a3910de209c4a28faf00ca27ac1228243149a19d4525829108fa284c52786030a6a220c1a28a5485eb0914443894484931334525424587ca0192121c065048a28e439f824914561a340a38691128a13740eb834b07821fd43f887890f721f9c17a804f0ea22354034902b08da06b4524860b09561af44f585af0486084c2f287cb054a28c438e836485eb019452885a9048a28e44a2834b049228ac34681470d2227ac03682f50426465c3e580730e3a3662122c249145601941bc88d5009e29441f289450b520fdc43887bd13d601b412282430426140c03081f914390de603283e501c225140348065128a092451589eb00ee16bc5258d89069e04ac4988d3884932514032867709ba0ce41248a510b52223462c88d510e21fec4438a390806019419c824914a2137433b85a918b2219c3ee8fbb0d9227aa124c065026e0eac02788d5137e07544ef8785054a3eec22187110e7e1cdc51c8a550526284c03080c304f60654123824902ba0de4518444380ca013c46a87630b5e27aa201c2911425036e08685a480cb294c032804f11aa1d342368a492096266a032ca5314a2036c4f582a301b628e43a0894500ca1fd43c4834703ae056c3158a4c81b727ac20180db1499100e4a281e502ca28741a08a4b1262133c03081f90b5a01b412287bb02ad0d662ec896a83631ce40d8886b06b21a6443f871b248d06c639c885510fa06c21fbc4dd0b521cf42ce89771456292c32685a714390f964a2834d13d5053672e814c87ab3c6c0bd8e0a85e73d7c021863909060bcc29b856c80070b842be862d0aea139442e886310261ec4001848482370bf449d811b12b90dce6908d0d04d634520c4cf8503122c9402580b886d717b44e1433b8af61df437086f8840b00c41024219892a125c20a42058efa1ebc10487a710260b9410c82050a2a3e02196c08720690a0e3668373050612aa185c30b08e6238218ec4c9215d0c2e027847115410ab600b8fdc84cb005c308400980120992143c00917350a1600487d484fb00243ce427380121e7a118c0090f4106de00481b6832b00243b34189809a2c920a7cc6321aa0f5c953844e824f0a1c1ae4123809a012c2e34035806a3fea083c4f3020d041626f874d0d6903f63a691ea815b362c21b8d12812f01c465b83d280e318bc6cf405b84da0eca01ec37507d100de13a801e804b00dc1928025003e23fc236847708e62dc45bb8b6f0e9a3f6c50a85fb16f63f4c5b68399007900de01b801f08da) (q (ReplayFast.packedGroup 6 0x1a045af8339026e01840e78e23167a2d345438651022a136c175857f0f0e1e2c10a87930bfa2be414888f900ce0264827818284770d04543400f857a0ddc15e800f16320cac1de812b00c2044c1818b331c46018407a88f9017a01dc03480991a15003e15e812b00c2044c1c3830316663f4c1a98a8716be003c11d4387857a0dda0e9c06116c2146c599873b070a074c59186c310ca0e1c85c86ed021e0f64585434986960cc45af841916310bf62d382a285e3252c543409987da026459e402185fa0082107c06114ea25445408a8b150a2a0c1789053041d054e04c806902a505be1c78fcd02de0e3c1a4850915460a8a1a4c509216a0d241d383af0a2e00da1d7c04f0f850d26284838f03b60d244a68174874f0e3c0ed850912990d2628490b5009e1a441d38517003e2b744ae8abb0692180c2eb9284874f013c2388aee872f043c0d5438f884e0e3c3da89ef0a3a2b821c7c5090e8e40741c7851908e623921c7c9ef0a1627c429a847311990dce823918920790dae07a926e86cb1c2c53f40c7818e1c540ae435b859a35da1accfd31305065e027824d157a27cc90b8aee815f02bc383412589d20492057c19715460d6c1ac8017032e06340c980af01d642d41af8125091a0d742b7922c86b71abc0cb81930a990d660cb9292865b1ffc194c42f08210a7e137829e86070e441c7806084f709ec929404d812a0132178c39f1349081624a820485071d24141415d899e0572158c57b056109a6134835a81670704059408d8b8602320f4c72903d1023e2e2808e85331d041b241b9838606e208bc03b022d072602781c883d707ac1944285807224aa096c33d025907a639181e884db133c1784261864a0f82120c2670db906e60dc8298834f297c0d3423991d611b456c41b181ea3f4a0bac175159a08e40d88aec847305d42388acc82eb08e43aa81751fb627d20bac179048205d457642418472388c5788739151217641d090b515be14242928ae902c6404c440879913ae258a11cc24115da11dc238846b11d22b3456b9061047247ac392856a848309044fa8fcd15e242245668abf009e23a40ec8a890bba0e5c850913f15d109060bc8175159a06c6027847311d105d64fa8adf02ea146c2878af104822ba20bacadf13ea258c08a8751036205840b18ab715d214942a390b509922afc1208af10492480c3bb832510e646f40ba41b195be27d44b181b115d2149485a8abf02622bc4120c5f1134d06c60d8848115e106c656f89f512c6045402788e903622afc7e184c9151202641d08c5f02a508e65788abf13ea2bb44b1846b15ae11c45668bb115d206c60b1813115bd06964b0806911cd061633380e100d201dc6df4131a08e0e6484189d680df26bc03789b904da26d44b789590b5a04c44db8649034a061442a886b256e27120d2c9b700de26e413689b50bb2268455c8397036104c613689b512b216b403789b912de17644d7813100ca0e8428d81a513420f2c91e871706b1069603789b9135e04c4032851b12de0e8413689b50bb20614429885f0de2193c4088986830b09b44da89590b5a01bc4dc85d90e720692098c26d136a25642d6806f137225bc2ec89af0e7204c44d092c3130e193c0c28853034b188c23b8603117a0a444bf418580de26e41ce826d136a17643e2885f25661bc437980950a121b0c83c899c8263077c03789b912de0e5c13689b50bb226bc39c874d0a9a153c814850909be26cc4d8847d0d7606945e1406f80de142440c826080df09b44da83731f9a019403781630a6a26ca037c96f0482268413689b51f9a01948a487f90f320e541e58747135e15140c28987021e0c74086896f0482268413689b51f9a01948a487f10fce1fd443583950e8e01bc11c862b136e27544ca868d09561af436683030262267211cc10d136225bc12089a104da26d47e6806522921fe43f787f5104a1d1c4d790af0a6a13844d98239018e265435e919e84c3090413689b518f622f2037cfcd00ca09044d0826d136a0f2c196865d136e19141b5806e84bb0974032424192b209b44da85ad1fa60f0c12089b702ca0cb2120c32d04da26d439e8fd3064a1d241a789950cee0e9c148896f12fe180c33682150f6e214443382410c461a6413085cf0c8a0a1435e8702874f09b44da837388ee22f2037c06f12b10cb64c3832d12dd0976095825c865b3f34095806507360972136c04f117a11b44d6904b21f90626324818884374624823420ba09618ea014c32d0252002c26f8ff117ee025c19684df07a600541e8855f091e04a43a686b30d062fdc52f862f1fe2418c7ff90d50016412c3808373005209b4207821b060a261c5cb8b9d09e208cc28d820b00da01a431b421b857a20d410d43739d3e3aac1fc8d4c84db09b46ff8e0b07f2346a196c1290d6d06a6043922882470dcc330826d04d2366a019c5850351008e019832d0246008a1bfc3bf205a0d921b7c8fd12fa2d842588b6286d319fc393428181ea01ca131c085001909761d382be806f00dc0bb42578d060dfa0f7c3af180611b448d41c98c1a182c8df419f81ea09da0cec73f0e7a2cca0c4c73b08b621020bec1df0a66067207ac67d001e03d20a7d27f04c609741348de8811707bc13f81771b4a13e418b831906220f141e1808b06de1b3a026c10f0a1205f41f14023802e) (ReplayFast.packedGroup 6 0x1fcc42f816115ba193c85d89ff06e103ee3aa811313e603ec092815312c22b745508119025a193c36d8667082a166c0b081a51b3905860968153154205761ce8a8682a7054c09282fc82a7054c0ba812510220a8a0aac0af2001054e556812d0db6258456e87370c92136c9078677067227cc34d815302aa21a4573875510be14343608fdb041a1ba2082c12d12c22b7409288e703aa21b43f9885f0fea2094781852915ce21043228105048a2b920aacaad025a2af439d812511ce25840ea8add0c92136c0d2816682a704b409288e712c2075456e839708a904b60968aef1f9a044c4f941398d7e101a096c1250545044e09c817500be04944738add02260e241cd83a11fa62ad45508aef064a169c7118aad12c22b2c09b811505d605bc3c287870fba1e4c18691b50305044e56e812d12c22bbc09c81750226483c2d38aac825b2b7402f8e23159605bc092812d11cd04e609288e700be079409c81651c462a845658add073605bc096413995ba2bbc02f83a1024a239c28d812d92c2045426c815282272a840898179049104960928abd1fa6049407a8abc824b2b741db812d02ea05547e68aef024a2a841af866722ad04960ae8aad025a05547e68aef076e115c12681d7024a2ad48fb87210dae47ac5738139159504960ae8aad025a05d40aa8fcd15de192412684db076e115c0f181d7002e1b0c1c0911b071a19d40b7850d15ca2b2c5738147033605b40b9812482bb04b40ba81551f9a2bbc324824d09b60edc22b81d710090556126812d02ea136c39f83b708ae27cc0cb9061159648445434151870242da096cadd03c61d34126854d025a2b2c7ed908d0a4a27cc5778ae70263058c098412d884e3fc409641398a222a1a096c1e3076e17544c141018566072434440db8eda14e2063d283158502de1f383e90aca270204cc101212d017e00780990545003e0078b5512f202dc0bc8b4d01322ccc0638b0b099e2a1c1a3805f24060f6c1ee8b6101b62d12063c30318490266063881101322cf4096847311f104b658580b702f225e454380f506820ef2063cb5f12f22d340078b55083e2ccc33a80b7022a133c0e78139018e105c0aa847d0f1a2d6443786ab0c85031e0a88978816f018405b8fcd16c102de03080b716be031c59992c3161625e411d897900c202dc5af80c716664b0c5858b4d01322cf40078b550272129c0ea819f11f1031e22c897903ae018404c8b3d001e2d5409c812d16c21cec06383c10fea207c5a686850a2e0c3c08781ab16b211f4251412d9f9a0182063c64512f2075c05b8b5f00c2003c5aa81390e760f043fa87f9104a1fbc0638b4d0d0a1424294864f061e2d64585810f09321b1443d8b2316320d4417f40c7816e2d7c03081df129902de0078b5512f202dc03080c70eaa0c9489140c780c2088c0308fcd16c22d6406386491699031e03080c70eaa24cc58c8fcd16c21cdc0078b5512f2135458b886f104e21ec5a640c79f9a2d8439b800f16aa25e426a867516160c54437882702ba2d3205bcb33083e2d3204cc00f16aa25e409c84d3018e018404c90610e8e14c471188f9166611b40348b45025a2ec4585854d16b22d340dd8163022a143c05b830f09820d243a240c792f2003c5aa8aa716be1dbc5228b3281332d844bc800f16aa01840b08b33070a1dbc5af80c716b22ec437e8098818f1cec4bc81cf077e1fe43f787f5104a003c5aa80c7169905860b88b5902c22d320b8ca3f176202620b0c979001e2d5436082d504d9003e007897882a30d34543400f801e05443aa8fcd02c2137c0b888f901ea448a0b8cb4d16c22d7c324873709b207540348167163224cc2a4818482cf0ce441b41619f86054659981d7001e3f345b08b4d02a20e4c1c08b0b164605845af834b09b61924886867716320abc63688d906f5058600781df02c105460078fcd16c21cec0eb83bf0fea1fcc3c4886b10be059c0b8819116be1d344ff8b5910821914327810516160c941a88b19150e04dc036905f093e05420c8c34b1742136c4cf417182ce003c7e68b610e76075c1df87f310be1fd443584c909be2d7c1a589a282cf003c7e68b610e76075c1df87f11f761fd443581df1136143428b8b59167a05b45d88279168a2d7c1a584db0c9247b434e83330e2a19c43398b1902ce051c2b981cd03d61e0457c80d101330d1447c400f80c2003c5b08099166605c458c8331169a1364901417182e22d7c0078b6100c2026459990470fe6217c3f887e70ff21e641c28b4d03a61fa41bb4171801e2d8403080991666485c5a6409980c2003c5b0809916160e7c1bb409981323f4a0b0c4df251502660078b6100c20d3c1aa8b1916be483c5a6400f801e2c2c04c816110222cca0b0c3b70c560a8a04ccb4d16be0e1c03081cf022a136c0b08b19067215fc1c787850f0e1e243ee87930fea0c340c882a51666388c59e8a870ca2085457c8291050623e404c8b2282c31d1c5af8387001e2c2c03081cf02e2169c599819d0e8a0a2c1df850f0fea2d643c48160851748ec20641718d9a46bc8d69155095605c4145416196be136c03081150e8e0e1c0078b0b0d9612ac08682f0813301840b081152116402c04c8e2316650bc617888f8871f0ce4220438780c21a343408b1916be04dc19c8387166606443fa878905d62d321c3c68d1632))) (q (q (ReplayFast.packedGroup 6 0x24ba01ac0350e9e3f6c15b803511ee4b0c4838025003e29142fc839d0bb201a403b8d9a806b204400f808d025600941db8633057e00d45328925175500d615f88d702320e740304025803e388c012808f08ea23da012cfd3003a388c0478fcd03ca0594095801f0642176c05e8dcf08ea2df200fc03514c6007c5d389cb06ee0e6c02f401f9396007c4198bef1f8603ec00f892d00ce00dc6218063066e00946228737006a298c0e884c90ef2466a031c01f177e20cc09c4025806e310c07d89cb069a05145df81370756007c07d883317de24b4033803514c6074471192db1f86023c61e84c90cd2058c1ea819501860092028c3a100bd00de00f883310222fba01ac01f006a20cc5f7403580be29147e680fb006a2e9c0fc801f053a24b4047809d188a11441ce92b30f8e1ee4047801f125a272c3458067047e084c3348223056900d67e685f901f6007c496808f013a311422880371bf60e2c5e88ba320f200d44e580671a4100de557801f0176114407d892d006e355403389ca806f03ec0fd801f21ee114415e829d011e05e449688a5114e3f4c2d389cb015e2efc03381ab1a76035c61e809300c609fc6d88da91aca03e420482170241007e0288c45013e2fbc39d89cb03ae00dc00f80fb078201b43fa87f10f1221ac3f3815b186e032462191b70ef213140ac8bdd0d3e2efc09981ad042619bc3e585e517a20a940a840c980a2311401b809f17de03ec4e581d70e760f043fa878902b618ac61b409f806e014404f89cb01ea03ec036805f0bf211447f88d8a806f0c944e5803717de03ec1a68277188501464e5836b17de049c028810d013e023c23280f3183a002c2d2405186d62fbc7e68a63174e01443a3831c80a30e444e581d707721fd43c4805101f5027e0d880c903b602d44c7809e8193027c02f89cb17de075c00f827514c6418462289690fe21f9c8388bd10192168429290328193027c00f805f14c641846228bef1396075c4b487f10fce41c43968bd0813f03f48308c3d14c6058c5f7805f072a007c4e581d7075a2294622848912d20dcc28a809f0ff21fc435d87991f76099c803878102220b4409a80c9036d03f661e805f17de076c05a853301fa3fb45e840fd9396075c00f837d20a21f9c3f8906101fa0dfa0a2c14504ea007c17e4145943e04e62d38bee806f0edc01b4127868e03ea05bc4b5016d015e2fc8d510271007602b801d015719e4151408d88ee2df2039c75121ae151a00ed04b088e41bc0de8057216a007414784630c4a06ec3a892e10bde17ac2f88017087a0f5c5db9033002201cc1ae87c906d20ec2039c6870572317200ec62525c217bc2f88751003a1ab4302401da5c21d443128127011a42d40bb906f037601cc55790890bde17c402b8d23087a10a41eb8a6b100e00540a3835d082618fc117814500d20a1400e86d31b3e11b40558a57184206bc60d4145846613c42f980e3003a05120a3c5f1043e1b4405f8c12824f12ac2e4811d0526049a0a2c4bb046613c412f8eef07f23b9a096c0af0255015e86b804f094a03d409684fb09520d7418b817701a201cc557805703c6073418c814517ea121c2c54145809e09f4881405781ea05dc06880730a5a076c07a817701a2013c252812d09f641b402b81cd02d205b425b85f902f23f540a2413988960412096c72b0e4a1cbc07a817701a201cc252804f025a17e431081bf021a1ac43f08055012d04b60f192452039049636d837882330e7c219410b82562df416e408f82160c940478fd317b1042e037808f17b2042c0838fc282172b140478bd91fe201b402780f5181616b46c4408f958a023c1a3806e811f0edc0bb8275003e24642368c010e16426406e82a30ea218340ec8ac500d604941098f5b0d26051c346841b011e04640e683c117ba077c3fc83fb00de042c0724125876e05dc13a801f123211b460082a303b22b140358b3b056a44fc05e810b03e20ee43fa87f900de01dc3dc80e51a1e3ea208cc73f0e763034607811909be1b1a034c06900da01ac460406991ca01a44ae411989be0fc2089c70b02ed041640683ff029d0406197862880430404089804f1f86137c08280950a7a04ac0108e23216a14947ef90d70626083a082c021025604647118104823304ac010804f033201dc68583ff1b99044e0f2829306a61d2c7e184df0d4e19ec0a48c26820b0afc20086a90365040607d8fd306a6422414981dd020a044c3a581dd1fa60d4c080908902320492080c1010a75049609486528233422486a411386162a62082c74b020a13b419f92230816094a082c74b009e05ac80a8d2321ee248c31491f3043103ee096815315420574096896115ba03ec556813702a62a84195812511ce07540828abd022627cc08c8533094e2b2a08cc105216a2af2082c12d12c22b7407d8aad026e054c550832b024a239c0ea811908aa05d41db873b027210941ab89f3099242ec284810481f704b456e81531542193c4b08119024a239c0ea816101f62af439d90a3067a1fd43ed82e7054a055c0ba835f23be3e245724157824a239c56e8961025a054c550816101f62af409c89f321461fd43c4833d0232059c26481a502ad04e619e864f0232428c3fa87db05d21fcc42f87f90f321cec28d8a412382160c0c5813882cf1d344b0812d02a62a8407d8abd2146) (ReplayFast.packedGroup 6 0xea415190fb148a06a201dcd99155e009c932802b001e0224557802724ca00f407d800f007611bc1b2829c8077003c46f402b955e3a642bd85cf005637e413d83eb01c600ec7e383df1e31009e2e7803d155e003c1dd81071826109c023802714d603ec6fc827b08ee00ea023c03d155e366400784f90242011c15f80491bf2038c0268f2100a63b8410e829c80a7003c13f82a1013a170406585b28093011c5578e99024213e42bd803d1b3200ac0078f611dc2014c10387a7102e1ffc0248c93001e31a40448f1880a70afc5578e99057a1704172831101a63c9430c8782808f173c023404999ce3c6441d845304ea089c78b4047955e044c74c403d802a3c8c6cc8aaf001e00f402980470b6e3c640448bc11bf209ec93280e30075011e00780151e4600f40298aaf1b32011c30d807b02421f44024407b9d323664015831b0766499404585c080a7011c00a8f230c362abc74c8d9900563b841d485b904020c6c08985c080930054791861b1d32003c2d08f190b6e0c6c05189ab0351011e55780151e46011c1d480a3076a3232023c00f002a3c8c01e861b1b322abc74c80471e3202246fc80e3007649945e08ee110721dcc1584047955e3a6400a8f230c3636642db831b09f249947df8c22807b0fac04486128077025474c8f230af6003c01e88e3015210ec8544023802a02aa007c00f1926003c6fc83eb086a3c8c86b8f20801f008c2c4800f1f6637e2011c00f1bf2348c791800d1b323a6401580230242499402482bf007610fc22489a91e323c8403086a1057a095405d8f6d1dc21e9c28a8083065900ee00790631bf1009e0068c1320c610fc53540239d32003c6fc800d1b323c8c07680e7008e0afc01383a90076008c0f980db0acd009e2bd800d1b3200ac00780271bf1011e74c800d007e039c02383a9010e0eec60990630a7e41ac21f8f211e4a2e7c10280b71e35011e2bd800d1b3200ac013c2030f56212401f90630a7e41ac21f8f211e4a3c643708234801f00340708095155e3a6402380a31e4615ec013803d0cd602a415f8f1902fe10ec0074027804e3b84557800d24ca011460940499d3200340894027955e3a640238f230af60254051800d1b32009c070807d230e16e41208fe50ed613e4932836104ea0af411382291e2e3bec1e480490519011e00e800d09f23a646cc8027012a3c1400a904b087a3c6403f80ab01c61294770814f03fe16ec12782d905b603541b082bf1a523c9201ece991e4615ec6fc8437007a3b84125800d1b3100f67918df91d32028c0298ec7007a0c9421b8fc70f5e1dc42bd802f021e335c0068d9901c614e47cf8047014e057c03d83fd0776073c1e68187050e3c9477d8137222d014e13f800d03f900f66fc8e991e463f1c3d78771014600340218d990a7205e435c80c88047008c6cc814b090e00f4611403b84f6021c74c82bd024e00ec0968f0505820b6c77d8f2503ea06e47aa81430ab2400405c8fcd201e014c12b86e4824f0af413d8e99057e170416c82e503723c147928639024e454c2ac412785ca3c9415e8087245216147e68782824313e4932801d1e46028c1d4811784fe047404f41138086044c8358f2482273664015926509f23c8c0898227008a3efc13a8ee107523bec7f282cf1bf2036c05d90210f4e458478c4113801a304a06dc02b003a3c8c0bc80af014637e406d80ba8223138c194410d868608dc7f1919e820b005443c4101802a167a07ec75101f300544cd40df809e00543d940dd802a071a06bc0150fa102ce00a85f880e702cc12d81cc80b30eb4118405789da037a00ac01d1fa6412c31386250bde10a455780d7098e148400a85f12482348c0bb821f00ae41ac331801306d2155400a801d07ea041402c4057955e17c400e830501b9005600e80f90b0210a400a8073155e0c1402586d91321005682180f900e6007411e92a318c6004400a8c4100ad03e6313801d209610f407c407380e617c400540f98ba606f41e3811281e70ffc71540d780ae1204825405780ae007406b830101bb412c00e8fd30ea23f6c0d3808504c60d0c60840578396007406b830101aa16042b085f90ad2111c22580dd064642d40d0826300ae26f206ec01d01ae0c0406a89050bf2111c0e5870b152d035e06b801d05f618943138523222a17c482540d7803a0bec82584810839035600e80dd01ae0af406a841d01d73f3409540dd858604ec16e82df059239f206bc017057a0074312862701aa148c06b85e92229035e3138625057a168a06ac01d05ad003e941804f2362003a068c2370e5e47f42cb826080ab16a42d68174807b00f4522800a807b077c06a837501a20fbc0bb8b0d007a07a402a85f501ba07cc2ad92830546422422f40d582d205ac06b80d189be035406840d782ee01547f5832f04b2158c94840d183be2c3425e80d101ae0732068c17701a2037415190891601035e0ef818f022e035a06ac177002e077c58680d509c212f40e68659031a035e2c5906f054503266ad812a804703ac011409f810e027a05dc57b040d027e1da817713b20f14255409d86220f0c1e282ba81271d4c080408d8b96441431e85410295019e0338a1b127e0cc450b406780ce250c193894080cf0cf41958a2880c734946858d33034634ea01bc031040100d627e8d74804b007c012803508ee)) (q (ReplayFast.packedGroup 6 0xb746c680670046362c6a282430346360421d82951b06126404740678046362c21580ad19ce360202cc0b5013e11b407e8b8a8027022c009808709b604540bc809900b20d3c063808500fe017c2d580ec80b302640458013010e04540bc812b011a049404a807f00be02f44e84013811605e41aa812b011a046404a805900462fe432f805900e212042c083d300162fe438491f10026177c06e845d0191016603380590a960204033407189020f42033c1130169016632a865b00f60164038865d1f9a04ac15f871902560afc05f84750a62097202cc0590caa196c13282ad0161016637b85e31fa61bdc3a184ab0d02026c32d80bb0cba467c32a81090b9a040c94d808900b215042f186ff00e23f3429880c300ce262c066839515fe259a066c985172244c42678e5e818702dc1de8fff0421026e32e86f70e8612ac34080591f9a0a24044865b0a82178c03885310a4e1c7494d810d05a60b7406d84cf1eee124c49f809b1bdd022632e80ea80b33f34181865b0dee1d0c25580bb0d02178c8cf80710caa19747e683830212091c2e68251020601641cd806707c901660308af3063e02240668b11165e2cc4061813d02c609cc02c882b028101c6085874300e1044e32a865b00f70ab403d410b80fe0092083c015193903fe00a862881eb0e6408f40ef84ce0bd2076c339089903960ea80e481d30b1419a4003892a000a035c07500d62592070c71908ee02fa064c0e1019101c606f80b4806711cc2388070801f003c0194023801e008a073c00f1209015e007805681c7003c1764025801e0092070c00f1085036e007810a81ab003c11c40d3801e0dba067c00f020d0336007822a80d3003c03440cb801e0aa2064c00f03dd031e00786a2818b003c11240bf801e2df200bc0170cad02f600785f28177005c96340b9801e245205bc00f017902d600782a28163003c14e40af801e2302055c00f118d02a60078906814f003c487409f801e240204ec00f1171026600788de812f003c47b4095801e23f2046c00f11d9022e00788b68113003c4784087801e23ea042c00f11dd01f600788f480ef003c45f4075801e232a039c00f122101c6007890a80b7003c45a4053801e240a028c00f11a1013e00788c2808f003c4644045801e22ca01fc00f112900ee00788ba8073003c4794037801e2422015c8c5001f003c01c802b001e00e486a8046804f025c1b38070801f003c01c802703c60dac4c14027a4c6003e00780f50076011400b8037203a1c8c0f1894d004e003c831803f01620d7405f8c850f9501160f1800f006e25341ae811706221e6c05f8026806f00dc224803a806f00dc0138045007617540078325009e222c0eb829907821fd43c480c50e2603ec1ae806d02b60abc44285e504262f7431885af1029011601b804f004e2ffc0288a42806f00dc2388bdf00ca009c1d08b28806f11c40328027072a0e6459f40278072009c002402b8a66144a007caaf03c600e41ac82a720c6039c0f180b5001e1a3c182400f816a41840078fd300720d0c0428c10801f078c01c85d506b1003621b805a800f00e403b4005800a2abc6a34005800a07dc007800d000a001c0fb8123006e00aa007c00f24ca01141f98d8e801b0014003802b10f2014c006800f1b36187c2bb81f7007e43ec1da81a900ea02240aa8427089232cc0bc8d91057e365c2db807324ca09fc04f4073867636742c290f91b26071415e82cd0cca35da015c053001a003c00280071b36187c0fb805f024600fc87d83b5035202240aa8073084e11246c882bf24ca365c2db833b1b3a00ac89484810119014e0078005000e366c30f81f709f203ec0028007001a07dc03e8053024501f6002800703ee13e401bc00d006d014e0d480498a7e2a8a01bc8df08da10c2006c04f001e00140038d9b0c3e017c027800f000e366c30f81f7001a01cc029400d809e07dc27c80fa800f129401140059ad6003c0fb80051b36007401184f901c2348c68a924f084e0122002cd6b001e07dc30f8c910b720264002800709f201f41e6800d006e0afa03ec00f07f63652003c00f0aee187c2f0884d0f620a9c0434005801e35ac2dc861f03ee324404c8d9d000a022c8654005801e15dc6b581f71922187c04c80070b7217844228d9d013a16346c787d709f201f47ad8fbf1a2a0c1c6bb8095000a080204ec00f019e0eec60989291b25001e00785770b721784423875d109a1ec40fb92651aba432c88e8db90b1e0afc00381eb0b62191c35c8d9c8133109c21b90631a29025601f8d9d057a0b3c1728d77057e02bc0974073803a048c08b8c90806709fc08e82a1069e0f0c1e28221250201ca006c00d011636741e6803306b60afa045c2bd001a0b9416782bf013235da03ec227008a09d46b5807d0b7203342c340878aee37044f48d148043186c0104083802a4a3203fc0dd090204a203acfcd00ea013c29880bc80f700549584075802a2022029d26501f501366c5803d8c3e362201dc03d01ea00ea024c039009e031a023d063115100f67e9803b827e00e6140861524f603bc0748309052200ec131803916ca1a94182403b81de00e403a84bf20ce00ec3928fdb07a500ee8e980fe804f0ffc007c027001e01da015c16b02f9009e007803d004e02ac7914027955e009c932803d1b32003c015803f0076) (ReplayFast.packedGroup 6 0x110016009c00c8001005e11dc04340018022006c003800d000200746de80091b7e000c0098019069e0014371802c801b006c00380091b7e004c00c800d0c922a2c1a6897c801b00644a7801912e5002601286450036000c15e80070032000400e8aaf05ee0bbc6de8d531a7235e42bd803101ee081c3d78209001a00246db400d89ae13748204009800e000c00c80050992002400a8477005d002600d869d10de001c69c8019003e00440008aaf1aa634e401882bd003a36f42bd82070f5a1fb43d387d703ce0edc1a783a3074a1b0c1b187371ae2003c6b180090ec6039423b81ed0aae0032004c08500120aac2da861d0b22005c3d2401f8f1a001c000801f022a05ec0ac80e5002204dc1a780728007001c0098003004e008400d8029000a0b8417182cb1aa634e40208d788043009c009801916c6001c00280190042004c01180071b7a1b8c014c6671b7d009e00c80bc804b0c94019401f83a2073c00a401b8d2200d200ccaaf0046010c051800707fe048a00ac01b002601d400f803b002a009c00c802b008a058c10d8f8e803702bc00d8019005611ec23e8553009d006e00f8025008e006c01d8015003200ac022802901ea411a014c015008a00ec1cc80190056011c06580270311007e00f808a804f00640158015008a1454012c01300e9007e00a8045003200ac00d8013001601d401f80470e720e8428a901310fa21ac7e184c9015e19242d486970c1d006600c801f002601d400a804500de1474045803f0142006c01d8177019625a423387f900ee203c38584050871007e0098015008a01bc05b808b007e02cc050801b0016011c02d85ab1c31006600d8bb108d601da00ac011003642d4299847100dd000e0138059216a002c0098025003e000c00a85330031009e1db8010803304ac00c402588ee00943bb803900060274009874d0016014c0538fdb00b22ec402880a9026200da012c477004a000c029402588ee004c05386910152009c04e85a90052291402c80b903ae0092014c03d02560492013c4770026029c054929f1f86014402c9217013900963bb8013014e132491a91c70151006601481250031002e7e990b5004a0d5400e8013001614cc09580071f86444401e82bf082a009c0528aaf01e63492013c00701c634ec69c86e30c3e0062005c0071f8642d426f800b004d00d62d78034802712040678012808719f4008403f80ea176400d403580aa00d2019cfd30021000e0018032807b000c070400f8006003a01cc00301cd00960018024803f000c00f4035800603ea017c00300bd00b600180d28053000c62640218006152200dc003015500660018bb2802f000c01f401580062e62009cfc3002302d4001c75101f204040018011006a42242408fd3064a005403080bd002e004c23680188027004c04b401992e22d1c5a48b410b5e1cdc8e1401794fe11b404c4015800e00a400a8aaf02460ffc051401180520054003801700220414557906b052e04041aa8353004206d400180d7005e00a400a801700321d4407f801b09be00441eb855f091e00e422785430c1200b4060906b155e020c28f90890ace001c2408043082a00f402480690c9e01ac03680d4809300a400a89211a7634c4685814d1a6500f60038029002a00f2021c0070006422401480150236325c2c98c9b1b3e276c4af402d805e005c3a880ff09be0044082906b052e020c28f80070382070c02e802d01b100f607180628073000c04187510876041c8dd906e802f1d4401787c9002e037c001800720d6164c0828297155e326c06b9089005200541e1835506a642d401081b51826015c01c40178006001c5578c9b002a1d4407f8105005e42240148043079e0ab400b82970b2604041aa8353216a00840da8c1300731a8421d80bd05c2018a00bc75101fe181c30480d70d5a005c31c8fd301a20fd2001c003006b1324017c0150b7d000e001802f00520054067842c800703f4062810100062abc01480150246126c8b38092805f03f40018aaf002a00a407e8f69093500b61a980de8053012405b8449216a0402001cb390072119403e4001955e00bc6c680231b1600b46c085b70052361c00286e700ce3514116826b05c2318416e80031eda21146c180010ffe2964088847e805f008c6c5802d1b0200a46c3800500ce1614017803505ba08b47d98d44806b008c0338029005a00bc6c58d890c3e15cc6c08d87000a1b9c5578d4504d600f46b480f1006a141a01ec07900be064c837402f889e3d7c0c0402d800a00a46c380670046362c01682dd008600bc21f8d1304de36242b9861f17c621343d8803d1b1a2b4c6ba826905f2351201ec0231b1609bc0148d8700ce187c5f1884d0f6209c414d402f8052361c0118d8b04163d7c6c68709007a0782016c0050052043c0118d8b00ce00b421f8d1303420a7a016cce7030100a603380231b1600bc87f85851a2636242b9861f009a0b740168005155e09bc0bd80ef06da35a46c080910b9a10ec211802900ca14bc025404d800a00bc2c28043177636041798d7521fe344c0118d8b155e351416381a2805f14fc0388043155e00bc15e885901d100be5578d451a2600bc0118c811b1636342bc80670346081c0268d810f5610ec424820b0052023c2a88649182901c629f8d13155e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25361 : (runProg 6 (evenMask 217) (s25361,get4 s25361 0) p25361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25361 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z886,(R Z5077 u86 86),Z886,Z886⟩,⟨(R u36 Z1838 36),(R Z5789 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2814 63),(R Z7006 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3878,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2105,Z6067,Z2105,Z2105⟩,⟨(R u127 Z3050 127),Z7218,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4815,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1338,(R Z5328 u86 86),Z1338,Z1338⟩,⟨(R Z2343 u111 111),(R Z6691 u116 116),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3224,(R Z7631 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z691,(R (R Z4959 u76 76) u106 106),Z691,Z691⟩,⟨Z1504,Z5510,Z1504,Z1504⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6821,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z5109,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u97 97),(R Z5822 u106 106),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u40 Z2873 40),(R Z7042 u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z267,Z4610,Z267,Z267⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5232 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2155,Z6170,Z2155,Z2155⟩,⟨Z3097,Z7260,Z3097,Z3097⟩⟩,⟨⟨Z484,(R Z4876 u106 106),Z484,Z484⟩,⟨Z1392,(R (R Z5356 u86 86) u106 106),Z1392,Z1392⟩,⟨(R Z2370 u48 48),Z6729,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3248 127),(R (R Z7727 u94 94) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z5003 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1520,Z5563,Z1520,Z1520⟩,⟨(R u36 Z2655 36),(R Z6853 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z992 u24 24),Z5143,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1958,(R Z5846 u106 106),Z1958,Z1958⟩,⟨(R u113 Z2956 113),Z7106,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4744 u76 76) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1290,(R Z5267 u84 84),Z1290,Z1290⟩,⟨(R Z2237 u111 111),Z6274,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3127 63),(R Z7332 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4908 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1408,(R (R Z5390 u86 86) u106 106),Z1408,Z1408⟩,⟨(R u112 Z2492 112),Z6749,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u63 Z3273 63),Z7838,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5033 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1631 u24 24),Z5638,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),Z6883,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3524⟩⟩,⟨⟨⟨Z146,Z3848,Z146,Z146⟩,⟨Z1083,(R Z5172 u106 106),Z1083,Z1083⟩,⟨(R (R Z2027 u104 104) u111 111),Z5951,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3009,(R Z7160 u116 116),Z3009,Z3009⟩⟩,⟨⟨Z353,(R Z4770 u84 84),Z353,Z353⟩,⟨Z1306,(R (R Z5297 u84 84) u106 106),Z1306,Z1306⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6587,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3194,(R (R Z7441 u94 94) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4934 u76 76) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,(R Z5416 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z6773,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3323⟩,⟨⟨(R u79 Z792 79),(R (R Z5057 u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1791,(R Z5725 u106 106),Z1791,Z1791⟩,⟨Z2776,Z6927,Z2776,Z2776⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3666,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5082 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1880,(R Z5797 u106 106),Z1880,Z1880⟩,⟨(R u127 Z2837 127),Z7023,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5206 u84 84) u86 86),Z1167,Z1167⟩,⟨Z2121,Z6087,Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z7227 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4821,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R Z5334 u86 86),Z1343,Z1343⟩,⟨Z2348,Z6711,Z2348,Z2348⟩,⟨(R Z3228 u94 94),(R Z7642 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z696,(R (R Z4972 u76 76) u106 106),Z696,Z696⟩,⟨Z1508,Z5531,Z1508,Z1508⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z6826 u116 116),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,Z5116,Z969,Z969⟩,⟨(R u40 Z1926 40),Z5829,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7049,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z271,Z4674,Z271,Z271⟩,⟨Z1241,(R Z5238 u84 84),Z1241,Z1241⟩,⟨Z2189,Z6203,Z2189,Z2189⟩,⟨Z3109,Z7279,Z3109,Z3109⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4883 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1396,(R Z5364 u86 86),Z1396,Z1396⟩,⟨(R u112 Z2378 112),Z6733,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3253 127),Z7770,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5009 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5570 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2664 36),Z6861,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,Z5157,Z1025,Z1025⟩,⟨(R u98 Z1968 98),Z5854,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2977,(R Z7115 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z317 15),(R Z4749 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1294,(R Z5280 u84 84),Z1294,Z1294⟩,⟨Z2242,Z6290,Z2242,Z2242⟩,⟨(R u127 Z3152 127),(R Z7351 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4914 u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1412,(R Z5396 u86 86),Z1412,Z1412⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6755,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u127 Z3294 127),(R Z7843 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5037 u76 76) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5660,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6895,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3859,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1093,Z5180,Z1093,Z1093⟩,⟨(R u40 Z2034 40),Z5966,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z3015 u106 106),(R Z7171 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4782 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1314,(R Z5305 u84 84),Z1314,Z1314⟩,⟨Z2318,Z6607,Z2318,Z2318⟩,⟨Z3198,(R Z7458 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4939 u76 76) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,Z5429,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6781,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5062 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5730,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2781,(R Z6943 u116 116),Z2781,Z2781⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3692,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z915 u86 86),(R Z5087 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1896,Z5802,Z1896,Z1896⟩,⟨(R u127 Z2847 127),(R Z7028 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1216 88),(R (R Z5215 u84 84) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6127 u94 94),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3071,Z7237,Z3071,Z3071⟩⟩,⟨⟨Z460,(R Z4831 u106 106),Z460,Z460⟩,⟨Z1369,(R Z5341 u86 86),Z1369,Z1369⟩,⟨Z2356,Z6716,Z2356,Z2356⟩,⟨(R u63 Z3234 63),(R Z7679 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z706,(R Z4977 u76 76),Z706,Z706⟩,⟨Z1512,Z5537,Z1512,Z1512⟩,⟨(R u49 Z2607 49),(R Z6831 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z978,Z5129,Z978,Z978⟩,⟨Z1934,Z5836,Z1934,Z1934⟩,⟨(R u49 Z2932 49),(R Z7057 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z277,Z4703,Z277,Z277⟩,⟨Z1265,(R Z5246 u84 84),Z1265,Z1265⟩,⟨Z2212,(R Z6223 u116 116),Z2212,Z2212⟩,⟨(R Z3118 u116 116),(R Z7284 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4889,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1400,(R Z5368 u86 86),Z1400,Z1400⟩,⟨(R u112 Z2388 112),Z6739,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u127 Z3259 127),Z7785,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5023 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5584,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,Z6872,Z2669,Z2669⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,Z5162,Z1064,Z1064⟩,⟨Z1977,Z5866,Z1977,Z1977⟩,⟨Z2989,(R (R Z7125 u94 94) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z334 79),Z4754,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1298,(R (R Z5285 u84 84) u106 106),Z1298,Z1298⟩,⟨(R u36 Z2250 36),(R Z6439 u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3163 127),(R Z7385 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z586,(R (R (R Z4921 u76 76) u84 84) u86 86),Z586,Z586⟩,⟨Z1424,(R (R Z5402 u86 86) u106 106),Z1424,Z1424⟩,⟨(R u49 Z2510 49),Z6760,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u15 Z760 15),(R Z5042 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106),(R Z5690 u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106)⟩,⟨Z2755,Z6901,Z2755,Z2755⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3864,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1098 u24 24),Z5191,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6007,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u63 Z3019 63),(R Z7185 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4788 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1322,(R Z5312 u84 84),Z1322,Z1322⟩,⟨Z2327,Z6627,Z2327,Z2327⟩,⟨Z3202,(R Z7486 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4944 u76 76) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),(R Z5481 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2541,(R Z6790 u116 116),Z2541,Z2541⟩,Z3378⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5068 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5736 u106 106),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2793,(R Z6979 u116 116),Z2793,Z2793⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,Z5103,Z934,Z934⟩,⟨Z1901,(R Z5817 u106 106),Z1901,Z1901⟩,⟨Z2855,(R Z7034 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z261,(R Z4127 u86 86),Z261,Z261⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5226 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2146,Z6151,Z2146,Z2146⟩,⟨Z3093,(R (R Z7245 u94 94) u116 116),Z3093,Z3093⟩⟩,⟨⟨Z475,(R Z4869 u106 106),Z475,Z475⟩,⟨Z1376,(R Z5349 u86 86),Z1376,Z1376⟩,⟨Z2366,Z6723,Z2366,Z2366⟩,⟨(R u63 Z3239 63),(R (R Z7709 u94 94) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4986 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1516,Z5556,Z1516,Z1516⟩,⟨(R u113 Z2634 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3756,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z985,Z5139,Z985,Z985⟩,⟨(R Z1949 u34 34),(R Z5841 u106 106),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 Z2947 113),(R Z7096 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4737 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1286,(R Z5259 u84 84),Z1286,Z1286⟩,⟨Z2219,Z6246,Z2219,Z2219⟩,⟨(R Z3122 u116 116),(R Z7290 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4902,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,(R Z5382 u86 86),Z1404,Z1404⟩,⟨(R Z2399 u106 106),(R Z6745 u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3266 63),(R Z7815 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5028 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1627 u24 24),Z5603,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),Z6876,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),Z5166,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2016,Z5895,Z2016,Z2016⟩,⟨Z2998,Z7143,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z343 79),Z4762,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1302,(R Z5291 u84 84),Z1302,Z1302⟩,⟨(R u36 Z2257 36),(R (R Z6523 u94 94) u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3175,(R Z7396 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z590,(R (R Z4928 u76 76) u84 84),Z590,Z590⟩,⟨(R Z1443 u76 76),(R Z5409 u86 86),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2524 49),Z6764,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3318⟩,⟨⟨(R u15 Z766 15),(R Z5049 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z5718 u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2768,Z6908,Z2768,Z2768⟩,Z3561⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3874,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1151 u24 24),(R (R Z5196 u84 84) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u40 Z2054 40) u48 48),Z6023,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u63 Z3035 63),(R Z7199 u116 116),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4796 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1334,(R Z5324 u86 86),Z1334,Z1334⟩,⟨Z2331,Z6671,Z2331,Z2331⟩,⟨Z3211,(R Z7583 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z671,(R (R Z4949 u76 76) u86 86),Z671,Z671⟩,⟨Z1499,(R Z5492 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R Z6815 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3395⟩,⟨⟨Z875,(R Z5073 u86 86),Z875,Z875⟩,⟨(R u36 Z1828 36),Z5744,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2803 u86 86),(R (R Z6989 u94 94) u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R Z5079 u86 86),Z887,Z887⟩,⟨(R u36 (R Z1842 u34 34) 36),Z5793,(R u36 (R Z1842 u34 34) 36),(R u36 (R Z1842 u34 34) 36)⟩,⟨(R u63 Z2815 63),Z7007,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1159 88),(R (R Z5202 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2107,Z6071,Z2107,Z2107⟩,⟨(R u127 Z3051 127),Z7222,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4817,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1339 u94 94),(R Z5329 u86 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2344 u111 111),Z6699,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3225 u94 94),(R Z7639 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z693,(R Z4966 u76 76),Z693,Z693⟩,⟨Z1505,Z5515,Z1505,Z1505⟩,⟨(R u113 Z2574 113),Z6823,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3420⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3718,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z965 u84 84),Z5112,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1922 u97 97),Z5823,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2881 u24 24),Z7044,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z268,Z4626,Z268,Z268⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5233 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2157 u34 34),Z6186,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3100,(R Z7262 u116 116),Z3100,Z3100⟩⟩,⟨⟨Z491,Z4877,Z491,Z491⟩,⟨Z1393,(R Z5360 u86 86),Z1393,Z1393⟩,⟨(R Z2372 u48 48),Z6730,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3249 127),(R (R Z7730 u94 94) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z5004 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1521,Z5564,Z1521,Z1521⟩,⟨Z2656,Z6854,Z2656,Z2656⟩,Z3464⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3794,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z995 u24 24),Z5145,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1959,(R Z5850 u106 106),Z1959,Z1959⟩,⟨(R u113 Z2958 113),(R Z7107 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4745 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R Z5277 u84 84),Z1291,Z1291⟩,⟨(R Z2238 u111 111),Z6278,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3128 63),(R Z7340 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4910 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1409,(R Z5392 u86 86),Z1409,Z1409⟩,⟨(R u112 Z2493 112),Z6751,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u127 Z3291 127),(R Z7840 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5034 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1649 88),Z5645,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2733 113),Z6884,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3849,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1084,(R Z5175 u106 106),Z1084,Z1084⟩,⟨(R (R Z2028 u104 104) u111 111),Z5955,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3012 u106 106),Z7161,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4775 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1307,(R Z5298 u84 84),Z1307,Z1307⟩,⟨Z2295,(R Z6591 u116 116),Z2295,Z2295⟩,⟨Z3195,(R Z7442 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4935 u76 76) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,(R Z5417 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R Z6776 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3324⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5058 u84 84),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1808,Z5726,Z1808,Z1808⟩,⟨Z2777,(R Z6929 u116 116),Z2777,Z2777⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z5083 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1892,(R Z5799 u106 106),Z1892,Z1892⟩,⟨(R u127 Z2840 127),(R Z7024 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R (R Z5207 u84 84) u86 86),Z1168,Z1168⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6091 u116 116),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3062 127),Z7233,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4823,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1363,(R Z5337 u86 86),Z1363,Z1363⟩,⟨Z2353,Z6713,Z2353,Z2353⟩,⟨(R Z3229 u94 94),Z7655,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z697,(R Z4973 u76 76),Z697,Z697⟩,⟨Z1509,Z5534,Z1509,Z1509⟩,⟨Z2594,Z6827,Z2594,Z2594⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,Z5118,Z972,Z972⟩,⟨(R u40 Z1927 40),Z5830,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2912,(R Z7050 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z272,Z4697,Z272,Z272⟩,⟨Z1248,(R Z5242 u84 84),Z1248,Z1248⟩,⟨Z2191,Z6211,Z2191,Z2191⟩,⟨Z3110,(R Z7280 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4884 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1397,(R Z5365 u86 86),Z1397,Z1397⟩,⟨Z2382,Z6735,Z2382,Z2382⟩,⟨(R u127 Z3254 127),Z7774,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5010 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5571 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,Z6862,Z2665,Z2665⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,(R Z5158 u106 106),Z1037,Z1037⟩,⟨(R u98 Z1969 98),Z5855,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2978,(R Z7119 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),(R Z4750 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,(R Z5282 u84 84),Z1295,Z1295⟩,⟨(R u36 Z2244 36),Z6335,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3153 127),(R Z7352 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,(R Z4915 u76 76),Z579,Z579⟩,⟨Z1413,(R (R Z5397 u86 86) u106 106),Z1413,Z1413⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6756,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u127 Z3295 127),(R Z7846 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5039 u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6897,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3534⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3860,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1094,Z5182,Z1094,Z1094⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5979,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R Z3016 u106 106),Z7173,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4783 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1316,(R Z5306 u84 84),Z1316,Z1316⟩,⟨Z2319,Z6611,Z2319,Z2319⟩,⟨Z3199,Z7459,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4940 u76 76) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,(R Z5436 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R Z6782 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5064 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5731,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2782,Z6944,Z2782,Z2782⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5093,Z917,Z917⟩,⟨Z1897,Z5809,Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z7029,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,(R Z4022 u106 106),Z244,Z244⟩,⟨(R u88 Z1217 88),(R Z5221 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2140,Z6135,Z2140,Z2140⟩,⟨Z3085,(R Z7239 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z471,Z4854,Z471,Z471⟩,⟨Z1370,(R Z5344 u86 86),Z1370,Z1370⟩,⟨Z2357,Z6719,Z2357,Z2357⟩,⟨(R u63 Z3235 63),(R Z7685 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z708,(R Z4980 u76 76),Z708,Z708⟩,⟨Z1513,Z5540,Z1513,Z1513⟩,⟨(R u49 Z2610 49),(R Z6833 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3745,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,Z5135,Z979,Z979⟩,⟨(R u40 Z1938 40),Z5837,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2940 113),Z7063,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,(R Z4733 u76 76),Z284,Z284⟩,⟨Z1282,(R Z5249 u84 84),Z1282,Z1282⟩,⟨Z2214,Z6231,Z2214,Z2214⟩,⟨(R Z3119 u116 116),Z7285,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z512,Z4896,Z512,Z512⟩,⟨Z1401,(R Z5370 u86 86),Z1401,Z1401⟩,⟨(R u112 Z2389 112),Z6740,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u127 Z3261 127),(R Z7794 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5024 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5585,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6873,Z2700,Z2700⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),Z5163,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1978 40),Z5868,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2990,(R Z7126 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z335 79),Z4757,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1299,(R Z5287 u84 84),Z1299,Z1299⟩,⟨(R u36 Z2251 36),(R Z6482 u116 116),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3164 127),Z7390,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z587,(R (R Z4923 u76 76) u84 84),Z587,Z587⟩,⟨Z1427,(R Z5403 u86 86),Z1427,Z1427⟩,⟨(R u49 Z2514 49),(R Z6761 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z761 15),(R Z5045 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106),Z5693,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106)⟩,⟨Z2762,Z6902,Z2762,Z2762⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3866,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1102 u24 24),(R (R Z5193 u84 84) u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 (R u36 Z2043 36) 40),Z6011,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u63 Z3023 63),Z7186,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,(R Z4790 u86 86),Z406,Z406⟩,⟨Z1324,(R Z5316 u86 86),Z1324,Z1324⟩,⟨Z2328,Z6655,Z2328,Z2328⟩,⟨Z3203,(R Z7487 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),(R Z5488 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2542 49),Z6791,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5070 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5737 u106 106),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2800,Z6980,Z2800,Z2800⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,Z5104,Z940,Z940⟩,⟨Z1905,(R Z5818 u106 106),Z1905,Z1905⟩,⟨Z2859,(R Z7035 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z262,(R Z4303 u86 86),Z262,Z262⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5227 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2148,(R Z6159 u116 116),Z2148,Z2148⟩,⟨Z3094,(R Z7246 u94 94),Z3094,Z3094⟩⟩,⟨⟨Z478,Z4873,Z478,Z478⟩,⟨Z1388,(R Z5351 u86 86),Z1388,Z1388⟩,⟨Z2367,Z6725,Z2367,Z2367⟩,⟨(R u63 Z3241 63),(R (R Z7720 u94 94) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,(R Z4989 u76 76),Z719,Z719⟩,⟨Z1517,Z5557,Z1517,Z1517⟩,⟨(R u113 Z2635 113),(R Z6837 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,Z5140,Z986,Z986⟩,⟨(R u98 Z1955 98),(R Z5842 u106 106),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2952 113),Z7098,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4740 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1287,(R (R Z5261 u84 84) u106 106),Z1287,Z1287⟩,⟨Z2223,(R Z6250 u94 94),Z2223,Z2223⟩,⟨(R Z3123 u116 116),(R Z7291 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4904 u76 76) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1405,(R (R Z5383 u86 86) u106 106),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6746,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7816 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5029 u76 76) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1628 u24 24),Z5606,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),Z6880,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,Z5167,Z1075,Z1075⟩,⟨Z2022,Z5903,Z2022,Z2022⟩,⟨Z3002,Z7144,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),Z4763,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1303,(R (R Z5293 u84 84) u106 106),Z1303,Z1303⟩,⟨Z2258,(R Z6531 u94 94),Z2258,Z2258⟩,⟨Z3177,(R Z7423 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z591,(R (R Z4929 u76 76) u84 84),Z591,Z591⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5410 u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2525 113),Z6767,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3319⟩,⟨⟨(R u79 Z786 79),(R Z5050 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,Z5720,Z1765,Z1765⟩,⟨Z2769,Z6912,Z2769,Z2769⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1153 u24 24),(R (R Z5197 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z6027,Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z7200,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4797 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1335 u94 94),(R Z5325 u86 86),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2339,Z6675,Z2339,Z2339⟩,⟨Z3214,(R (R Z7585 u94 94) u116 116),Z3214,Z3214⟩⟩,⟨⟨Z688,(R (R Z4950 u76 76) u86 86),Z688,Z688⟩,⟨Z1501,(R Z5493 u106 106),Z1501,Z1501⟩,⟨(R u49 Z2548 49),Z6817,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3397⟩,⟨⟨Z876,(R Z5074 u86 86),Z876,Z876⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5745,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R Z2804 u86 86),(R Z6990 u94 94),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z888,(R Z5080 u86 86),Z888,Z888⟩,⟨Z1871,Z5795,Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z7011,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1161 88),(R (R Z5203 u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2108,Z6079,Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z7224 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4818,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1340 u94 94),(R Z5332 u86 86),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2345 u111 111),(R Z6703 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3226 u94 94),(R (R Z7640 u94 94) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z694,(R Z4968 u76 76),Z694,Z694⟩,⟨Z1506,Z5521,Z1506,Z1506⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6824,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3432⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R Z966 u84 84),Z5113,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u97 97),Z5825,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u88 Z2889 88),Z7047,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z269,(R Z4661 u106 106),Z269,Z269⟩,⟨Z1235,(R Z5234 u84 84),Z1235,Z1235⟩,⟨Z2159,(R Z6191 u94 94),Z2159,Z2159⟩,⟨Z3101,Z7263,Z3101,Z3101⟩⟩,⟨⟨Z502,Z4880,Z502,Z502⟩,⟨Z1394,(R Z5361 u86 86),Z1394,Z1394⟩,⟨(R u112 Z2376 112),Z6731,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u127 Z3250 127),(R (R Z7731 u94 94) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5005 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1526,(R Z5566 u106 106),Z1526,Z1526⟩,⟨(R u36 Z2657 36),Z6855,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3465⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3810,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z996 u24 24),Z5146,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1960,(R Z5851 u106 106),Z1960,Z1960⟩,⟨Z2965,Z7109,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),(R Z4746 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,(R (R Z5278 u84 84) u106 106),Z1292,Z1292⟩,⟨(R Z2240 u111 111),(R Z6282 u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3140 63),(R Z7348 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4912 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1410,(R Z5394 u86 86),Z1410,Z1410⟩,⟨(R u112 Z2499 112),Z6752,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 Z3292 127),(R Z7841 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5035 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1650 88),Z5654,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2738 113),Z6886,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3528⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,⟨Z1085,(R Z5177 u106 106),Z1085,Z1085⟩,⟨(R u40 (R u36 Z2031 36) 40),Z5959,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z3013,(R Z7164 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4777 u84 84) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1308,(R Z5300 u84 84),Z1308,Z1308⟩,⟨Z2300,Z6595,Z2300,Z2300⟩,⟨Z3196,(R Z7443 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4936 u76 76) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,Z5418,Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6777,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3326⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5059 u84 84),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1809,Z5727,Z1809,Z1809⟩,⟨Z2778,(R Z6935 u94 94),Z2778,Z2778⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5085 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1893,(R Z5800 u106 106),Z1893,Z1893⟩,⟨(R u127 Z2841 127),Z7025,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R Z5208 u84 84),Z1171,Z1171⟩,⟨(R (R Z2131 u97 97) u106 106),Z6099,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3063 127),(R Z7235 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4824,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R Z5338 u86 86),Z1364,Z1364⟩,⟨Z2354,Z6714,Z2354,Z2354⟩,⟨(R u63 Z3232 63),(R Z7657 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,(R Z4974 u76 76),Z702,Z702⟩,⟨Z1510,(R Z5535 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6828,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,Z5122,Z973,Z973⟩,⟨(R u40 Z1928 40),Z5831,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2920 49),Z7051,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z273,Z4699,Z273,Z273⟩,⟨Z1259,(R Z5244 u84 84),Z1259,Z1259⟩,⟨Z2205,Z6215,Z2205,Z2205⟩,⟨Z3113,Z7281,Z3113,Z3113⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4886 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1398,(R (R Z5366 u86 86) u106 106),Z1398,Z1398⟩,⟨Z2383,Z6736,Z2383,Z2383⟩,⟨(R u127 Z3256 127),Z7783,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5021 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5572,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2666 36),Z6870,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,Z5159,Z1046,Z1046⟩,⟨Z1970,Z5856,Z1970,Z1970⟩,⟨Z2981,(R Z7120 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z328 79),(R Z4751 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1296,(R Z5283 u84 84),Z1296,Z1296⟩,⟨Z2245,(R Z6339 u116 116),Z2245,Z2245⟩,⟨(R u127 Z3154 127),Z7369,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z580,(R Z4916 u76 76),Z580,Z580⟩,⟨Z1414,(R (R Z5400 u86 86) u106 106),Z1414,Z1414⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6758,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7847 u116 116),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5040 u76 76) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6898 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3861,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1095,Z5185,Z1095,Z1095⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5995,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R Z3017 u106 106),Z7176,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4785 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1317,(R Z5310 u84 84),Z1317,Z1317⟩,⟨Z2321,Z6615,Z2321,Z2321⟩,⟨Z3200,(R Z7476 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4941 u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,(R Z5457 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6784,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5065 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5733 u106 106),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2790,(R Z6971 u94 94),Z2790,Z2790⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z5095 u106 106),Z922,Z922⟩,⟨Z1899,Z5814,Z1899,Z1899⟩,⟨(R u127 Z2850 127),(R Z7031 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z4039,Z247,Z247⟩,⟨(R u88 Z1218 88),(R Z5222 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2142,Z6139,Z2142,Z2142⟩,⟨Z3091,(R Z7240 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z472,Z4857,Z472,Z472⟩,⟨Z1371,(R (R Z5345 u86 86) u106 106),Z1371,Z1371⟩,⟨Z2358,(R Z6720 u94 94),Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z7687,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,(R Z4982 u76 76),Z710,Z710⟩,⟨Z1514,Z5541,Z1514,Z1514⟩,⟨(R u113 Z2632 113),(R Z6834 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,Z5136,Z980,Z980⟩,⟨(R u40 Z1939 40),(R Z5838 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2943 113),(R Z7071 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z288,(R (R Z4734 u76 76) u84 84),Z288,Z288⟩,⟨Z1283,(R Z5255 u84 84),Z1283,Z1283⟩,⟨Z2217,Z6234,Z2217,Z2217⟩,⟨Z3120,(R Z7287 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z517 15),Z4897,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1402,(R Z5371 u86 86),Z1402,Z1402⟩,⟨(R u112 Z2390 112),Z6742,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7795 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5026 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5586,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),Z6874,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),Z5164,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1990,Z5872,Z1990,Z1990⟩,⟨Z2992,(R Z7127 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z340 79),Z4759,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1300,(R Z5289 u84 84),Z1300,Z1300⟩,⟨Z2252,(R Z6519 u94 94),Z2252,Z2252⟩,⟨(R u127 Z3165 127),Z7391,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z588,(R (R Z4924 u76 76) u84 84),Z588,Z588⟩,⟨Z1433,(R Z5405 u86 86),Z1433,Z1433⟩,⟨(R u49 Z2515 49),Z6762,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u15 Z763 15),(R Z5046 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),Z5700,(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨Z2764,Z6905,Z2764,Z2764⟩,Z3543⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3868,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1129,(R (R Z5194 u84 84) u86 86),Z1129,Z1129⟩,⟨(R u40 Z2046 40),Z6015,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3024 63),(R Z7191 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4791 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1328,(R Z5319 u86 86),Z1328,Z1328⟩,⟨Z2329,Z6659,Z2329,Z2329⟩,⟨Z3208,(R Z7567 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4946 u76 76) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),(R Z5489 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),Z6806,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5071 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5738,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R Z2801 u86 86),(R Z6987 u94 94),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,Z5106,Z941,Z941⟩,⟨Z1911,(R Z5820 u106 106),Z1911,Z1911⟩,⟨(R u40 Z2862 40),Z7038,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z263,(R Z4341 u106 106),Z263,Z263⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5228 u84 84) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2149,Z6163,Z2149,Z2149⟩,⟨Z3095,(R Z7247 u94 94),Z3095,Z3095⟩⟩,⟨⟨Z480,Z4874,Z480,Z480⟩,⟨Z1389,(R Z5352 u86 86),Z1389,Z1389⟩,⟨Z2368,Z6727,Z2368,Z2368⟩,⟨(R u63 Z3242 63),(R (R Z7724 u94 94) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4993 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1518,Z5558,Z1518,Z1518⟩,⟨(R u113 Z2636 113),(R Z6838 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,(R Z5141 u106 106),Z990,Z990⟩,⟨(R u98 Z1956 98),(R Z5844 u106 106),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2953 113),Z7102,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4742 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1288,(R Z5265 u84 84),Z1288,Z1288⟩,⟨Z2224,Z6262,Z2224,Z2224⟩,⟨Z3124,Z7292,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4905 u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1406,(R Z5387 u86 86),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6747,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7834 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5030 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1629,(R Z5632 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2727 113),(R Z6881 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3515⟩⟩,⟨⟨⟨Z139,Z3842,Z139,Z139⟩,⟨Z1081,Z5169,Z1081,Z1081⟩,⟨(R (R Z2024 u104 104) u111 111),Z5907,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3004,(R Z7149 u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z346 79),Z4767,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1304,(R (R Z5295 u84 84) u106 106),Z1304,Z1304⟩,⟨(R u36 Z2262 36),Z6571,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3184,(R Z7431 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z618,(R (R (R Z4930 u76 76) u84 84) u106 106),Z618,Z618⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5411 u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),(R Z6768 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3320⟩,⟨⟨(R u79 Z787 79),(R Z5054 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1770 36),Z5723,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2773,(R Z6914 u116 116),Z2773,Z2773⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3876,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R (R Z5199 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,Z6031,Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z7215,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4798 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1336 u94 94),(R Z5326 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2341,(R Z6679 u116 116),Z2341,Z2341⟩,⟨Z3217,(R Z7587 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z689,(R (R Z4951 u76 76) u86 86),Z689,Z689⟩,⟨Z1502,Z5501,Z1502,Z1502⟩,⟨(R u49 Z2550 49),(R Z6818 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3412⟩,⟨⟨Z878,(R Z5075 u86 86),Z878,Z878⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5750,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R Z2805 u86 86),(R Z6991 u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z889,(R (R Z5081 u86 86) u106 106),Z889,Z889⟩,⟨Z1873,(R Z5796 u106 106),Z1873,Z1873⟩,⟨(R u127 Z2834 127),(R Z7013 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R (R Z5205 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2109,Z6083,Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z7226,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4819 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5333 u86 86) u106 106),Z1341,Z1341⟩,⟨(R Z2347 u111 111),(R Z6707 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3227 u94 94),(R Z7641 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z695,(R Z4970 u76 76),Z695,Z695⟩,⟨Z1507,Z5526,Z1507,Z1507⟩,⟨(R u113 Z2576 113),Z6825,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z5114,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z5827,Z1924,Z1924⟩,⟨(R u88 Z2900 88),Z7048,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z270,(R Z4663 u106 106),Z270,Z270⟩,⟨Z1236,(R Z5236 u84 84),Z1236,Z1236⟩,⟨(R Z2162 u34 34),Z6199,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3107,Z7264,Z3107,Z3107⟩⟩,⟨⟨(R Z506 u76 76),Z4881,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1395,(R Z5362 u86 86),Z1395,Z1395⟩,⟨(R u112 Z2377 112),Z6732,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3252 127),(R Z7732 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5007 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5569 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2661 36),Z6858,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z5147,Z1023,Z1023⟩,⟨(R u98 Z1967 98),(R Z5852 u106 106),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2969,Z7114,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z314 15),(R Z4748 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1293,(R Z5279 u84 84),Z1293,Z1293⟩,⟨(R Z2241 u111 111),Z6286,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3151 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4913 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,(R Z5395 u86 86),Z1411,Z1411⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6753 u94 94),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7842,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5036 u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1655 u94 94),Z5655,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2739 113),(R Z6890 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3530⟩⟩,⟨⟨⟨Z158,Z3858,Z158,Z158⟩,⟨Z1086,Z5178,Z1086,Z1086⟩,⟨(R u40 Z2033 40),Z5963,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z3014 u106 106),(R Z7170 u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4781 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1311,(R Z5304 u84 84),Z1311,Z1311⟩,⟨Z2316,Z6599,Z2316,Z2316⟩,⟨Z3197,Z7457,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4938 u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,(R Z5424 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6778,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5060 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5729,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2779,Z6937,Z2779,Z2779⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),(R Z5086 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1894,(R Z5801 u106 106),Z1894,Z1894⟩,⟨(R u127 Z2846 127),Z7026,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,(R Z5214 u84 84),Z1181,Z1181⟩,⟨(R (R Z2133 u97 97) u106 106),Z6106,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3068,Z7236,Z3068,Z3068⟩⟩,⟨⟨Z459,Z4825,Z459,Z459⟩,⟨Z1366,(R Z5339 u86 86),Z1366,Z1366⟩,⟨Z2355,Z6715,Z2355,Z2355⟩,⟨(R u63 Z3233 63),(R Z7675 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z704,(R Z4976 u76 76),Z704,Z704⟩,⟨Z1511,Z5536,Z1511,Z1511⟩,⟨(R u49 Z2598 49),(R Z6830 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,Z5127,Z974,Z974⟩,⟨Z1932,Z5835,Z1932,Z1932⟩,⟨(R u49 Z2921 49),Z7052,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z275,Z4701,Z275,Z275⟩,⟨Z1262,(R Z5245 u84 84),Z1262,Z1262⟩,⟨Z2211,(R Z6222 u116 116),Z2211,Z2211⟩,⟨Z3116,Z7282,Z3116,Z3116⟩⟩,⟨⟨(R Z510 u106 106),(R Z4888 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1399,(R Z5367 u86 86),Z1399,Z1399⟩,⟨Z2384,(R Z6737 u94 94),Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z7784 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5022 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5579,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2667 36),(R Z6871 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,Z5160,Z1048,Z1048⟩,⟨(R Z1974 u104 104),Z5861,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2984,(R Z7123 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z331 79),(R Z4752 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1297,(R Z5284 u84 84),Z1297,Z1297⟩,⟨Z2246,Z6431,Z2246,Z2246⟩,⟨(R u127 Z3162 127),Z7383,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z585,(R Z4918 u76 76),Z585,Z585⟩,⟨Z1421,(R (R Z5401 u86 86) u106 106),Z1421,Z1421⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6759,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3297 127),(R Z7852 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5041 u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u98 Z1757 98),(R Z5680 u106 106),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2753,Z6899,Z2753,Z2753⟩,Z3538⟩⟩,⟨⟨⟨Z162,Z3863,Z162,Z162⟩,⟨Z1096,Z5190,Z1096,Z1096⟩,⟨(R u40 Z2040 40),Z5999,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3018,(R Z7177 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z396 88),(R Z4786 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1318,(R Z5311 u84 84),Z1318,Z1318⟩,⟨Z2326,(R Z6619 u116 116),Z2326,Z2326⟩,⟨Z3201,(R Z7483 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4943 u76 76) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,(R Z5474 u106 106),Z1493,Z1493⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6787,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3376⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5066 u84 84) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1817 u97 97),(R Z5735 u106 106),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2791,Z6976,Z2791,Z2791⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z5102,Z925,Z925⟩,⟨Z1900,Z5815,Z1900,Z1900⟩,⟨(R u127 Z2852 127),Z7033,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z256,(R Z4125 u86 86),Z256,Z256⟩,⟨(R u88 Z1228 88),(R Z5224 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2143,Z6147,Z2143,Z2143⟩,⟨Z3092,(R Z7243 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z474,Z4868,Z474,Z474⟩,⟨Z1375,(R Z5346 u86 86),Z1375,Z1375⟩,⟨Z2365,Z6722,Z2365,Z2365⟩,⟨(R u63 Z3238 63),(R (R Z7702 u94 94) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z715,(R (R Z4984 u76 76) u106 106),Z715,Z715⟩,⟨Z1515,(R Z5552 u106 106),Z1515,Z1515⟩,⟨(R u113 Z2633 113),(R Z6835 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3747,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z984,Z5137,Z984,Z984⟩,⟨(R u40 Z1940 40),(R Z5840 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2946 113),Z7080,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z291,(R (R Z4735 u76 76) u86 86),Z291,Z291⟩,⟨Z1285,(R Z5256 u84 84),Z1285,Z1285⟩,⟨Z2218,Z6242,Z2218,Z2218⟩,⟨(R Z3121 u116 116),Z7289,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4901,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,(R Z5372 u86 86),Z1403,Z1403⟩,⟨Z2394,Z6744,Z2394,Z2394⟩,⟨(R u63 Z3265 63),Z7810,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5027 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,Z5600,Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R Z6875 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),(R Z5165 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,Z5883,Z2015,Z2015⟩,⟨Z2995,(R Z7142 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z341 79),(R Z4761 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1301,(R Z5290 u84 84),Z1301,Z1301⟩,⟨(R u36 Z2256 36),(R (R Z6521 u94 94) u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3166 127),(R Z7395 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z589,(R (R Z4926 u76 76) u84 84),Z589,Z589⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5407 u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2518 49),Z6763,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3317⟩,⟨⟨(R u15 Z764 15),(R Z5048 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),Z5706,(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106)⟩,⟨Z2767,(R Z6906 u94 94),Z2767,Z2767⟩,Z3553⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3873,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1150 u24 24),(R (R Z5195 u84 84) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z6019 u116 116),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u63 Z3025 63),Z7193,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4792 u86 86) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1330,(R (R Z5320 u86 86) u106 106),Z1330,Z1330⟩,⟨Z2330,(R Z6663 u116 116),Z2330,Z2330⟩,⟨Z3209,Z7577,Z3209,Z3209⟩⟩,⟨⟨Z669,(R (R Z4947 u76 76) u86 86),Z669,Z669⟩,⟨(R Z1497 u94 94),(R Z5491 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2545 49),(R Z6807 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3394⟩,⟨⟨Z864,(R Z5072 u84 84),Z864,Z864⟩,⟨(R u36 Z1827 36),Z5742,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2802 u86 86),(R Z6988 u94 94),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R Z5108 u106 106),Z961,Z961⟩,⟨(R Z1919 u97 97),(R Z5821 u106 106),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u40 Z2871 40),Z7040,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z264,Z4530,Z264,Z264⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5230 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2152,Z6167,Z2152,Z2152⟩,⟨Z3096,Z7259,Z3096,Z3096⟩⟩,⟨⟨Z483,Z4875,Z483,Z483⟩,⟨Z1390,(R Z5354 u86 86),Z1390,Z1390⟩,⟨(R Z2369 u48 48),(R Z6728 u116 116),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3247 63),(R Z7725 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4995 u76 76) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1519,Z5560,Z1519,Z1519⟩,⟨(R Z2645 u116 116),Z6850,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3462⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3771,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z991 u24 24),Z5142,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u98 Z1957 98),(R Z5845 u106 106),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2955 113),(R Z7104 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4743 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1289,(R Z5266 u84 84),Z1289,Z1289⟩,⟨(R Z2236 u111 111),Z6270,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3126 63),(R Z7304 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4907 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,(R Z5389 u86 86),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6748,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7837 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5031 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1630 u24 24),(R Z5635 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6882 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨Z1082,Z5170,Z1082,Z1082⟩,⟨(R (R Z2025 u104 104) u111 111),Z5931,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3006,Z7158,Z3006,Z3006⟩⟩,⟨⟨Z349,(R (R Z4768 u84 84) u86 86),Z349,Z349⟩,⟨Z1305,(R (R Z5296 u84 84) u106 106),Z1305,Z1305⟩,⟨(R u112 Z2274 112),Z6579,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3190,Z7432,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4932 u76 76) u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5415 u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),Z6770,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3321⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5055 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1774 36),Z5724,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2774,Z6915,Z2774,Z2774⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3877,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),(R (R Z5200 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2104,Z6038,Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R Z7216 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4806 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1337 u94 94),(R Z5327 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2342 u111 111),Z6687,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3220,Z7604,Z3220,Z3220⟩⟩,⟨⟨Z690,(R Z4957 u76 76),Z690,Z690⟩,⟨Z1503,Z5509,Z1503,Z1503⟩,⟨(R u113 Z2572 113),Z6820,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3417⟩,⟨⟨Z885,(R Z5076 u86 86),Z885,Z885⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5751,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2806,Z7003,Z2806,Z2806⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25361 ok25361)
