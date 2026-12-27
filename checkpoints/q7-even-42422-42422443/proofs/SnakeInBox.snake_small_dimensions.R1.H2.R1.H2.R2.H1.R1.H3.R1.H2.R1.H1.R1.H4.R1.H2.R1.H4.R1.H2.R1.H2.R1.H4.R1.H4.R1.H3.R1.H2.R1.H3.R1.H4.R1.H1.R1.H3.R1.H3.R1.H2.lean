import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s26374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 8560280149878373056580) (lf 57349)) (node (lf 121506840682637) (lf 9297942725255005323292) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 1044940126038065160) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 122610312216668) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205138888510980100) (lf 3162451) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 95663954690094) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 945860935041040404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 945832893064970252) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 3473791) (lf 13892968591) (lf 13892968591)) (node (lf 12416606357) (lf 981890277923455040) (lf 12416606357) (lf 12416606357)) (node (lf 12618104422856248573974) (lf 860288695306485802) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956185305) (lf 972885281584218132) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1253401) (lf 9297861658262689251352) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 1117005965339295822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1098981670956818492) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 972878685990748202) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3162419) (lf 1597575) (lf 1597575)) (node (lf 778267) (lf 8043645193033766928412) (lf 778267) (lf 778267)) (node (lf 98531217821735768226848834) (lf 765688908842614796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 5460866824533992112136) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 1908921) (lf 837769592691966006) (lf 1908921) (lf 1908921)) (node (lf 1495245658989871116) (lf 122607492284452) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 68727597867093) (lf 6789203536828359393292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187981) (lf 113255335444515) (lf 1187981) (lf 1187981)) (node (lf 31339772796967) (lf 963875879816708160) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441666201) (lf 1098983323848310826) (lf 119311441666201) (lf 119311441666201)) (node (lf 16980599019) (lf 828755793682972708) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428007049) (lf 8043618169236979400728) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738222026781) (lf 1135043453861691476) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 1044942878508122180) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 7231970451485188653106) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 1826967) (lf 927827290783072284) (lf 1826967) (lf 1826967)) (node (lf 57729259987013) (lf 1004413776973873164) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958123) (lf 1044909887320260616) (lf 1958123) (lf 1958123))) (node (node (lf 7453250302387237781643) (lf 3506539) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4093992997) (lf 981884780365381686) (lf 4093992997) (lf 4093992997)) (node (lf 13826064528) (lf 14497079332) (lf 13826064528) (lf 13826064528)) (node (lf 8121147479) (lf 8560136003903971360780) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 702640713149677584) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 109957605916744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 1004410481391730744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050675216444) (lf 1098979471933243428) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698127515) (lf 83568521478168) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 122609640030271) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 1004423676470984774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 972892980581646392) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 4765048839) (lf 4765048839)) (node (lf 12953329821) (lf 7084369475098456277038) (lf 12953329821) (lf 12953329821)) (node (lf 128107668906181) (lf 122605478903828) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211047) (lf 972886380290555912) (lf 7584211047) (lf 7584211047))) (node (node (lf 85771370446980) (lf 3375481) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384971431) (lf 900822185693216826) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 1004406082137194534) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 8560280119092047478796) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 702645114753925252) (lf 79171280338960) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1581241) (lf 138546787287116) (lf 1581241) (lf 1581241)) (node (lf 53332555817037) (lf 891817742196850748) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980353213) (lf 1044943972181000228) (lf 16980353213) (lf 16980353213))) (node (node (lf 51131384569869) (lf 1116976278525345816) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 882810539452432392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 1098989372571549770) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 972892980850081852) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548869) (lf 3309861) (lf 990910678834053194) (lf 548869)) (node (lf 121508719730829) (lf 819740900531290140) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681115941660810297348) (lf 1098953083654496264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 134154915668084) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432583) (lf 3342675) (lf 84122371432583) (lf 84122371432583)) (node (lf 12282355879) (lf 8043708253324154880046) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 122610043224084) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 1098955282677268492) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224988445433233416) (lf 783715955829489692) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443138197) (lf 1135012667535753280) (lf 16443138197) (lf 16443138197)) (node (lf 135804250415303) (lf 882798991828877354) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360888) (lf 9002902902068126203924) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759285257) (lf 783709903146827800) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399583387) (lf 113257214640206) (lf 103916399583387) (lf 103916399583387)) (node (lf 105181121531399715726917660) (lf 1004411581708681284) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023647) (lf 7231970447087142141994) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3326259) (lf 1335443) (lf 1335443)) (node (lf 86441664369572614215221262) (lf 9298023790048298139676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 828739303625916428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028488) (lf 6936606350433440595976) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2885902347) (lf 3490145) (lf 2885902347) (lf 2885902347)) (node (lf 3959808043) (lf 7600923349557583544374) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 122608163455012) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316500) (lf 7305739392490930634764) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 7516979267) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 105560633245760) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311374549144) (lf 882810542271004722) (lf 119311374549144) (lf 119311374549144)) (node (lf 16846315707) (lf 990885382684229668) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 864774696439644184) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 68723570860061) (lf 117655261151318) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088922204) (lf 1098986069003329604) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050873) (lf 972880885953560632) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 2214830105) (lf 85768350105628) (lf 2214830105) (lf 2214830105)) (node (lf 13490512069) (lf 118760074739724) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 972878683709046792) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 3408241) (lf 1946296333) (lf 1946296333)) (node (lf 164929563033612) (lf 1135007169977679926) (lf 164929563033612) (lf 164929563033612)) (node (lf 1728595) (lf 122610311200804) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 972885281047347212) (lf 16712130791) (lf 16712130791))) (node (node (lf 46730922074131) (lf 819734302656217104) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279136281) (lf 109958679756872) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 1004418177973239864) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599005) (lf 118759872757796) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111115) (lf 83570400526360) (lf 14698111115) (lf 14698111115)) (node (lf 1135012671898730652) (lf 630578720997998600) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 1098987168514957382) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 1044953873154637880) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 13355835527) (lf 13355835527)) (node (lf 864779649611399312) (lf 9150404811357684154414) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15638012041) (lf 1004396185324437524) (lf 15638012041) (lf 15638012041)) (node (lf 7449731119) (lf 9003001974662858768392) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 3506553) (lf 1140973575) (lf 1140973575)) (node (lf 1581201) (lf 102262098198586) (lf 1581201) (lf 1581201)) (node (lf 64327135158341) (lf 1004411579695415334) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710125199416) (lf 1098959680723779604) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838659603) (lf 963849491537641488) (lf 5838659603) (lf 5838659603)) (node (lf 2039993) (lf 1135024762163740748) (lf 2039993) (lf 2039993)) (node (lf 68725718605909) (lf 1004413780195098684) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 120960775323684) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 963853890657894424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559225) (lf 891787499385962504) (lf 12953559225) (lf 12953559225)) (node (lf 7852564517) (lf 118761349439570) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 8560280145480326545468) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 8560280157574954451026) (lf 77978150488493595035746308)) (node (lf 8117414157133615939724) (lf 7600896313666168111132) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026930679425286276) (lf 1004384090159480844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 1044956066809110620) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778629) (lf 3490135) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 95663954755630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 1044957719029415956) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 6789167508031340363788) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724190736521) (lf 95668450983982) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220117) (lf 9150512907644345892928) (lf 16443220117) (lf 16443220117)) (node (lf 118211661586583) (lf 945860936517435434) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854496202495295672) (lf 9002956945263654748180) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330428900450345598996) (lf 7379517368183718068248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260044443) (lf 119853210615892) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832844956) (lf 945863680263340100) (lf 14832844956) (lf 14832844956)) (node (lf 9445859000902036996286) (lf 7305793452179133595690) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3211577) (lf 1409359877) (lf 1409359877)) (node (lf 1564833) (lf 9298059818845317169180) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 882810539720867852) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 8559919828922833928200) (lf 16712016101) (lf 16712016101))) (node (node (lf 9597722763) (lf 3260771) (lf 9597722763) (lf 9597722763)) (node (lf 58827831861259) (lf 900819986669961270) (lf 58827831861259) (lf 58827831861259)) (node (lf 16040714443) (lf 108864469516324) (lf 16040714443) (lf 16040714443)) (node (lf 16712114419) (lf 8117396131735627300876) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 684626313297985552) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 1135012667536048192) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 945860937054306354) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 846777889042399268) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 8043645190834743672856) (lf 1946378251) (lf 1946378251)) (node (lf 8389107741) (lf 105012756471820) (lf 8389107741) (lf 8389107741)) (node (lf 1585337444088922144) (lf 945864786217418822) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162371) (lf 7748515317645549535288) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 2214797329) (lf 963856088607408156) (lf 2214797329) (lf 2214797329)) (node (lf 15638012103) (lf 990868890211549196) (lf 15638012103) (lf 15638012103)) (node (lf 16913350884) (lf 7748479262460251439112) (lf 16913350884) (lf 16913350884))) (node (node (lf 5167620109) (lf 3506545) (lf 5167620109) (lf 5167620109)) (node (lf 11142112669538808283150) (lf 1116992771199991862) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222141603906) (lf 134153237332004) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 8560181039900245147660) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981044251920580612) (lf 9150449830861283524624) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 963883575726948428) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855771) (lf 1044940129259290680) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 891820483057057828) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025429) (lf 7896134288639582126104) (lf 33537051025429) (lf 33537051025429)) (node (lf 516151) (lf 105012487553032) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 118760813355082) (lf 1892547) (lf 1892547)) (node (lf 3522827) (lf 7453367414664683094076) (lf 3522827) (lf 3522827)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 417827) (lf 864786791604420654) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 860290892853379092) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 8117234002149041668108) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723147) (lf 3375485) (lf 5301723147) (lf 5301723147)) (node (lf 11289668611578869858322) (lf 1135009369000935482) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51132995510293) (lf 118760074952742) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456473) (lf 9002776801278559600660) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282175639) (lf 7379400274593406222360) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184537) (lf 136347495694412) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555767885) (lf 118760075132988) (lf 53332555767885) (lf 53332555767885)) (node (lf 909407) (lf 972878685722312742) (lf 909407) (lf 909407))) (node (node (lf 103914386186389) (lf 1116976278525444120) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 945860934235734024) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1004423677276291154) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 8560199085085080240196) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 9003056064037875679324) (lf 1335429)) (node (lf 270351) (lf 7379562406379015110684) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 860278797688422412) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1099000919389798492) (lf 1908841) (lf 1908841))) (node (node (lf 13490069641) (lf 3539291) (lf 13490069641) (lf 13490069641)) (node (lf 12416508041) (lf 95665028595758) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 122606686879780) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315731) (lf 972870987395973132) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940489) (lf 1116988376039227438) (lf 9731940489) (lf 9731940489)) (node (lf 134152768077972) (lf 105560633147456) (lf 134152768077972) (lf 134152768077972)) (node (lf 9076798002144061571222) (lf 990896932791222314) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255266907) (lf 9003056024455457079316) (lf 8255266907) (lf 8255266907))) (node (node (lf 88520954912905) (lf 819738701508034584) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150619963546) (lf 136347495694420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 122610043617348) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 990910676686569514) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 1564827) (lf 85768350040092) (lf 1564827) (lf 1564827)) (node (lf 8486430125394151096454) (lf 891789698409218060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 9002677715489687502856) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422562) (lf 1116992771199696950) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 122609103093796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 7453331359479384997900) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 6715317483540607893520) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 927851480038883400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978123) (lf 1044957721042681906) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619420) (lf 945857082320945188) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107389979) (lf 9298023787849274884120) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472891) (lf 122608700391487) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 118760544133190) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 972886383511781432) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (node (lf 6509830161) (lf 1116978477548699676) (lf 6509830161) (lf 6509830161)) (node (lf 128106595147913) (lf 1044957718492545036) (lf 128106595147913) (lf 128106595147913)) (node (lf 16913350884) (lf 7748515291257270468616) (lf 16913350884) (lf 16913350884))) (node (node (lf 702640716170477700) (lf 3277173) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452175) (lf 864793388674187322) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113218) (lf 860285396503117862) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 9002920912068589207564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 963849490866470928) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 119852807913548) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 1099000916973879352) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 990899676335603748) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129505521677) (lf 963853888913047576) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564855) (lf 860288693024784392) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 990902975072010314) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 9002893916859104002108) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133315338245) (lf 3359055) (lf 40133315338245) (lf 40133315338245)) (node (lf 1315106069256880132) (lf 900815588623450158) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 58829040082955) (lf 891817739512496148) (lf 58829040082955) (lf 58829040082955)) (node (lf 202317723713640) (lf 846753699786424332) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 9731956871) (lf 3539325) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 900825485033406528) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 1044957720237375526) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 9002839851673342902292) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 8043483061248158040088) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487963) (lf 963883575726997582) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555702301) (lf 1004423675799896124) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105583) (lf 6936804527508742930474) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 783712102170083356) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 122610043125768) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1098993770618060882) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 9002956971651933814852) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 9003002007648207601732) (lf 90117)) (node (lf 103914386137229) (lf 7084369465202851627036) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943860034904130) (lf 1044909887320743944) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 127557845901416) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205143286557491204) (lf 3195219) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912193109418018) (lf 95665028431918) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291179273090748661770) (lf 1004418175557320724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679251) (lf 118756651335692) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 16443187379) (lf 105559559340096) (lf 16443187379) (lf 16443187379)) (node (lf 119311441748167) (lf 1004403883382341674) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956054201) (lf 8117450179329202356244) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13745439023113) (lf 6715398552731947221016) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 963883576398102606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 1099000917242314812) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 8117396148228301717546) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3195187) (lf 1204363) (lf 1204363)) (node (lf 188431) (lf 864776896805077020) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 860285394758287372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040712) (lf 630578717038575624) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033271307) (lf 3408225) (lf 5033271307) (lf 5033271307)) (node (lf 1908873) (lf 837769593765707830) (lf 1908873) (lf 1908873)) (node (lf 1495245658989821964) (lf 105015708942372) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 112434676557187077582389332) (lf 6936777489418304241676) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187977) (lf 119852807913507) (lf 1187977) (lf 1187977)) (node (lf 31339772796951) (lf 963875880890449984) (lf 31339772796951) (lf 31339772796951)) (node (lf 136903762043033) (lf 1098971775352168490) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980599003) (lf 882798990016725028) (lf 16980599003) (lf 16980599003))) (node (node (lf 6789122479188201341064) (lf 837753100017549336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311931) (lf 981902372954128470) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 1044942872669577284) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 7231970454783723536440) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 1826959) (lf 7896134290838605381660) (lf 1826959) (lf 1826959)) (node (lf 40136939708425) (lf 945860934504169484) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056427) (lf 7231889363602151653384) (lf 2056427) (lf 2056427))) (node (node (lf 1155085) (lf 3539307) (lf 1155085) (lf 1155085)) (node (lf 2885984269) (lf 100062001266742) (lf 2885984269) (lf 2885984269)) (node (lf 1687696) (lf 14496292900) (lf 1687696) (lf 1687696)) (node (lf 8121147447) (lf 9002857861673805905932) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 702640714223419408) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 1117002666804412488) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 891817741928415288) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025498824769596) (lf 882808885621522468) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12550627475) (lf 963853888912982040) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 14967046207) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1044943978019749958) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 8117513249515194957880) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 10805780625) (lf 7600878309163263246382) (lf 10805780625) (lf 10805780625)) (node (lf 119310502109321) (lf 860278798225293332) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211023) (lf 8117513223126915891208) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798148) (lf 3424633) (lf 85771571798148) (lf 85771571798148)) (node (lf 8781505959233624260750) (lf 900822186498523194) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 882810541465698342) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621024313) (lf 9003001976861882023948) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1237015) (lf 79172354080784) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 981902372551442508) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057755) (lf 1004411581171810364) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345000124) (lf 990902974870536228) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85835946946058649289785356) (lf 1134990677303263256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 882780300131205128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 1098989367538212938) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 8560235109484052758588) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 8560280153176907939914) (lf 155655)) (node (lf 6936696433977169445004) (lf 9150404801462079504412) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115943859833552900) (lf 1099000913752653832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 134154915053663) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268778631) (lf 3359063) (lf 10268778631) (lf 10268778631)) (node (lf 11745419399) (lf 927837187193028654) (lf 11745419399) (lf 11745419399)) (node (lf 120410416439435) (lf 990873288258060308) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 6272640659568023879692) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784716) (lf 819750800632234030) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685090965) (lf 927847081992372288) (lf 12685090965) (lf 12685090965)) (node (lf 119311441649815) (lf 891817740988891178) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 9002920916466635718676) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31338296188937) (lf 783709903683698712) (lf 31338296188937) (lf 31338296188937)) (node (lf 102816351084699) (lf 981902372551442516) (lf 102816351084699) (lf 102816351084699)) (node (lf 105181121517887267174711324) (lf 909834883244310596) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023615) (lf 972880885014036522) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1319067) (lf 900805692481929244) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 1004403881369075724) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 7231754255613330292744) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033385995) (lf 3514795) (lf 5033385995) (lf 5033385995)) (node (lf 7181033515) (lf 864791189650931766) (lf 7181033515) (lf 7181033515)) (node (lf 12322920488879339945998) (lf 107764957872164) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798484) (lf 7453313345080875483148) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570207763) (lf 5756068777307456864272) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 1116998268757999680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006220952) (lf 1004410480989077554) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846250203) (lf 1044928579017981988) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969822190145161576584) (lf 7600923333064909127704) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362575901) (lf 119854284406874) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348640) (lf 1099000917779185732) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050817) (lf 8117414170323392626744) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 2214830097) (lf 85769423847452) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125765) (lf 118756651819020) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943787) (lf 8117396129536604045320) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 3441009) (lf 42333143965709) (lf 42333143965709)) (node (lf 164930771042316) (lf 981884780768084022) (lf 164930771042316) (lf 164930771042316)) (node (lf 50033618231379) (lf 127556167467044) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 8117450174931155845132) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190542357) (lf 9150404794865009737744) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023577) (lf 1117002666804510792) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733373595) (lf 118760075100216) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598973) (lf 990895278289027108) (lf 16980598973) (lf 16980598973))) (node (node (lf 14698373275) (lf 1116976278525280280) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 1004379691844468744) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1099000917913403462) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 1098997068683182136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 11208417415) (lf 11208417415)) (node (lf 303139) (lf 7600896323561772761134) (lf 303139) (lf 303139)) (node (lf 128107668906121) (lf 1004400583371014164) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943823) (lf 666609713080860684) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3539321) (lf 3154255887) (lf 3154255887)) (node (lf 12886327440) (lf 102261024522298) (lf 12886327440) (lf 12886327440)) (node (lf 46734814781461) (lf 1004413778718703654) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554793) (lf 8117315071340380995604) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 981863890047156240) (lf 5838921751) (lf 5838921751)) (node (lf 16711622809) (lf 119853210615884) (lf 16711622809) (lf 16711622809)) (node (lf 51133398294557) (lf 945860937725395004) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 1098999263142838308) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663780156267462668) (lf 981868288093667352) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559201) (lf 1004411577682149384) (lf 12953559201) (lf 12953559201)) (node (lf 6778560549) (lf 122610043732050) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 9003056046445689634876) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 9003002015344788996178) (lf 1106053)) (node (lf 8117414155484147122316) (lf 837755299040804892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026930679425286276) (lf 105012755988492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 1044957723861254236) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 3391835) (lf 13490004101) (lf 13490004101)) (node (lf 1515687) (lf 95665028497454) (lf 1515687) (lf 1515687)) (node (lf 1053962173196812426) (lf 1098983322371915796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 7231889365801174908940) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 95668451049518) (lf 9731956877) (lf 9731956877)) (node (lf 103366442500244) (lf 963875879145603136) (lf 103366442500244) (lf 103366442500244)) (node (lf 135804116164759) (lf 1004418177033715754) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615723) (lf 1098997066267262996) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330428900450345598984) (lf 819738700165857304) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7010609527555859234970) (lf 119854284357716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944732) (lf 1004418178778546244) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 8560172049193664806954) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 2483101701) (lf 2483101701)) (node (lf 1826977) (lf 85767544733724) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 882782499154460684) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016073) (lf 666607514057605128) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403029131) (lf 3309923) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532267569981440010) (lf 9150485880549023481910) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893197967) (lf 122608834625572) (lf 13893197967) (lf 13893197967)) (node (lf 16980549875) (lf 8560117989505461846028) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 684626313834856464) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 109956800544840) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 1004418177570586674) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 882806686598234148) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3959660571) (lf 864774697781821464) (lf 3959660571) (lf 3959660571)) (node (lf 11658900736126696767516) (lf 122605479125012) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 843877) (lf 945864779774967878) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 972885284000137272) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 4362346521) (lf 981870487116922908) (lf 4362346521) (lf 4362346521)) (node (lf 13490512009) (lf 1004423672578670604) (lf 13490512009) (lf 13490512009)) (node (lf 16913350884) (lf 972880882732335112) (lf 16913350884) (lf 16913350884))) (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328850567594852366) (lf 7379562422871689527354) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102157552558725185994768402) (lf 134148203995172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 7748542315054057996300) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046450943836164) (lf 900799095412162576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 981897974504865868) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675210) (lf 1044957721445335096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 909834881834975268) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237069845) (lf 927825092565123096) (lf 51129237069845) (lf 51129237069845)) (node (lf 516143) (lf 122604673597448) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 118760812568650) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 7748515319844572790844) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (node (lf 1368227) (lf 864786792409727022) (lf 1368227) (lf 1368227)) (node (lf 58829174317131) (lf 882810540257738772) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040714415) (lf 9002677717688710758412) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 3391869) (lf 5301723143) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 102262098362426) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045589) (lf 122610043371558) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775325369) (lf 7231952420594004721684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429659287) (lf 702645109854011416) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 138546787385420) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 118759873044540) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 7231970444888118886438) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230805) (lf 1134990677303361560) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 1004418174752014344) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 1044950575089516626) (lf 2007269) (lf 2007269)) (node (lf 3490077) (lf 972892981386952772) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 778273) (lf 864776895462899740) (lf 778273) (lf 778273)) (node (lf 56630687948871) (lf 747674510333100044) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1099005865245966440) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13490135177) (lf 3244381) (lf 13490135177) (lf 13490135177)) (node (lf 15637880999) (lf 1116988373153349678) (lf 15637880999) (lf 15637880999)) (node (lf 51132458688525) (lf 105014769303588) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315699) (lf 8117333081340843999244) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940489) (lf 1135002774548742190) (lf 9731940489) (lf 9731940489)) (node (lf 134153036513428) (lf 1116998268757901376) (lf 134153036513428) (lf 134153036513428)) (node (lf 9076798002144061472918) (lf 1004423674591936554) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255266875) (lf 765703198936973348) (lf 8255266875) (lf 8255266875))) (node (node (lf 119307817394325) (lf 819738702581776408) (lf 119307817394325) (lf 119307817394325)) (node (lf 9224227823600260169882) (lf 138546787385428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 990899682979577924) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 9003001993354556440618) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3178813) (lf 4630618117) (lf 4630618117)) (node (lf 1826971) (lf 85769423781916) (lf 1826971) (lf 1826971)) (node (lf 8486466154191170060422) (lf 1004411577950584844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266891) (lf 828737101985251336) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476885643) (lf 3309929) (lf 11476885643) (lf 11476885643)) (node (lf 1053937981793255562) (lf 927841585239539766) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893181585) (lf 115461539381284) (lf 13893181585) (lf 13893181585)) (node (lf 16980549861) (lf 7748479264659274694668) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 7379400270195359711248) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8043708267617806041160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 1004406083345154104) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227619388) (lf 118759604289572) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537361555) (lf 900803494800850968) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 107764958093380) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 122610043633734) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 8117459206319666413624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 2617368583) (lf 2617368583)) (node (lf 6510092321) (lf 1134992876326617116) (lf 6510092321) (lf 6510092321)) (node (lf 14564270277) (lf 1098983321835044876) (lf 14564270277) (lf 14564270277)) (node (lf 2064612) (lf 972885280778911752) (lf 2064612) (lf 2064612))) (node (node (lf 702640716170477700) (lf 3309941) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 864793389479493690) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 1004400584578973734) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 8117513225325939146764) (lf 2039929) (lf 2039929))) (node (node (lf 10537345173) (lf 79171280273424) (lf 10537345173) (lf 10537345173)) (node (lf 12416639129) (lf 6443139148) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 882810542942093372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549853) (lf 1044942872669356068) (lf 16980549853) (lf 16980549853))) (node (node (lf 33537050976269) (lf 981868287690965016) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 1004403881100640264) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 1004423676739420234) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 7748524327043827548220) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 900815589428756526) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1004411578487455764) (lf 58829979639883) (lf 58829979639883)) (node (lf 202318730371182) (lf 882782497342259212) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 13892722831) (lf 3359103) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 900825486107148352) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 1098983323579875366) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238745) (lf 972880883537641492) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642887) (lf 702645111196188696) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 981897974504915022) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057693) (lf 1044940129527726140) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 7231952432688632627242) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638229) (lf 7600842270470639566876) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663171) (lf 990896930509520904) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1099000918718709842) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 990910678431400004) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 9003056050843736145988) (lf 155653)) (node (lf 121506572181645) (lf 819740899189112860) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 1044957718224109576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 127557845188703) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205143287027277830) (lf 3227987) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 927837186387722286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233316286277107722) (lf 118760074805268) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 990868890009763852) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 783715955024183312) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685041813) (lf 105560633081920) (lf 12685041813) (lf 12685041813)) (node (lf 135804250415315) (lf 860290894329774122) (lf 135804250415315) (lf 135804250415315)) (node (lf 136904835801273) (lf 8560172037099036901396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31337759301641) (lf 7084333434206809341976) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399648939) (lf 963883577471844430) (lf 103916399648939) (lf 103916399648939)) (node (lf 105181121531399715726983244) (lf 891820491177246788) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056383) (lf 8560118005998136262698) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3227955) (lf 1335435) (lf 1335435)) (node (lf 516111) (lf 864776897878818844) (lf 516111) (lf 516111)) (node (lf 98531217785703672605851654) (lf 801717705861644300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 6272523563778688778248) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2885804043) (lf 3440993) (lf 2885804043) (lf 2885804043)) (node (lf 127555698213000) (lf 7379562420672666271798) (lf 127555698213000) (lf 127555698213000)) (node (lf 1695823) (lf 122607894986788) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 6936804511016068513804) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1319057) (lf 6443139107) (lf 1319057) (lf 1319057)) (node (lf 30239992635415) (lf 981890278326222912) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903761928345) (lf 860288695843356722) (lf 136903761928345) (lf 136903761928345)) (node (lf 16980598971) (lf 945849385739436068) (lf 16980598971) (lf 16980598971))) (node (node (lf 7969714099905612644488) (lf 837753101091291160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124061) (lf 981902374027870294) (lf 4094124061) (lf 4094124061)) (node (lf 1827031) (lf 1044957722250641476) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 7453331383668640809016) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627507527822) (lf 927827291588378652) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 945832893937762316) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925323) (lf 7305676339897124077576) (lf 1925323) (lf 1925323))) (node (node (lf 42332338626571) (lf 3285391) (lf 42332338626571) (lf 42332338626571)) (node (lf 4093992973) (lf 100063075008566) (lf 4093992973) (lf 4093992973)) (node (lf 13826064528) (lf 14967046180) (lf 13826064528) (lf 13826064528)) (node (lf 7986667575) (lf 7305793435686459179020) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 783705505637187600) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 963880277863219272) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439179) (lf 1004411580903374904) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599029) (lf 909830483788398628) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698111123) (lf 981868287690899480) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472861) (lf 127558314950719) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925349) (lf 1044957722384859206) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 9002956965054864048184) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 12953329817) (lf 819750795330633774) (lf 12953329817) (lf 12953329817)) (node (lf 15638143177) (lf 1004393986301149204) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 9002956938666584981512) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 1581231) (lf 102260219150394) (lf 1581231) (lf 1581231)) (node (lf 64327672045651) (lf 882796792805621798) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515448) (lf 828743699055018004) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691192343) (lf 1116971880478834704) (lf 3691192343) (lf 3691192343)) (node (lf 16711688377) (lf 117654187327564) (lf 16711688377) (lf 16711688377)) (node (lf 53332555816989) (lf 909832140706365500) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 990907372917112868) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 8043744270026546003992) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 1004410478170505224) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 1099000918181838922) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 1044953873423073340) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 990910679370924114) (lf 155659)) (node (lf 8117288054694580748428) (lf 7379535384781250838556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125357748953282) (lf 860268902083624972) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257831) (lf 134155385634932) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004103) (lf 3408215) (lf 13490004103) (lf 13490004103)) (node (lf 12282290311) (lf 963865983540953134) (lf 12282290311) (lf 12282290311)) (node (lf 1053962173398212802) (lf 1004423673115541524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 6936723446222775697420) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784712) (lf 837765199141748782) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16443220153) (lf 7896134310629814681664) (lf 16443220153) (lf 16443220153)) (node (lf 135804250415255) (lf 1004411579963850794) (lf 135804250415255) (lf 135804250415255)) (node (lf 9187586568371679461560) (lf 972892978165727252) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84626873552489231146975240) (lf 9150368770466037219352) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 117654187327572) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 1004413780731969604) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 8117414162626811232298) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 1319063) (lf 8043681221830785957916) (lf 1319063) (lf 1319063)) (node (lf 113812943986823) (lf 860290892316508172) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712016103) (lf 7305541231908302716936) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033517067) (lf 3539297) (lf 5033517067) (lf 5033517067)) (node (lf 32438747488267) (lf 864791190456238134) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339913230) (lf 107758515421220) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250566740) (lf 7748461250260765179916) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570224147) (lf 6715299469142098378768) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 1135012667535917120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117012018962432152) (lf 1004411580500721714) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16846250171) (lf 1098971775351734308) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161560200) (lf 864774696976515096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389140541) (lf 136347495825504) (lf 8389140541) (lf 8389140541)) (node (lf 12987084341976450695200) (lf 909835982755938374) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018049) (lf 9002857885863061717048) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 4362346525) (lf 1116978477548601372) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 122610043158540) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 7231970428395444469768) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167521805) (lf 3457393) (lf 5167521805) (lf 5167521805)) (node (lf 164930770993164) (lf 100063075106870) (lf 164930770993164) (lf 164930770993164)) (node (lf 63228026216531) (lf 127550328922148) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 8560172032700990390284) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 837748701165731856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405189058732695606) (lf 1135017065582428232) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 138003407855819) (lf 122610043519032) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067049149) (lf 1044938474622779428) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8043618171440365453450) (lf 1134990677303197720) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 860268901815189512) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 945866978798223434) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 8560280143281303289912) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 13355901063) (lf 13355901063)) (node (lf 319523) (lf 837765193840148526) (lf 319523) (lf 319523)) (node (lf 8560262138234951729288) (lf 860288693830090772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943791) (lf 6789068428839538032652) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3187075) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 102262098264122) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 945860936248999974) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 9002758786880050085908) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10268893331) (lf 6715317487938654404632) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 1135026961187029068) (lf 12953526425) (lf 12953526425)) (node (lf 51133398229021) (lf 945859282216828988) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007711) (lf 1099005860212703268) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736230924) (lf 9298140881439586730008) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445602264933595545760) (lf 909801897895477256) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908965) (lf 990907379560972370) (lf 1908965) (lf 1908965)) (node (lf 3522841) (lf 972886384317087812) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 9003056058540317540434) (lf 1138821)) (node (lf 8117414157133615890572) (lf 837755300114546716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125357547602052) (lf 76972189581324) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 1098999268176199772) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268844169) (lf 3440987) (lf 10268844169) (lf 10268844169)) (node (lf 1368201) (lf 1116988373153251374) (lf 1368201) (lf 1368201)) (node (lf 8634058124478159274122) (lf 1099000914557960212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 7453250294686092181516) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187983) (lf 95668451147822) (lf 1187983) (lf 1187983)) (node (lf 134153036562610) (lf 981890277923520576) (lf 134153036562610) (lf 134153036562610)) (node (lf 135804116066455) (lf 118760074985514) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 8560280123490093989908) (lf 8389615707) (lf 8389615707))) (node (node (lf 84122774184073) (lf 7600878297068635340824) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029098) (lf 1117012562409111636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297944732) (lf 118760410701892) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 8117459198623085019178) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 1269911) (lf 963856087936237596) (lf 1269911) (lf 1269911)) (node (lf 8486466157489772093634) (lf 1004410478438940684) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425608) (lf 6936642379230459625480) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 102816082649227) (lf 100061195894838) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714439) (lf 111063492804644) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028069) (lf 9002839847275296391180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 7895891089861657165840) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418967) (lf 981894675969966152) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978131) (lf 122610043469874) (lf 67626206978131) (lf 67626206978131)) (node (lf 70926889558109) (lf 891813885987192868) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6107144219) (lf 864774698855563288) (lf 6107144219) (lf 6107144219)) (node (lf 12953559227) (lf 14965792804) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 1004418178912763974) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 8117450199120411656248) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 6509830169) (lf 981870488190664732) (lf 6509830169) (lf 6509830169)) (node (lf 128107668906183) (lf 1044940126306500620) (lf 128107668906183) (lf 128107668906183)) (node (lf 1917156) (lf 8117414143935113560072) (lf 1917156) (lf 1917156))) (node (node (lf 86321394720907) (lf 3178869) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 864793388137316410) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438002440724053245970) (lf 134155384815652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 972888579582279692) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046451145187332) (lf 900799096754339856) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12416639129) (lf 113256140750924) (lf 12416639129) (lf 12416639129)) (node (lf 8191345281055680184474) (lf 1098983324787834936) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 945863679390810148) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237069837) (lf 9150512885654113337368) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581247) (lf 1004393985495842824) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 122610043666506) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 972885284268572732) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3440973) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400995) (lf 9150449847353957941294) (lf 1400995) (lf 1400995)) (node (lf 43435877294091) (lf 882786897200971796) (lf 43435877294091) (lf 43435877294091)) (node (lf 1076488969238724782) (lf 747674506507878412) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5301985295) (lf 3416479) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 1116994970223116346) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135043605) (lf 990896932522786854) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283625) (lf 7748461254658811691028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 7600761203478323494936) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 136347495825484) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 122610043551804) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 8117414160427787976742) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186381) (lf 1116976278525575192) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 118760074706952) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 1044950569250971730) (lf 1876165) (lf 1876165)) (node (lf 3522845) (lf 8117513256112264724548) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 1204359) (lf 1204359)) (node (lf 221207) (lf 7600923335263932383260) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 1004393985764278284) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500755017) (lf 1099005860212703327) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7379382255801213173892) (lf 3277149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637733513) (lf 1135002771931267118) (lf 15637733513) (lf 15637733513)) (node (lf 51132458639373) (lf 122606955348004) (lf 51132458639373) (lf 51132458639373)) (node (lf 16309182643) (lf 8560054939110678544396) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715085) (lf 109962102308936) (lf 10805715085) (lf 10805715085)) (node (lf 134153036562580) (lf 1135012667535818816) (lf 134153036562580) (lf 134153036562580)) (node (lf 9076798001593970114710) (lf 1044940128319766570) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 846767993437601828) (lf 8255135803) (lf 8255135803))) (node (node (lf 119307280490633) (lf 837753098675372056) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 136347495825492) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 990899676537126980) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 6936804531906789441586) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 1237135) (lf 1116978477548535836) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 909832137485139980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 882780298319003656) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3342697) (lf 13624369291) (lf 13624369291)) (node (lf 1053944578863022218) (lf 9150512902146787754038) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1687752) (lf 115455096930340) (lf 1687752) (lf 1687752)) (node (lf 1135043461982863588) (lf 972880883000770572) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 702640711807500304) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 927851480844189768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 882810542673657912) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 990893079265738788) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 9150485864056349065240) (lf 10537361547) (lf 10537361547)) (node (lf 16980091067) (lf 122608834625599) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 990900782491205702) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 972888582535069752) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 4764852231) (lf 4764852231)) (node (lf 10805813401) (lf 1116978477548830748) (lf 10805813401) (lf 10805813401)) (node (lf 15638012101) (lf 1098955282677751820) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 8117450172732132589576) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 3342709) (lf 79174300680324) (lf 79174300680324)) (node (lf 11745419407) (lf 864793390553235514) (lf 11745419407) (lf 11745419407)) (node (lf 1089988771729391762) (lf 1004403883113906214) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 9002956940865608237068) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268876933) (lf 79172354015248) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 7516880972) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 882808887433527356) (lf 1810525) (lf 1810525)) (node (lf 16980549821) (lf 1098986069003108388) (lf 16980549821) (lf 16980549821))) (node (node (lf 51129237020685) (lf 83569326850072) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 860290892048072712) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1044946171204460618) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 8117477222917199183932) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9739988966106397196292) (lf 3490127) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239724199943) (lf 9150485876150976970798) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033081278475) (lf 909808494965243924) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723048) (lf 891789696731217932) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706443) (lf 3383707) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 9150485886046581620800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672326) (lf 1099000915765919782) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641238713) (lf 9002857866071852417044) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 702645112269930520) (lf 14429905047) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 113256140800078) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556749) (lf 1044938474623066172) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105535) (lf 7453313361573549899818) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682645) (lf 783712102706954268) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 990866691188293640) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 120960776134748) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 1044953873959944260) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 1044953874094161990) (lf 286725)) (node (lf 121508719730837) (lf 819740899725983772) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681079912863791333380) (lf 1098983321566609416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 127558315868264) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205143287027277828) (lf 3277139) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10847144912192639614982) (lf 7896134300734210031662) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 118757188689940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332435) (lf 1044912086343516172) (lf 8255332435) (lf 8255332435))) (node (node (lf 18143082815497) (lf 783715955561054232) (lf 18143082815497) (lf 18143082815497)) (node (lf 16443220147) (lf 1116998268757835840) (lf 16443220147) (lf 16443220147)) (node (lf 119311441748119) (lf 882810541734133802) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 9002893894868871446548) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143619751945) (lf 7379481339386699038744) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648923) (lf 981897974907617358) (lf 103916399648923) (lf 103916399648923)) (node (lf 105180088500219139439820828) (lf 891820484734795844) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023663) (lf 9002839863767970807850) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3277107) (lf 1597579) (lf 1597579)) (node (lf 778255) (lf 9150449837458353291292) (lf 778255) (lf 778255)) (node (lf 98531217821732469624815622) (lf 860288693293219852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860044872) (lf 6789032397843495747592) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5033287691) (lf 3473761) (lf 5033287691) (lf 5033287691)) (node (lf 1400875) (lf 864791189114060854) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 105015977410596) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681428) (lf 7231952416195958210572) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1204243) (lf 10939531348) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 981890279399964736) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354006221000) (lf 860290894866645042) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315739) (lf 118758664650788) (lf 16846315739) (lf 16846315739))) (node (node (lf 7969822190145161576596) (lf 7379562404179991855128) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107771) (lf 9150566962934502342742) (lf 8389107771) (lf 8389107771)) (node (lf 1827023) (lf 1098986074036666436) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 7748479288848530505784) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 1318945) (lf 981870486714220572) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 1004418175020449804) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925291) (lf 8560054936911655288840) (lf 1925291) (lf 1925291))) (node (node (lf 42333143932939) (lf 3375473) (lf 42333143932939) (lf 42333143932939)) (node (lf 4093943821) (lf 1116992771199762486) (lf 4093943821) (lf 4093943821)) (node (lf 1638544) (lf 120959097602084) (lf 1638544) (lf 1638544)) (node (lf 16712130803) (lf 7748515293456293724172) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 7084369458605781860368) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023607) (lf 981894676372734024) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 945860937456959544) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 945859281344233508) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 83569326784536) (lf 12550627467) (lf 12550627467)) (node (lf 16980091037) (lf 860264503768612872) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 1098987173548294214) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 990910677626093624) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (node (lf 12953329809) (lf 819750796135940142) (lf 12953329809) (lf 12953329809)) (node (lf 14564270217) (lf 860280997248581652) (lf 14564270217) (lf 14564270217)) (node (lf 7449960527) (lf 1044953869933412360) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973579) (lf 3473785) (lf 1140973579) (lf 1140973579)) (node (lf 1433745) (lf 102261024456762) (lf 1433745) (lf 1433745)) (node (lf 51132995624981) (lf 1004410480183771174) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417144) (lf 882786895388770324) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838675991) (lf 1134986279256752144) (lf 5838675991) (lf 5838675991)) (node (lf 1515673) (lf 117655261069388) (lf 1515673) (lf 1515673)) (node (lf 51133398294605) (lf 909830485197799484) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056879) (lf 1098993765584617508) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 963853889584152600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 891817738707189768) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 118761350226002) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 1098997068951617596) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 1098997070428012626) (lf 286739)) (node (lf 8117414157133615939732) (lf 837755297698627612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 109964384813188) (lf 666609717040283660) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040911047) (lf 1044956072647655516) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503646887) (lf 981880382318870574) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 1044940126843371540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 8117315066942334484492) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971768328) (lf 864786796906020910) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16443187349) (lf 927847082797678656) (lf 16443187349) (lf 16443187349)) (node (lf 135804116164807) (lf 909820589593149482) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 8117513229723985657876) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330320810210796666888) (lf 7084369463003828371480) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109979) (lf 1135024762163740756) (lf 138001260109979) (lf 138001260109979)) (node (lf 16913244378) (lf 945863686705791044) (lf 16913244378) (lf 16913244378)) (node (lf 1958079) (lf 9002857878166480322602) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3506487) (lf 872488965) (lf 872488965)) (node (lf 1319055) (lf 900805693824106524) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 846753702135431180) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 8117197971152999383048) (lf 15638257865) (lf 15638257865))) (node (node (lf 80396297311661228071944203) (lf 3162467) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 58827831894059) (lf 864791191529979958) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 122608700391460) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028083) (lf 972878683977482252) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570256915) (lf 7084234350616960499728) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669491) (lf 1116998268758130752) (lf 135802102669491) (lf 135802102669491)) (node (lf 136354006106264) (lf 1004413779524010034) (lf 136354006106264) (lf 136354006106264)) (node (lf 16846119099) (lf 882803388063301668) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 7896071238244798824472) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 138546787516512) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695200) (lf 1004413780866187334) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304157634752) (lf 7453367412465659838520) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 882786900221427845) (lf 3547567) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 6509830173) (lf 1134992876326518812) (lf 6509830173) (lf 6509830173)) (node (lf 14564270279) (lf 990896930777956364) (lf 14564270279) (lf 14564270279)) (node (lf 15772246187) (lf 7453331357280361742344) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167489029) (lf 3482023) (lf 5167489029) (lf 5167489029)) (node (lf 1433647) (lf 1116992771199860790) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 127558314950692) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 9002893890470824935436) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980732527781374738436) (lf 864770298930003984) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1405189058732695576) (lf 113255335444556) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 120410684874907) (lf 990893079467360312) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050869) (lf 1098981670956531748) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286173) (lf 927825091759816728) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 1004384089891045384) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 1004418179181199434) (lf 1990887) (lf 1990887)) (node (lf 3457291) (lf 9003002001051137835064) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13356032135) (lf 13356032135)) (node (lf 352291) (lf 7379562416274619760686) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1004403881905946644) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7748299120674179547148) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154239499) (lf 3219847) (lf 3154239499) (lf 3154239499)) (node (lf 63225878470707) (lf 1116994970223018042) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045637) (lf 1004418176765280294) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 6789167512429386874900) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10268893319) (lf 7084252369413516525592) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 7516979276) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 1004418178241675324) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 6936741474914936373286) (lf 974959) (lf 974959))) (node (node (lf 86322065875085) (lf 83570400690200) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 1004413776705437704) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 990907373118521426) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 972888583340376132) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1098999269853921372) (lf 1204357)) (node (lf 270363) (lf 9150422815860589019164) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 122604942032908) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1098999263142862940) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187435657) (lf 3490139) (lf 110511187435657) (lf 110511187435657)) (node (lf 1908903) (lf 1135002771931168814) (lf 1908903) (lf 1908903)) (node (lf 51132458688581) (lf 105014500835364) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880243) (lf 7748398199865981878284) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417976457) (lf 95668451278894) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098981675520901268) (lf 105559559405632) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8191327264458147414166) (lf 118758665084970) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 9003001981259928535060) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307280507029) (lf 819738700702728216) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227824150620029082) (lf 7516979284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913244316) (lf 118760409915460) (lf 16913244316) (lf 16913244316)) (node (lf 8658067569) (lf 8560181056392919564330) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1409392645) (lf 1409392645)) (node (lf 1269903) (lf 981870486714155036) (lf 1269903) (lf 1269903)) (node (lf 7896134315035445444742) (lf 891817738975625228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 8117233999950018412552) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 837765199679471754) (lf 100062001201206) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893165199) (lf 111057050353700) (lf 13893165199) (lf 13893165199)) (node (lf 16980582645) (lf 7231970430594467725324) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 9150269686876188377104) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 109957605851208) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278171) (lf 1004423675128807474) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329235005) (lf 909828284765110308) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107127819) (lf 9150449835259330035736) (lf 6107127819) (lf 6107127819)) (node (lf 106115557187741) (lf 105014769737770) (lf 106115557187741) (lf 106115557187741)) (node (lf 827459) (lf 118760544919622) (lf 827459) (lf 827459)) (node (lf 3252619) (lf 9002893914660080746552) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 4362346513) (lf 85769423945756) (lf 4362346513) (lf 4362346513)) (node (lf 119310502125705) (lf 1044912086343999500) (lf 119310502125705) (lf 119310502125705)) (node (lf 2064618) (lf 9002857859474782650376) (lf 2064618) (lf 2064618))) (node (node (lf 86321394720901) (lf 3195253) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 7600923351756606799930) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020455122562727954) (lf 860280998456541222) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 8560199054298754662412) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876947) (lf 79170474967056) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 117653516222540) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 1098979471933562936) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050813) (lf 118760409694244) (lf 17249050813) (lf 17249050813))) (node (node (lf 33537319477269) (lf 9298086838244058185752) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564859) (lf 860280996443275272) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 990902981514461258) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 8117450201319434911804) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271621) (lf 3490125) (lf 13745036271621) (lf 13745036271621)) (node (lf 1466531) (lf 9298023799943902789678) (lf 1466531) (lf 1466531)) (node (lf 58829979623499) (lf 1004410478975811604) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200723048) (lf 828739301008506892) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956875) (lf 3506557) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 900825484228100160) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1004423674323501094) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 972878684514353172) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642899) (lf 702645110390882328) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 138546787516492) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057741) (lf 990896933999181884) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105591) (lf 6789203553321033809962) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230797) (lf 7084333436405832597532) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 118756383383560) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1044957723190165586) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 8560235113882099269700) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 1335431) (lf 1335431)) (node (lf 221199) (lf 864776895999770652) (lf 221199) (lf 221199)) (node (lf 56630687883271) (lf 860280996711710732) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642341) (lf 1099005867393450088) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 1515657) (lf 837769591886659638) (lf 1515657) (lf 1515657)) (node (lf 1495237412451287052) (lf 105015306240036) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007157) (lf 9002776796880513089548) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 10939531340) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 8043744292016778559552) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 1044957720505810986) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599027) (lf 882796790993436708) (lf 16980599027) (lf 16980599027))) (node (node (lf 119309428007061) (lf 837753099212242968) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575931) (lf 138546787516500) (lf 4362575931) (lf 4362575931)) (node (lf 778327) (lf 1004423676336767044) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 972878686527619122) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3309885) (lf 4630683653) (lf 4630683653)) (node (lf 1564823) (lf 1134992876326453276) (lf 1564823) (lf 1564823)) (node (lf 1646665) (lf 909804096918732812) (lf 1646665) (lf 1646665)) (node (lf 13355992209000575352874) (lf 891787497707962376) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 13624500363) (lf 3441003) (lf 13624500363) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 963870381587464246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13826064528) (lf 122609640030244) (lf 13826064528) (lf 13826064528)) (node (lf 2023543) (lf 8117414146134136815628) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 702640712344371216) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 981894675970031688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072694811) (lf 882806688410271800) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227422780) (lf 1044936275599491108) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550643867) (lf 927825091357147160) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 122609103093823) (lf 139100906021021) (lf 139100906021021)) (node (lf 876579) (lf 990900776048754758) (lf 876579) (lf 876579)) (node (lf 3318163) (lf 8117477220718175928376) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 4764917767) (lf 4764917767)) (node (lf 10805813393) (lf 1134992876326748188) (lf 10805813393) (lf 10805813393)) (node (lf 13490495625) (lf 105013292859412) (lf 13490495625) (lf 13490495625)) (node (lf 7584211051) (lf 9002893888271801679880) (lf 7584211051) (lf 7584211051))) (node (node (lf 85771571798154) (lf 3252619) (lf 85771571798154) (lf 85771571798154)) (node (lf 16040452263) (lf 9150449853951027707962) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970752647314) (lf 860290894061338662) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122665) (lf 990910674673303564) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537312389) (lf 1116971880478769168) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297241) (lf 136347495596108) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555817045) (lf 1004410481660166204) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 909835981346619428) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569877) (lf 83570400591896) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 1004406080123928584) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 1044957722653294666) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 8560199080687033729084) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760533807327459983364) (lf 3539279) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 95663149383726) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829174300683) (lf 1004413777510744084) (lf 58829174300683) (lf 58829174300683)) (node (lf 202318730371176) (lf 909804095509135372) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 13892706439) (lf 3441023) (lf 13892706439) (lf 13892706439)) (node (lf 12685090995) (lf 105558754033728) (lf 12685090995) (lf 12685090995)) (node (lf 12618104422856248672278) (lf 860285396771553322) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641107641) (lf 7748515297854340235284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7896026202252887867526) (lf 9150287705672744402968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 113257214541902) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51132995575837) (lf 1044957721713770556) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056439) (lf 7748461266753439596586) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638221) (lf 783712103512260636) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 1004423672310235144) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 120960775348316) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 1098997069488488516) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p26374 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101c2048499092e13d427484c11d5e3f1c77b8fc100de01241028f9f0a2205840d5826301c51ece0138e491f66111c2f9888b03323ef41f98fcb0bbe17242e384c100de1ecc40487bf10b2102427a84e91dee3f047cf84dc8f67009c7248f3b04d6222c81844c1804e39247d984471e7609ac44585df1f72016438887b30982040c04087c70f6a201413c471184d6200c13c44c1804e39247dc80590c3211b47d98447111606647de83f310ba410425284c08e1b1c443bb870c911700cc79d4199833217242e2888b07e23ee42578490911706640138e490bbe17242e28f3b0922222c7b8c26b04f1222e40187b310ba40bc25784451f71205e44588fd0fcd1eee8258850804f1eec2fa8fb3004e205c7c080b5017e415a40bc0271e7617d47d987bb102e0b047d44817902e3abc24e8fc711731d8432b4817802a02dc08c8fbd01c6125c1048fc68fc31d841e440278bbe17cc7e587bb0bea3ecc01387e110b21efc4048f3b04d6411413c47e187de101c01d8eaf016622e23ddd05520b217cc7e585c90b8a40ec40187b311021eec02180451d5e3bdc24c849d09ea3ef47e3881709251eee81d88090f7e216440387bb0fc2416479d804107de3dc42f98fcb0bbe172c2e485c30056049c7cf8ef709ea10240a8843f088206047dc809d0872046c25790579d5e12647de4f9f824e20243df885910061ecc44083ef0be63f2c2ef813702723e7c7e0868509d2135420484f720ad40ee81d8f3aa0b7010c82950599e7601041f7826b0be63f2c2ef9059008a3bdc82d8830a0b33cec020826b1ee217cc7e585df0b961724015905920b721643df880904f141661f7883108163bdc27481391f81415e2e485c3087e110421d8fb89ee33dc4822cf3b008241527b8d0451e76018c7b8826d2061411600e805100ca3ee482290558bea3eca829c11901b9411640487bf10b2200c3d9885d0bfe0fc42f98fcb0bbe17242e38441084e102427b84e909ba3f0281dc04104d640c62ef8278804f10fc013502f894a12bc7dc85ff00b21092433c7bb11b21aaa2dfc6d702fa0cf2013c0271f7a066605f80b7032b3e0475782c31e75009e7ab8195033221643df880910a21ecc43383ef0bbe170c04f8027003611047dc8439094a120c2df82791e7506566a58d4d007600fc01a8eaf1dee39240598194833306642f98fca83330fbc2ef840b106213bc2748ef71f8e3f040cc902f1f71066601385c70046137c0e484dd0b86006c00a8d4b1a9a10e428880fd048a07f40b081991c92111c7ab502f88823d5e2f68fc89e5f219c47688509dcf219c4768802832b006c00a80b10236065404e48b987de20c477b8023002a352c6a68403080e13bc01d80351f8e3abc7248205016205840cac199032a0912418c5e7007e13d4205482589da04ac0a945198dae05f428c4819849e08a42d687f711fa228240bc5310a8a3f041fa86830256135a40ac8070ff323143f047b78a8608a444988f50ff10ace0b386c103261b9c09ac7eb115623a2099c7230aad0396232863500f31bc4380879080ef0fdc22d841080130fdc2308412800f04d409982448007039408180ed00ee01e4075903100060fdc01684148007411401a8033006200b40038005000632bc6558ee701c6037432b81ef03f2080c102801b0046009c05a80b70e6209147a18f591e463d4c31e90551eb63d5c32a85cd0baa190c32088310e9e1e44004830905263cbc7998377205e205c15987b5102a206445c87b30f6e20ec41283b305ea0bc42da83470c49002601a8033195601cc78f82e300120bac7a882a506de0d6428a86d8906319542ea803500663c8c7ac8f430cae1cc47ae90530bc220c27abc0350066170c2e385df0be63d7482b8f1f10633d5c41882931e653d5e2728f551eae141c26e48318dc2001c00186ad2076235c3d987b5102a20c4159839f069d415e01a803300123d447ab844f0a1610ea82ac657006a00cc6558caf0bda19542e686430c8241543a787910dd618d414b84511e3e00247a850558bda0a5c829c6570caa190c32087630efa1eac17182eaa0a3169c33984b890c705c41aa81a28013002400380010c0a0a142128813113e218a207c3f7081d413e47e88c6a09b23b4433504b8f662172824c85d11da22da818c103039e40c482244158bea1052823c85f10d141160178033006a39ec1fb802d1d06103e22d840ea07722dc46a903a910f1eec443504380120004820c5ff084940fe312903d8f6a22e281dc6250b761a8a413c7bb104d217e3da885ea0730fdc207503787ee104a81ac3f70829203e477880ea0670fdc2fb8414a06300b4071486f8f7e21ba40bc823102e001c002800305ea16f4159480d91da2032817c5bb0b72001c002800305ea0acc41288df103140b608787d9914e196e46787d882ef05dc0bd802a8caf196c2e28656a05705e40ba802aa05305bc0b6802aa04f03ac0864225844a087c38b83830e7e20d447e88f0a04b0f341f247c3914e1f0c466867a9f7f08b411a82109f5f3ebc7da84991f7d3ebe24d849d1f5d17460f981fd0489008613980210ba20a42811c22f046e0842810c4ef09c63f12730c441088e398280fc77d0eea06fc1cb501d80ce01ac1224e6b80961052719d01d1c6600bc0198e6a9c67407471980391c4140760188037007a388a80dc25b07c5) (q (ReplayFast.packedGroup 6 0x100a205c3ef081513561fa84d488470fc4211442587e21092214c3f1085113461fa84d089a70fd426945438b3a150a255c5a109551fde42787f6815f213c057484d909e213241cc84f10711fb642787ec8fbb213c3ee4229915608a23f9c8ab0fe521de455887690fb22ac43e48419156225a3edc8ab0fb51fae45587ea80232104008480b9082202a3eac8410fa91f3642087cc9053210441447bd913e1ef23e0c8cf0f81231646788cc911f239444748c391ea23ca449c8f5112521ce47a8872906f23d441b481b91ea206a459c8fd11651f3e47e87ce906b23f441a482b91fa20aa460c8c511b12276462889c907b231441e4833918a20ca44dc8df113521ae46f886a8fa7237c3e9480191da20023d8c8ed0f61220647688808ee724043b948bf92061dca45ac8ff0ee522ce47d87728c7f230c31f48b1918218fa457c8bf0c7d170645885c0900322bc2e047ff916a17023fec8b30b8108a63ff82288ff71ff411447f7900208a23e8c7fb04511f3e3fb8228815f1f4405747c18f9e02ba008c7c100211ef63de80108f731ee400847b18f620042865c04d20690df61e7837c87030f3c1c04383879e0e0a2a0c59d0a8113f62cf84fc89ff167c27f45018b3e1402240c3f3090112161f9848489af0fd426b45ad8b3616b22d4c59b0b5116ae2cd85aaa16309d4858441587ee1052856c5a32159432612d8f0ca12b0f5c84a441387ee104a099c5a3026541f61ea907c9cd70fdc735507f87ae41fa846c3fd2119413e1b1904e8b5f09642d748ef8f4e23ba82ec3fb20b9418e34e9062a05f0fec817483187de20c281dc3fb207521761f8885c842b0fdc10a50c7809601da004c5f10011103e026840e85c70f6c17144b98b4e12e215bc275056d0aee13a82ba857309d415c45538b46154a206c3f7081912561fd8494891f0fec247448d87f6123219dc3d906750cfe1ec833e86830f641a044d987fa13621cdc3d707350e561eb839487270f5c1c9429184e60a4215ec275057913861fe84e089b70ff426d443b87f210ea28ec5a50a39146e2d2851a86730f6419c433d87b20cf217ec27705f90afe13a82be887b0fe421e443987f210e221ac3f9086910de1fc843689230fec248449387f6124a26fc3fd09bd145e2d2851687db0f541f6455b8b46156a2abc5a30aad15562d185548ab3168c2ac50a987f242a2844c3fd21113ff613a8ffc8a33169428c45bf87b216fa819c04d206543160c890c3914a1fa647287e8a18300fc204489191562242416c8e5105942fe0338244a17b42d435450bb837e082a85cc6a9216f102485ac85911b542ce0948adea1630b6405c82baa15f1f8c46d460d8c2a183438450ad839204ca855c06300de11b2854c06f0c2e10f2853c2770e4a1c7c17e440987de1022786c59b0f4e16b2780cf0d09da13a47804f0d9e1a13d47f950a58e4616343b144dd87fa1372851c3ab0aea42727fac4ed1fe942860e480f70489427e3cf85751c5e093c45681e70feb213c3fa509d84b63baa84dc1b90e3a132c2a05099812e425e13181a2a12b1c941ca45b18b3616c2209c047082538de2d285269c6b2294471c8e511c538be2cd824f0aea16b2710ce351c5e077c0f08e209c5f38dc0ed8e2e9c6b38d471481dd1ca9404e16b82b8a0073c5c80184eb20252b7e1f7803f02a2398c20444dd8d3a137250bcadf144e0e7c50b4f75992a37ec2758daa89bb050c26e4eeb8b361e9c2d68f5720493a3e7758e8f03b63dd21cbc3d7072d424e11582350345424611982410345423e842825d046a083a846c13909bd422e2d2852aa113168c2d284d8a10f1854308879085e709c4179508584ba068a56fc3a507562b7a841ca4d15de0e8458d508187fa04e426e507f8e4a0e5a83ec7ab07d941ee1fe84dca0f317fc02c8625010622ec3e5c89f0f9517463c587890ba1413e1ea826507860fb240ed04f103941de07582d487330f5c1cc507587ae1c941cc5007837e08427fec64f017e0af2338c5e30c4919b6338866d0bb910161f78404945711b425a843c92a7254c0648a2a9fdb401c7fe84451fd9401e2238443200d41ce22385e3081141c63bf87750e1d216644f8858a0df08ac11a81aa8fc7227c3f14e6987de12740ee88311116398e42d87e590821f9272ece631cd213a472e506d8cca0f4c07582d2a0d723cc47a88c887cb1e641e6825b075a0f92834c6650cf5419e3cd83e28b5f166c3d185aea0cb038c3d4879090430fe42d385a5087906b64768820835306a411681aca0c7050c270432b87a20caa830c7b510a523be1e688eea0bf00d4203505d816e123a82cc5a502ee00ac0dd8244a0af23f440e50558b3616bc0f2904591461fbe47a87eea08305cc0d544ad8f46166c33184ad0cfa21e6827887881c71c8438f85dc81bf037c00a80e2a07702dc2485031836a150a817c0b709253ee62f68fa98c8a19527cfc59b04b623bc2d78f57909622a645588a891df096c1f344118b460f5c3978790842b01342084213842608ac10a488b89ea04a40a942798bca09e242ec60500c2109a3e3c0810f7f20143dac8ef0f8d009e0138f568333046c06d40278c32009c0cc82a48f6701640c08082833317d40cc44c1824203720ccc0271c923cec135888b0bbe09e43d980271c923ecc22385f3111606647de83f31f96177c40487bf10b2) (ReplayFast.packedGroup 6 0x317c1618c6699eb34541f880a117ea10fc67a845b198133d602c83d707b20bf41358cf520961ec41e8812b025213dc83d8d3099eb1f14066808099e30f641ed8ce38c2e01bc1484cd99a9638243708e0299af00f40c491ae992f173400d829098c719148174c1999b2318c60c8ce3081e33c260cccd719ea325c24e8c1919f70f6c1ea812105d5325e66b8cf519b2318c64b84ef19f60c448dc4c97992e474e02085eb2206102a8e7c80b1ee1337e2ff842099b333648e78cfb09e6337a8e8c545205d46ee22d840ca36b02b431e848499b3336466fccf519af325c1eb83d5236a46cc66f8cd705863064676c76104120f2266ccc97007a473c67d85e91ee2473c67d8cd9192e17a4676803d1012201c3f188c12375473e8da8cdf0eba195a8e6c5f70827117c20951bb82a61aac39891baa37b073c8de51cb8bee39aa8e4c80711821a92530c3d907b60f544c2ca61069226128ddc1cf07ae0f540ef91baa38f1a4435e51bb8792337a66cc68523763362676c12b025233b48e18cd8a38b11842f8c5f10819470e1eb83d92383050c34e82fca37f191432851bd8e620f228ddc3d707b21a0434182fd028633b28dcd1b519bd00260268008a36b325c16091b4a36f2cbc1a48aaea3630f5c1ed91b0a36b335c8d9c3d707b644428cbd1971ee146c605a82b6a35f054440a8278a35b11142ff805907a146ae0a891a9902a3dc28d3d19d0549469622085ff0ce1468e1ed83d505d546862819080a33f182c21d519d8bee466e2318412a333048c04e51978d52230440351958d0a1aa28c9c691211920ae4158842a1bb1e9412b90dc8d2f1a6c34b51918e2e1cfa8c7c0330bd24636041918b8f7e3dc20d8c057006a020c8308404811f03dc07c802a811306f40dd808f011200aa063c0c7036207a28c4c1b307031c5c1c051878f32158c2d651858f4e44a289bc259226d0cb6362816b0659460e0b386c109fd4606176869f063545fe815802b05f20cf2861c349218545f61a481650d860cb28bdc17d0a3945e62b18980a2ef1b0437250c382ca430a8bac1bb041504f60a0813d048945ce25c84bca27f117c89f51718aee15e42b88a4ea1871e7c12a90c2a2df06fc1dd820aa2db0f5c0df8244a2d706fc1cc516984c20d8483e516785120b8a8b2d0b50d4545460b59150a2c718d41525161870620de41b8844a2bf02d48aec647057544ae1df912aa1a7096c869515b837e41fa085c7d9021544b6896810a9f3f166c0b38f9f0b61456602b828691ff093c47f51578e2a1cfa8aac1750671454e2b988f0844b0aa4112501b8f32406a40fc2a920da207c1c151518d8a0caa8a7c797229b092c06487dca2971fdc43f51498fea07a240fc837103d451e3fa873ca28b18948a1d03d10a545060258414a27f011c81c513d8fb2445a89dd02503d244e63f9884aa26f03b40855135a202102282cc0d720b144ce40e867aa26306ec0de802aa25f1a44840512d8cb61fea43dc89310f544ae0df9074a25309642d851278b62449633287c2a2471e6c1d691088d9f1b3c3c8466988e219a425546978d2e1e42890c261200d447e312911da07a201288dc0eb0cca1f7288cc1b3074207a2873c3af21cd445e075810aa22b0a9c836511383661c5c1c151118c8e0ae2887c5f7206d44363cd910ba04a1cfc4618844a213095c06690dc916b22d44478500821b01ec086506ba0d619ea861c5b12186064a883c66521d943f606490fca20b012c81c50ed8f4a43b2881cf712203202c42d50ff80f6043c3ec85b0a1fb03ac154810b20da415c3eb50fb847a068a87cc71d08e2150a87bc24b019203ac33287970fb943d62bd88f29dd709342bd8eeaa1e71cbc2ad48f3849e03242d788f3114e087c32d810aa1e305c419e50ef8092036a86ed02521ba042a876d0e311f341e433d47f58fea23e2875c171067d43a62fa840ca1cf1e6c81250df83821562868c6170875419e0da856f0e2a150a479c24f21a123c63cb90df0b5d0b4e38b88f30cca0aa44639057106a419c16942258e2e1cfc11288f120ae0b4a872c1cb0e5e15623f6c14b03cd19fe3f688988cf319fc3b38678a1c7093487050df9146229c46188c521bd43863d29024a1bf1cfc3b5867aa1bb1f6c42550db84b61e9c86cd02521af212c86ac8a90b61434e3d39024a1a316bc82281e8a19f06cc0f450cd816e0382850c1e9208a16b284dc7230ab141e642688d2a0ef1ec4428507381a20b32835d0550b61419e10f8382a0bf16b482ac8a911a140c64438856a05b41ac39f5027847a06aa80dc5ad0e7e230c4515013802e41ea7cfc7cf114139a681685ae920708a445f47dd821619ec3ee88d29203179c85c48ff8f3215ec2d648fd8bce1c4240cc59b103123ee222907891eb093c82a48f38f2e41a2476c3cd1f3d23962d190a091bf167484d48d9806a41ca467c273202523361e9907691570f34833489f87de417a44bc03f1cd1222e2ce903084f309ac13c4487807e222a178c27105e10f9e1e683e685a70f4c169448387e6121a213c257204d10861f8842087a30fc4213432d87a20cb2143c26d050d0a0e1368282850b09b4142428184da0a0216ac3d305a90b461e982d0879f0fcc241432987a20ca21bfc3cf06fd0bd613882f4909f0f3480d43e3879a0f8a1f0c3cd07c10f7e1e683de880f0fbc203440387de))) (q (q (ReplayFast.packedGroup 6 0xf5c1ec91c305fa1a4c6fc4c01825204ac64f91c319752f9e830840894c300d420490610101207601a885b10a61f3481e8083069219c2023c2b9192e0ada010c0470042018e03185e50bc632aa031cda10bd6332a010c047183200840318da1103a0a4c60c481d9aa201046788dc30efa1e2c7b8880910b20a546008059088647bc2048407191e207438483111af646cc1608d1c903b0f5c1ea881d1c1e47d470d84e91be6470c18a8761040e0f2240ec49d19f63152031c77d0f16018c1b487090d6e195a158c5cd0ca102be223867080c730640238021015e0ac41f780411ee2200c404880520961f2c42c903d00c6236427a84ef09d20a4c22380410d3e33c41ec83db103a17e42ff829118f236f46d8801300a200748c791c303020c541038160903b111c34f86710dc233646a1805923e60f440c084f70a55018e01083d907b6018c34f8cf117ce47ac14991f085633064023881d05623dc240ec805207a306467880471b0a17fc1ec83db103a18942228be100c7018c09a8290919b0c742018314903b47b460c40af9832011c67891e11832011c01080af117a202c7b88041007a369c63991b306221ef668382c11ab502be0578c19008e00846d385f308421d746ad86550c8e1c6e1608d06884317cc38d42b18066478a057cc19008e008467880411ee2202442c8409015e371c8d98d0b056231e418882c11ac10ac62f984eb09e236c46de8691056102be60c8047004201047b8880910b2101c204880320960fbc13583d907b617fc8f58623015e051427584f108420d0c14c87bd00a201641488c0717f6170c2e6875b0ca11ef63ce842507a2198c360917711d2224443e84ff044605a425584750f7910863ce8c19047e08c41ec83db026a0a440288063084a0f440d186630d8219ec46588c7111e415c27f9183044605ac16a8982826b170c2e68654815f3064023802123d617fc0208f711012216420387cb1006412c05782950269100e1eb83d906f304dc17e4135980e47d45fd849d19f62f1a057c79d00b247cc040842507a206041288663015e04d41a58a60826b059c8bb80c5826a0642057d069103a2332010ccf107b20f546558ccb19620fbc22080af08060084432904b0f9a21441bc8c5f018a334418791f51946331c14a8bd1006a236444f8571234a47cc1a4834b1559031667884211961008665580af1996100c6788cb10882008462f803f06f2216c3f287cd2086331c27880c519a2108621091de818b331c62f83d707b20f6c2f991f7052217342e786510eba329c0ef80c502a547de62f8cf11962018c5e891f30312477e1498ca2a08732ac05791f7195602bc665840319e232c422085ff0842328c14c8bd100b20f4427b8cc106ce14aa010ccab015e332c2018cf1196200846639043194647d42108cd0a08733c46588cab199611042ff829917a201641e884f71982067c295402199e232c422091df00423344277840910ae23042108ca306020c2c64f8ca70d0a1cdc35544218dc24692010d1df19e232c422085ff07b20f5418780211946216c3e6829517a2016421291a50c4647cc04086e30cc60d241a5818b01da2a9c24e87dc880733c46588ccb088222dc45d904b10b20de462f8421198e008466884ef0812100c01d9043092e304c2528cb523cb191481d402199e232c41ec83db004209cc2f991df0812101c2718497093a32ec65a8c130d2204e432280b700921774015805123c9477e01a91de884333c46588ccb088222ec42c837918be22dc21091f799a247d62f991f48843412c6788cb1088217fc1f7878504720f641ed842111b210242018bd1000200ec821806305320f446098291194613dc2e791e50dc2420465a855b08e22e52210d04b07de13a465d8cc1238604e464f82710d0a20042108407113e00b401d8bd1182611ce0ce820502c110866788cb107b20f6c8fb82910b9e420484684f70a8a10842398cb4a3ef18dc028801b084a12942398491196947d63ad871b8d7a18fe2ea865886f300fc20484eb09ea13c465d8cd1198e1a442f982b18eb61af2062c12702520bf464f40af86d21b6c6788cb119961df43c58ca30e121ac48ef84410bfe0fbc01a805911f646940c488b71176317c82581ad0f9621641848311084a0f440408407193e329c07684f704e2420465d868b0262200417a87b10cce0ac423f871b06f20314057863ea16713d485951eb808247ac7b851f380b2020a8f8cc070dc22f628f7c03d031246328f6c6e1052634f28f5c805207a469289ad1351ee147a602c8189010547868f08d85088a478a8f0ccf10882111c8f051e7816a0afa8f2c5cd0bf240ec2528424a3c70a545f051e1852a2f9a8efc29517a1477642d880b04f1476e44888be808f17d402351d9806609e25fac013206d011e0238c1923762fd2701c63d079d2fd614a8bf4808f011c60c877d07b21e2c1ea80732376103422e8e0321963214149870f1a9606244d48993068e272a8ebc9cb235f46bc55c51d5802e40d286ad0d5105d46e62998a36a35f0d141a48b06a23f0a4400990349c0708fc11890cb0349011e0238c189b6f179488f82789a631efc041492f8b4203d4114492d925a0d1c4974cf5825246ba023ccf107ae0f641ed9035081a004c00a8017005a0134023804b052217342e785f9057e116c6248db719ea) (ReplayFast.packedGroup 6 0x216413e8bdd053e0c4a13ed1b11a0a0fbc010826d00ae1ec404f80ad1aca1914248827d0812110c2578d6084fb13ac2788d6b23a235da077c40301de074616091b3183d03be201809d01de46c438d40ef86260c6c07782c1098103be07781d10d25075e2f991be83a30b0427884eb2362344468c8d150be61a443ad86ff0d7903be2f580410d260b047b8812907de008413683cb07b20f6c1ea880310121f8c42c81530816075c0e881df0f7a0e845558a71064a0bbc13f827d10021ec431b847901de19fc3e08bb70ff51ef6010826d07ae0f2c1ec83db07aa2a7c5368ad9064a09f43d880ef06d22bbc3d0881915d51a4e8d882c118cd17064048859081513068d88cfe88b32134475405b85ea20a43ff401184da029402d8010880733ec609409d87ae0f6404e8c130806334434982fd002e008c2604403813a304c20191b11935100e04e91c319761a0c22c8c13195613a4360840318be0f5c1ec82fd002e049c011803f0b82318c29884d711121f943de45c1997613a434188db0d521b6c01f83ef004209b465a863d1762215c2e084090bf2180421f854319952ec601f87f90f79236e01f84e911b61f8c3dec153039e0382360c5d50b8e19522dbc189088e2b7a22cc09d08b2179c6554459813a470c1eb83d91956334434982fd0612049c65d8c5f09d600fc2f185df0b6a16dc010826d07ae0f6434982fd003a0c1c6538ccb182646c464d86c10fbe220426a84d709ee14c46318cb5015a1ec402b806117a232c4305845908751b060a981df19821b04663409d813a17ac2f48c311b4e0c1c8d887bc813b02748d148dd80460372159c0411ee10a0600d80dc8453008c00b80dc813b0a0404e812118190276010822902060acc020809d23863dc440488070fc61f2c460888b11ba2ec45dd84eb02322fc25ddc0210082040c7b888090f96222c3f180410232470c1eb83d917e2301c095869302a6355417e4bb1a38613d408c8bf102561a0c0a886a907b20f54474c34906962aaa46ec0210082040c7b888090f96222c62a82a3178d08a61598041050202748e181211762310c6068c2704520c0c62d46c18eb61bec35e45438bda18d2159c281013a470c5dd8c311b1e31cc01e91a318da2374114cf710d0613b409583f5004209b41e588031012201c44087e31182135426b882502a21aa435586c102ce1c542b781b504921e5437382b311d2015c42082290f62029c2a148dd820600f461888dd004131b6081803d0042369c1818d3d11bb3dc440487cb111604645f0488b80ae062403e4281813a100c2ea8305050230c46ad867f0e350a06020828108e7473c46e42818082100c2e386810b9e0c248e1828118aa310c62d84e90d523dc436d880910b231b42044281880604dc18491c3050211cc640888a93070d1c1a5898299031a043558bcd8e6218fe2e3863e91170a8c70d467f87ae0f6c8f34473809219fc6fc84e31c1211cc70a467f809213a42778de708e637b2140c4030b8e175434081370612470c140867f0d4a1cc432c467f804219fc5e6805700823dc440487cb009237e42718e15040a05840c0807d0106040c21f84c68cff01047b8880910b2102421f86038242131a140c6db00820f6418084030b8e173c18491c300420f547b88803101220343e588591116180c63c8c6d081219fc5e680570102020c128834906960a040758aaf0f3a1f7263cc02104f60a92636c43f0c69222e0208f71101221643e58803101a0c0420185c70b9e222c21f86db004209ec8b1488b826e0c248e18021081219fc4458bcd1833015c0414bcd97e213a4603488b809200840c0834902c20a1c102805717f6138c5f8467f8602470c1768c1909d2351a04ed1c31a86010404e830908061a041808279100e230467d8c4318b6309c23bc4e903331b84354409d9a86470c1eb83d903323204606809d09d2324c34982fd002e008c181847720a62f3223bc0210c3209ec03982a4813b01041f7809d179a477446c409d87ae0f64021809d19261a4c17e802320a502768e18c810d06010c02082791012201c42c88c108121aa421f84410dc231e46428c6d023601940d0809c8333350c02083ef004218048e1826d07ae0f6413c88031012201c3f188591182066427a883111b2102421f8441191e11dc5f88db11bce010c08d8065013a06040d081511a8e049c37082fd0d021aa223bc88102561a0c41281511002135426b86a90d5609240b384770e2a15b444586e10cfe064a647c881004209b46218bc7186e04ac34180651002135426b84f708ee10dc2578c3c8333010413c880910b21f8c1f791c307ae0f640cc8c4318b604ac275869311b210240a882fd178e10fc0c08017003a46620ccc04104f2202442c87e3191e46c41f791c307ae0f646888d21025613ac349815311b20bf40e78bd7002e008c0cc4c8f8082008413c91c31aa2323c6fc801700460c0c6a3905317e2015c22391ee9aab073c06d4d5190121f8c010860107ae0f6409584eb02a6073c6a882fd01b7005c011812101b53546340869307de008413688031102200426b863d0a62318c6f04d4399f630c2692c533090933c608191a299b330c41618d06993f327c01a802f1861327e5f0803b178d30666aa83091a492bf67b89101080d008660c829700412a96552834915f9325e2ea82be991f)) (q (ReplayFast.packedGroup 6 0xc2c69c8e1f1922333c094868509e617a401e8151136342bc35548f58ef61e2447a87090fa523d670985a311ea268460689b113d615ec4f649b18aca15bc4f949a18b4a268247ace130f061dec2d282330476270c6bf83ed041e0c241cb88f513431adc33e48f58b4623d44d889a1074627b24e1c5a3078e23d44f589ed135f15cc4ed48f591ea27cc49ac56913b923d62b188ed8abe278a3e9c5a50cfb14ac703407f8b4a168c33e807f1c261f4c5d1856716c91f4e70985a50b4615c42af8b62895b115c639407f8cfa01fc25689c28dd317d486544ad8dd2369425685a302b61642374c241046644fc848840f035519f64f285a30b4a2e2c2d38b7908e22d5a256c67d192106960208cce812f081406f407f8b4e130c49a8b13068616942d185a700fe2d8c5d187a3097a381c0cf845b0a4a32446d28b8b174e15c427a86e91c6a16a203fc5a50b4e01fc5c189e916c901fe0818935048208cc2d384bd087e025c60284ad19220694018845b089e36946e2805900fe1f143e6904b10b60f442d984090cfb13d42758e1f1ac237da256cb130f4616942d185a7095a41746ef87d308e219f42af8b568cfb169c2d1905d1bbe1f4c23880c3028a169470982050cfa28d23e9c0c3028a16942d38b510ac2384c1028a430cfb06d447a44ad926a169c25e8097180a10fc58987a302060d0c2d28c59095a2d442b088ed06da2c32256c7a30b4a08cc11d86630cfa234446988a9109a12b42d691870aba15842b28b69135e28d41e28210895b1e8c331867d11a221f40178219049e12b4255805908e2028c03f80d30f931f4c3e44b138b4a168c2d38b8516ce2e944f4c47113cb33b46ef49d1a0aa19f24d7c5a50b4623bc58f855f162524d666785a513ce169c4e8834313d2198c3d1867d11a2234c3ed884d11de26bc1f482e91afe24d416391369387169c2d289d10b46279467689c308e2377a640c437086a004c2e19036917b22f46264c7182721382636c5a50b46355245ecd0718b233fc64085e318da22f46938408917b316464085e31a4a422c36d8c711a2222f2692cd25182d358634890889a4b16947b888090f963494608831309d613746234c6d99fe32042f185a5046608ec2d18c171ee220244028859207a101c63886db19da14ac636819f18a6356e10585909aab04e426d4d518b4a42e436d852a85df1a14094840910a2216c42b81ad0fca0bba6a3c3fd20c534f63b08d29840e164a67fccff1a0e32042f184071a4f216c688c80b1ee2305a61dcd11187534962d285a7030206745e591f3010630ec02b8d11a1523072683c041182d33fe6768c6d190a314a676c5a30b4e323e322848c990b168c3b0858e990316942d3843f088e11045e58c3b18e7019421b4c718bc616942d391a5187642a460e86010c4a10fc223843700ca2f2a636c497093a3102621c72f03960e6261bc79b0e2a442a344c6890e2e0bd2618c06f21a1307e1de907e981b25e48bc897a980f450c3114bf1827a41ea5f0c06105092eee051849b1a492ede2de84d695df13242ae8aee97631c8c2a94aef8aa614cc24d8b58953f14cc5ac48dd8c8e196246dc6470ca922ae16b915c9113191424848298c9e124a40cc1810a552046408882705e90abe15782f48fff163c0e085968ff7163c2cb87f18382156a3f0c52f0d9614a23e0c60100ae0a123dec5ff088a0164212471b8c024562349c5ff088a189233fc3690a5d130605e80bf07310dee36b917a864f17142e184af0872006c2484325807200cc71542f1a062102a157c2af1ee107460e8831118590bbe46082b385ea121c1d486aa850717ac159420987ae0f5467640ef8806027407782831a5230c4639803d0252365410482ef1b4e0bc44018f7100c61bec3ae842085e3008440681ad05e616ec340868b050e363c02b806117c2361402181190a06237483d42ef8bd21a147b882f3055f06b4401420988060abc618809d1a5200841908d3d05e213cc6cd820909e6366c1eb83d50fc10abe04e8d29025230c401082ef064234f4157868505e10abe15782f1861a369a157c03d0bd20aba177d1b105de341a141c0ef0806027401080410bd633ec6118c0d02520a0c60f82f1184e0c847b88803101a06b417985bb0d021a2c1438c4300a2015c0308bc7186e31241eb83db08ae140c21d907b0b9a008c15f42f185e213d419242f185e20c961868c5a85e3027461181290bd6010434282af86f63dc2141c1290bd601041f7839d004209b41ed83d505060bc4613830d18b61a14192860119ea3dc44018809100e06b440087e310b2230417a815308161aac15782490b060c9c53842f180420c8417742ad8f9e210a141c1290bd6010427584f109ea310c6278c4918b61a44141830d184d0a0e01083211ee2200c40681ad209a0bcc17885bd0b760a0c14382ad00a2015c0308bc7186e115c281843709b212942988545090630f223cc24d22750f2e09080de86f70f5c1ea8809100e1f8c4608153237a1aaa193c2f305ea0c841bd81e9227222aa192c5eb008200847b886850252200c4048807035a1f8c42c88c105e60bd4243815108161aac3548321064e0dec12485830f2a07a437388e30fe10bbe1eb83d907b62a7c1548a6484ff46a40a9427d82621a2c26b40ef880602740778d5b185a31c402085eb1a4e04a47b888031012) (ReplayFast.packedGroup 6 0x1d7432940a58b461d6c2ca409f8f92020202ec05d1c0d01fe8e582330476168c8198d5a80bb017444a8da480bb069c6b08df700ba138c47a8e1280bb01fc0d2805c80ff17ac667405d834e35846fb805d025604c464883091a710176703886703a61024428841b08ae37140d385a51ac237dc1fa85a30b4e01745bd8923171603c420e87b100fe02a4055867c80ff168c2d28b8b00fe059c2d38b7b04aa2f142cc87f710fe3e7c3b384ab08ea2d6202ece0710ce102442884571b8a069c6b08df700ba027c29e89e4813f01fc0e9841b04aa069c2d281810a561bfc6a98d611bee2f142cc809f0a6612a42d58467114230140c287ce813f01fc12a88812096069c6b08df707ea2f142cc8ddf12f2347c13780f1013e13542dd83d1014a1a1c02f87b6814b069c2d285630d6e2e3a04fc3f5099a027a02ece0703a601fc0d385a5030214ac37f8d5300ba32440c48467180901760d38d611bee169c2d28b79099a01fc0b389211c0e219c0e9840910a2106c22b8dc504aa0fd45e285990b460514052805d00b2107c0c788010fce18dc3e7853d091a377a052c14500fe169c2d28b7902ce2484703886703a61024428841b04aa069c6b08df707ea2f142cc87b1036e22640c787e70f9e029c052867d8cfa377a44cc5a70b4a2de403f825510ce2f1453080e71f3e1e8c5bf447d80c218142124457889e074a20dc1a70b4a01fc0c0852b0dfe35846fb83f50b46169c5c88b8d16fa249426784cd013e371485484570549027e2d185a7083a106c3d88801013e11f431b84951bbd074e03f81810b4a074a433c07f0302169421f81d38a52381a0d3c5a50b46387c0e988991b4a33b42f38ddf092e12647098c5910ce16442c781cf040a1cc4648803f11da37dc1fe9063211234e434081a691db1a0c4d8882483a7074c6d288999c0e225603f81810d1120e62d3845b0fa7048425f47b9910e1ee2344c5a50d111f462d285a309b6422400e85cf10411a2622d852883a7387c43381a503a519f64bc8d1e83a701fc0c087d31c3e074c34185e7217a102a0e9c1d31c3e179c2058857118221440d6885b00fe2f142d285990b4637dc1fe90631a7226bc008c6850fca179c1f7848702521aac3548249036a1a2417a82f30ade15041d48165112a226441688390fee45f4008911283a7387c2f3840b10ae230442d87e510a206b41f7807f178a16942d188ed1bee0ff48318d3904e21a1433e8e1318da324424381290d5209240e982f30fa215ec35547d18b4a16642d185a717462e1c0b5918301e2223c3e8467d9c3e215c460885b0fca179c33e87310b4a168c1fe90631a7231b42c98c91039e121a33ece1f0b4a168c1fe90631a721a1403f81810d461b6c33e48ed9c3e179c205885111021a0c26b812b192201fc13e8d3903021dec3c48e0721160c04384486789ea13a44768c9088e3424437f845b1c6d11360268076856316942d3844c82ab219c42b414f8b860ac203fc14f18b216942d181551bee0ff48318c6d09b642246b08d391922005c093801d0b9e1a042e38e1f104237140d38e1309e633b46ef807f0b4e40d46d285e7092e2b7c20c8b4e834f168c8a081a70b1e16446d28731039e179c35590af090d05560a78c590b4628d470f868308e2384c8a0858f0b22369439881cf040a179c2748c91007e26c40aa4471946a387c6768ddf0b4614cc2728e0713d217d42384a3591ea384c70385f319da377c29989e909ce138c64890331b4927a60a78c5919da377c2d190c708e32d6424b8da4829f33b46ef8471048216943c485a30b4e053c47a8e13093627a46d2803b1ac237dc2998a3509c63244703819f033a354c6028b0d088637148548cf9067e0c2456083211a712c366b08df7080a2144440830904fa34e2226c065089a10da4f4c8f50be633b44f48dde946b030c119823b0b4605140ee820d0a66139c52349e99c26126c06185a5046608ec2d190352066005c648820d09b607748dc8df691eb1d6c47a414f9c3e053c70989d718da37dc3748da509d233b46ef8ccf0bd200e44f489f38932102a4f4c5e918da37dc34185a310ae230435582c70e6234a46bf49d78186225e119823b0b461644642820a834f16942d184f509da36946fb8415002e136a0a7c14f006e069c648414f9c3e053c0d3cced1c3e31b46fb84e51bbe1e0c577414f9922053c6d285f5034d053e27981dd19da377c24d8897106234e442d89c30fca37dc095814e834f11c4120823306ce069c8cd9090935f31b4648448f8b4a168c2d3848f091a008c2ea84e092f3168c2d380bf0c9e12524bac75f0b2524d62d1859089f713ec27c84a9094e240a476cc6d1bed11c6238873111da23d62d1858e81e7168c2d3848f091a00542e2903481e303c407987b088e311c447685a311ea27b43ad8e1f1c0e103c6d28c6d13b613a46fb48f599da377c238807f0b4e31b449a84cb1bed11c62d185a719da377c47a89ed13ae11c44e648f5992233b46ef88ed0b46169c3ad87611c3e23d48a08da509ea276c49ac9c108e2273a47acd7f192208cc11d85a30b4e316410581db12e625e4238897491db23b470985a311ea384c2d1893513d523d62b189ae91db384c2d188f513da23b44f947d38db61f4a4e1c5a50b46351a4d0c49d081523d647a8e130f061dec4e189a10ec5270e39882ff0eba)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec106805f192a323463b84ef0936168c5ac405f815613bc2f0803b1342215c460885120960fcc5d985a50b32168c299853919060ff48318c6b04e21a148ca86dd0dbe200431c847b117e224408384fd09fe110402f8424820f16942d38b830aca290a055c5a50b4e18042ff8c65215231ea03bcc89093616942d185a700ee320c299845b015631ec5b18b5308322cd2055c5a50b4e320203bc5a50b46422426d85c7002e01da007c77b0b4a1e2471b84710a51003605580f1001a003c63684751c1a1e0c6f584e515dd027e0cf908a801f11d46ea400d815603c402e84cd18da003c1f785e300761274006809f1b9e3794271868308162144069880104d632e2069c5a50b4e18042ff8ceb215236ba04fc49d007601742f183ef18da16942cc85a7014604bc5e08dfb025a13bc22388d9013e214442d88532096203482687cd0faa40f424283cf020e14e40698db5215233bc30080570e360a140d886250c461b0c33281650dbe14d2069c5ff00b2129c069412f893a00ec2718bbb1e5e102a096c05d0bc631b42d28dfb17e613bc0ce84ad081636d4429903d08ce14b402ac6db2349003605580f1099a003c24e803b00ba178c63685b9001a373c6fd80a30c7218ec277840b10ae230402a8bf318da37ec2de816880ab127401d85e309de102c429903d10b61f34428904b18da2f042cc85a7088e015408184c5089e36d402c80d387a2189404186dd0dbe476c8c14055893a13bc04f803b0bc6102c42d87d5020e111c429903d1782166406981d5015e298436e86df00aa240a04fc4470bc6014c255400d8b7a02ac07884cd001e127401d805d0bc61664271840b10a2216c82588810faa027c5df8de50b2a2fbc223853709ae0034005812d025e17f4333810703b212ae0828a6083b3452c2554107893a00ec0ec810701a517f62d185a70f7a19f459d4537888e2efc24e803b0bc6138c2058853207a2144406904b0b7216942cc85a70e3214dc2fe87bd1b5e42a467580570e360a140d8862514c2188c361866502ca1b7c0828107120517f65df849d09c616642fe8b5a8cfb113c6d745fd8cce1c6424e803b0bc6138c2058857118216f42b186a30dba1b7c45988bf114217f410c85b08b2b03c404f8de501561334007805d0b7a16522fec87d095512b62d285a70959165624e803b0bc6138c2058857118205a204fc0ab01e21334007849d007601742f184e30816027c66a826d90b6202c01d8278813f03c405584cd001e138c24e803b00ba027c2f191dd0815027e2de80f10156133400784e3093a00ec02e85e30816215c460809f02d31aa40ce85a50db6119c296409f81e202ac266800f09c6017429985a3013e2f4c2238b3e813f03c405584cd001e138c24e803b00ba178c20588511102214c81e85b9087e189402e86df0dba16f45da809f17a5003e636805d0b4a36346d58d930bc21a0c272826d0db61b846a0819f0a5a119c29d800f02d232ba007c53307e62eec436886f110e1ff400784d68a7716942d386010bfe13ee67390a91b1105a62cc8bb90c72017436e86df0c761dcc46285b9007210fc27286830bc22f9404f8883207a19ec311409f8c72166431d88bf112222a421f85330936028c2d185a709a2135c0058169025e140404f85b109f62e1a04fc1d9020e027c069426d9b5631b46c984e50d0601742f08bb90b3209b4657826b0a7616e4354903f11ad14ee27285330d0617841f98bbb10da21bc46088870ffa1a8c26884d70bf617f42ff87330e6a05a445a426d9b5631b46c984e50a660174051877b0f1210fc29d87090b2a36242228be50532339c1368061060234ac29e8039195d16566368d93014616942d390a9086e339c028806504da2f94017853d060234aa29ec3f3030a04c43dc44cd899a366229dc5a3172914d629d85391205133607880ab00ba178c01d84cd1342216c4058279198913565fc80590882178c2d384bf02062982267c5a50b4e33cc8548dba899b13bc70644a98b4a169c67e90a91b9502ae07880aa883f048c26242b197fe0ac46e040ab815600e466440ab9c3231b46f8868300ba17846ed80a3083e1ba46cf84e9093216942d185a716ae2d645a7840b099e11ec055885088eb1dec3c4845b0d1238dc238c19f0e11107e1358cc8834f16942d386010bfe33dc8548dc081e301740d3903301e2107a20ec75d1af102ae82683f3079e1ec44008051083a02aa20fccc905860b1c68d80a91af103c6078878308e211d420f41a58b4615ac0d2441f9ac2107a23ac4e315dd11c624d8d6101861e0c119823b0b46364c2998aef16d615cc2ba8b6d146e1d7410844578b4a06742338528883f17cc65f82c7058635bc689841b8eba23720e9c7a320d503c66b08dcf1bb636342f1803b09c62684428888101e209f41848d2e81e3376c6b08dcf09c600ec2f189a110a20fd42d285a70a6a074c5c68b7d124a133426780f11baa106c6d785ff083a20043d88667014212ac43e88b0883716942d3844f086e2d04032844717dd074e6ed80c3046608ec2b1856503a6293c188821083a71d746b482c71971069e6b080c3046608ec2d18c8d18fe08346418533034e291c2718c77191206de8ce84710d11069e63f8c8d1ac2320c299849b0f062bbc2d181a58aea2daa0c2c53304f902ae2fc88211b8102a632380a78be6) (ReplayFast.packedGroup 6 0x12a415686a8898b02ac2d284090c4a339c36d844b0a590c8e19186de895b16942d18127025613840a8432388a611d2156c5a50b461a0c342815120c6034a142c03d1ee1066688e8f7081a716942d380d2825f05140db40ab8bfe18042fc84cf025e14ec0cc8ce9052602aa0ccc5a50b4e112c21a412f8bfe1804191812f09ea13ac0cc84a8825f0c8c01f85b3015617fc30084cf050a12a437f812f0812216c40584c4825f17fc30084cf0156111c09786dc850b0c8c01f82850b660ab2191c5ff0c02133c05585b30c32017c1428c6d0b2a01040a884a909d20ab689a85b30b7618748cb41999ac20542055c5ff0c0202ac26740e9840a1642069cd2d2152336a055c6010bfe18ec2d980e9138602ac36e80d3028a42440a881990d1214ea0ccc12b09d616da0a8c5a50b4e33bc8548db481a7034c07486190612017a069c6010bfe18ec05586dd01d2270c2d985f90c3212a40a8800d00be18e414280d3006606047b88809100e1f2c46091410e32066429d84e91b6905463bd87890c321c2405581318b4a0514848852a8157054407489c30bfe12b46da813101560c8c15685b30b4a18641a7853b0e36202442c8409087e14a238dc2ad0b6613167b88284897f1694294415181d2270c2ff84ad1b6a04c40558323055a04ac2d985a70c3206040a887f910ae0d3c29d8409087e025425f41998b6616ec0cc434f88c61dec3c4919d0e1238da191c5ff0c0213ac276853b233a12a2098c19d01a503a609880ab01d20ab601e828481d30a1409880ab0c0217fc31d85b30bf216942d38f7110121f2c07490a9095a2f540c4871881d318042ff863b0b663dc4402903d100e20cc40487cb0fc6200c0d68131098a02ac2dd85a50b322ef4696812905ea0bcc191871b0dba06240a6908b0a5206cc36d843f0c520d3c04391ef0f4a0e8412680e9055a409238dc6010bfe1b7e14a8ce8898b02ac3c485ff0ef618640c09091095a34b404d828519ea38dc3848d61233a36d4275853a826309043c4833d0c0217fc2d985bb0bf218640a28c6d001a0a1431c80d30302067436e80331ee2200c40481ad0f961c646968db502620bd438d84c5088e1b7a262c5a7010e040c262471b8c0217fc2fc8619028a0a140c0819d0dba00cc38c8ce9001a18e421f8083010e0144081829105ae34341bb8d630406037a38cc5a50b4e10d4410843f00a2020a36ec5a50b4e2fac8548bd481a718640a282850b4a1b74294843f01a51b7e41c853a8dbb18643bd85a50f1219f6384852a8c7716942d38d452152337202dc26b00b6200400287108c7316942d38c3a8bfb20343e245b9808244d2142c5a50b4e0a1229ac00d0a6a14e629b85388b2b1bfc04f44758b4a169c639411b8f9a2192069c05f001a034c29b847481a7046c36d800d00ba168c45e8c6301a5069e2718497153d034e02085e51ee220244028859207a101c31280d311ea125c0d3411b80ba179402f8c6d001a16942d1811b008222f42dc8f7118c6202442c8407081223d42ca84e31c02113c293411b8236017c02e90330bca31b429d8d9319ce17f46a083091a561a2c098832105e6208c413880f100e0a1c0008f708bfb027c6cc45bd8066015c8c6411b8b4e169485485b900be003408d85351869046e8198d8900ba3664845819d17ca00cc2f285a71ee220243e584c31b32046c84587b317c916e602e85e500be31b400685a3008222f47b88c6310121f2c42c8407081223d42ca84e31b8238048458181033a47cc5ff45959be2125c6e74539917a30d229ad03300bf003402e8c1118c2179402f8535228231dc02091030a7114de2d385368a73168c6318c7f080e125c47a8c8c80bf10fc02f910518ed14d664a800d1822017463085e50a7231dc02085350b8e44d42749089190514d66308041192a14d42d18c6318fe17942d28595080e102424b84e9191a320c64283fd20c60c6a2cac5a318c631fc1f985e504d602ac42888010c7a236c6344539801a304441c8c888a6f048426145358b4a168c34186851906351c63544fd840a24d2266c5a70fa512ae12c8e6888eb40cc61a447182621a2c02d400d99da003221bd1430ce1017e02f844118f505a6175829305c502be223889e80ef111c40e400d80ee003437480af007210da057c5a31a7a11d40578c6d197e0174374847119520b1464e84ab02d2335442b84e90d06230435486db0dc2331404f8ca48957191c23bc75b03ab17cc32940af91ea0b1c23a805d0dd211c463685a302d202bc69e8d82815f215c460805d03aa0c2c429903d0b4a169c23b91a51ac642a46708601015e2f7c2568d7488ef1b6c04f8d7483ab0174374847118da11dc6b781d51a7511de2d18d3c88eb1ba42d18caf058e34f46af44718bca178c6574437807632ba0d8c647057905a602e81b102d2373c2748de482d31dec2d28789093205a420387070e1210fc0cf85288363169c4f984090362106621f841e850b18042ff81d9993242a465941d58d0611da0b4c499080e05a421f8e368363373c6c68bef1bca0fd427488d88343096c3d383e71eae43220b4cd991baa38346f584e913e504be2d2812d88ce0684296407f8b4601fc3af858e820f169c25e40f197ea10da03bc9d70019017e2d285a7087e111c21b8065179d003602e80f1001a323463f8077192a323463b80c30466)) (q (ReplayFast.packedGroup 6 0xfd4238453b84e214f227dcd6117e113e612890fe855b138c15642d3874e0b4a1e8c60707a109fe12c827e89c300ec4f9407f8bc601fa26ac03b1341133e1e9892e81eb03d433441b9837243e2266c3b121e9112e2f5844a86ef05e41bb44c58756438a0d2c57f03490c960208324895b0ea48c44495878245a223fc24d21cd11ee1f788d888af1e9c427444d8f56413a225c041080d02be2f180ae8833151424944158c0e18243c8432b8d860caa1fec1c10aad0fc611a822d04190f4632085ed0bb901a6034824486ef0a3419f434f89de13d478a43238b4e03ec12242ad892e14cc0c2858b1136221214cc66b0bb909fe075810b0b5d07a63cb867a83bf02f42a58492836f02d415e41878f521c1a0c1c26107d904be12781e8825b093488c4127868e0d144f840f18f3e45da052c68505e501fe22090c080ab08cc11d85a30c32029402a8d6101e231346f5800d028a01fc1068e0103ba049c6768dd4824f14cc24d8a3681e7158c4e640f1a396015606984170c320294078800d00aa03cc14a846c81e7133462640f181e20a5402a40f181e6029406984170c3211b407880a509aa034a079cd99014b186429a80f3014a32bc2f28d611b2603c40958537186a0b1c6af875d024e00f413f41278b46073c0ee85931b3d03ce09785f70c32113402f40a5824e03cc05286190a6a034c22085e301e200fc095840910b61f944058f71195204b460b4127824e029430c81b70306077c07980a501a611042f180f1007e04ac204885b0fca202c7b8818702a5077e22b805e836f186429a803501a611042f180f117ce47a20c1c0d30882178c30c8bcb17a6003401b8182830f168c0e78975182e07746644127814a049c0c38c2b058e34ec16180a91a05061e093804101a611042f186190b2a017c0c1c0f12269049e0528c17024e3292096c1db02a5049e06984410156178c30c800d006e03c42048853207a1894311879d10b61f344288881209603cc095869f0b322ed40968bd300b21ef48f983d114c2198c0c1818709f245dc07688e111d61fdc459853f0d0e135a079c0a51ac2311c30c800d006e034c22085e301e2102442d880b006e03ca052c0d30882178c6b080a5024e03c401f840910b6202c079cf71197d029606984410bc6168c09380f1007e04ac204885110b622043f2880b02a63dc40e78c63014a03ca093c6190a6903ce65c8cc901e606141838ca081e733240ef8ca880ab186402a800d00be30746368cef01e614d467e84e92282339a079ccf30c32015402f800d183a32646368cef0bca034c0db8cfd024e1a0c0c0914119ce11040798d50836f32642f280d3036e339c22080f3226906de30c805519e6017c2ca91a6824f33cc30c805500be32642f2826b01a60fc40558cfd024e337437091eb19ce0d3c152412798da33bc67e86830f06169411d85a30b4e0d0c0cf89d92116276c4e786db06160c041ab86a919c2336c1cb899711aa267c19688010e3a0ddc416847b0cce22ba02ac0f101a606dc673844101e6178c2048853207a049c6798adf0302015484541d98a662edc5dd41b7828a33cc0db8cf30ef616943c486190d12116c29383730e11052600b9036824f16942d1812b025233bc6a38cda81e7010464c40f1824e35840a480f101a607640798d9309ce23d46cf40f39ac200f42f285a509d611046f58bf301e63dc437f88090a561f2c3d941d9824e35840a485e501a6169414c84eb1bd647ac36d81d88533052401e85e501e236647b882ad0db60a62156c805207a179405585a70832189214cc5a503b314ac04d8526825b169437f812c824f052401e80f1028a034c05585a50b46169c1568ce71b5613b46c983fd20c6136c844812700461a042ea84951b1a07645f2829906310ab60a4803d0bca03c40a280d3015616942d185a709ea3dd470684db2112049c01186810baa12546f291eb0db614ac29381d90136302a0ecc5e504d60fc402c8f711006412c3d8880108fe1ef20a4c0f1029232bc27a8cd4829305246b08cbe81e735240a28bf3212203ca0a4c0f109d632ba079d08b03121b6c47d40f18bea104c06985a50b4639ac07891d509b503c60a280f117e613b460581b717f103c60a28e3301e603c465f84ed19aa06dc66240f180b211141f885e501e2462c8f940f18bca09ac055818102923dc440188050f6240f431286db211637540518c4c81d31dec2d28789212219f2069c0d30b4a169c0ec40d38c32034c02f80e918da0542074c3f501a603a430c805f06461b74156880910b2236437480f0855b0c8c8ec86dc81e316942d384fa81d31864006863900be16942d185a718da054407890a9055a362427180e91b810ab630c800d0c72017c63681510b4e169407890a9206612a427491411b1103c630c805f18da054467480f1095213a42678ce70896003a078c61900be31b40a8800d0c7201242d180f119ce138c0748cf681e333a42fb90370896133a069c5a50b4e133c06982ad02a213b427584e7095210548548ce7089617dc07844159b1201fc6e042ad8b4a168c6b084db211212a400b801d0b9e13d441084151b11034e06984cf06461b7466b82ad052618ea069c12b025212b40a8869d01a50ab667483f906461b7401985e51ee2201481e88071182202442c85a519ae46ac31d8181098a10fc29686db0dfe) (ReplayFast.packedGroup 6 0x4b433d82ed144a0c6c0a2821c87bf26d43f389a6825b1dcc12a85ab0f3e2294453882d118a208433d8aae80b70b9c320805b024604b432a8331878e097c3c087790b8617242e586bb0bda0c741528763062a05640f988b106621e32096c1210246016c1e3825f05ce19043c0834306d20a841b386390caa190415c83c70f021de449a86bb0bea12ec25a87630a5e15740d086dd15c629741cf8f8a80b70f8c0908123024a0b9c17486410f1e1e043bc865d0f0e19542e385c90b9624d433486bb0bda0a9425d84b500b6251c0d181ab06460574293851d211a15240e588e50ec627441ce812d21b62962096c7a1025a096c86c412d8f4216dc12690ed161a04b4812405b8c82195449a84bb0cba1e1c50583df0f42016c47682b908b2435c3d083e7204a0d2c1d5863a88b31e8422c867b11a621341f3902506960eac4bd445996de295c4f78a9915e603441a582a91d21016e3208655126a12ec1ef8a0b0cba266c02d43e385ce0ba41a1836906a60d9c02d42aba1ae23ba02dca0b0c82197432a85df07be1e841f3884710962114424882d11c622a440d88c50cf616c43d08b6f159a295c4f78a991252034436183ab0596116441082ab059a0f8c37282a90c021a1402d43df941619743c3880107bd16de3d08aef145e295c47386210b6d284e1d5839f14252c7e35b8708962718046db4a9b8d6e1c2a53dd07921c1296654d8bad220e296252eca7b05522b8a4cdc34b068e266a1fad09507ea41fa4b8c2c31ed1200642488c5162625c43d3867b100229721efca0b07be0d0c58f88ed142e434c8708bac963f25fc54f83ab21a52c4e4258849115223147868971975a0fe63d2867a87bf0f7c1f387a507f118ee4b88b1312f504b642587f31152211c47187a1025a16b457780d10c762b9c1548a808c77211440d884b1152211c47187a10b5a0eac16580d1166e2adc31d8b6e96271f9c4be499b932226643f3899a961b2e5c2bf8b6e825b1e842d68aef025a2a84571863b15e52bbe3d08a09145e18ec52b43f9875629721fbc3f907ee11b2505c9d704a609344bd45418e2a06d42b7854092ff282c1a2897e95a30bf418d4ac1894221cc4514a9f824e2b3a30ec55d200d03c63cf861d01e1298611a823d018240a252ac649096212323f6c5810fd92546295846c9243230c39c478d8f1e1e3449090bf0521087612a85ab043a214a4a5c14309bd251e0b88920926f056c84248eb85ee23ac1cb473380c21cca496c937125a0d2c1a48946926f254449b83451295293e2198070948710b403847f58f021e1c3fa496d92de0d1c4b64a35836604ba515c497093a3b5a31cc1bf0c720e5a4f9c565160127a609c816093cb1e7c3d08b2881f303e403849db93360d1c4da4839907246da1f1c7a107c52486035892093b315e42b08a5493af096c127825512dd27461bb917e93773f947ea84471ca526c62b28575167d24d62e18934935f26ec1a58b4a934326cc1248a2292eb28ac307846c8c0f17b4303477396522be43108772926b171433a49218f1e1e043c68779124124be05980b10489249632582ba924702ec1224921a10e0a42481c4eb08f5232e81488cb005523ee12e815b06ce423c1078091011606ec0de802b04ee0c4a476c2f7183e23ae11a833c90cf219c40e40e18026006c07048e18092038446ec02302c103161a480c491b315dc2d648d78c960ae210ec8a3043a1fbc0f240c58f2a09240a586a10189232e0ab81a2917f310c2c848bd8b9e175433a40c582ca1b0c0624817902e460a1fac1c70575079e2c081e684e309c41fa48b58c82194a459c1bf07760bdc1cb48b18f1e1e340f9815f011e0912303c6070c6919be3208654853319bc14c463b8c4218ea457c1f701c118ee1a3863a913309540a590c51c5d22567b084431eb522460e084de910b0704106412f825e16aa43dc0b9057506e60dc887b01e91fd62ad82350a391cf612a816510a5079e39e87f503cd0dfe38b837e88031004251487f829607aa334c3690cd121f62c690de818b0314372486f8f3e16c2433d0450b55214e86285aa909f0bdc2df44ff82d613fa097d045025d046e02c91ad023602022fec6210bf920e61a5834515a120ae1a9831c90470bdc60f482182ca0caa40ec24f074a433a407c5590aa6071483d48018af22dd23fec7a30b611fde2b38b248b531e8c2d446e7874a1b9a3f3c6210e691f5686a917c8dbb3fb436e47d3888e11147a847c982f60a423dcc04108151ede003817e8f67188454d4773965617f455647678c4229d239ac7a313a216c2399c60508511c760e581c309bd05f60be833e8e3718145f047199126211210bc1b52292455a0f6c385063107ae0f5821703d91b9e0d9909e8dbf2e7458c8347158919de02b862288b31e84129867687c7094c1f184590dcd115e58c8457172d1b767338e611cb5142e036850b08751aa6782834f1e311a1e3cf867d84aa16c233bd17d10560f8a334c7790f0e1ae431887088bfb1e742fe445784b61e9c86b84568ccf0a2419f463b8d861b9a31cc3010415188e01a808120c2227a30ece350b6117f636186770dce238c46545b7918a19da2ccc859015d0b8617086748b2702d406e458b806a111c02b87c10bfa02022a5c04301b914fe12f820a8a7b12c481d443980ca10e2238cc07080d029609480a487eb))) (q (q (ReplayFast.packedGroup 6 0x110c02e81c91b810ac603085f70562314c17ac2c3058e346c20d8d78856301842fb90c71c01018603082af9a360b0c67540619c3217a44bc8ddb19de323401e82af18a6028c0308d9f09ea440c27040618c8e00f46738ce90bd209ac38889791bb60fcc0d687b105ea233c67b806100ae0ac217ac375070a0bd469b42af816a33bc1578d37070a06c2157cc8d1c32339c674803d0bd206c41ba82ae991b33bc646805d0bda236a4b6c4e909c242d44b644738bd211cc4b64c8d991a18640068c53016a080c09090ee99df35e41638ceb8a6e314a20ec2c10839339e095812919cd33a6342868319cf34dc4e18df099c3009c7e58fc109d213b47d990cb1ded337e09584ed0d06135a66ecbb91eae0cc266dc0eb2259224e1dc907e911b224c4464cd7849e42820e4c60b086907160e481c4999f1c9c1fd855889131c9c2ee84890ab10ff6347869107f91cbe0e58c9509ba1cba65cc1cb0e5f1cbc1cb4ca986e209941f6421d843a2ca264ec5cb0bb61af23f6c581228e1fb2640c5f708190fee1fd85f3190107160e2802a99330dac0d4423d847a147264ac1cb21e51c9e393872b0bb91cde2f484e50e6e25b262cc5e718b100a600c802902c1237600a88dc992313bc6ff4c85913a161a641c6430c8a154a640c6450bb9101e01d84811e5e101a63fc5a10b3a02b431e848298e7140c6e6401d803a0582635cee7090530760248c1c98d302dc02480dc98cb02dc06e44818b4216742404c5989d2102481884d18b3a167c34184d08c0b10a4302829719c9311e2d0859f19bd12060518480987707742c344d38b3a167c09584d2983f01642114c1d84064332608c60100ae214403b880d22b130361ec86cd0f2120a605f8828980f1b2c3844c05a03a0a4244acf911f26111472147d3980a1f4c44a4c059c8238f42208e3e8d2b1a6434a879097eb13947aa4bf189d23d925f5c49d015d2f9e347868d0f212f8612b8bdf875a40925eac257073e40925e2cd4d1a960912155c7a705552f0642588a922511b2636486c70bb92ef63d6836517790d7e1af90ea977f15740d04bbd8782060a5dcc7a322512ede24584b8810f097c29f876104190216043800101092ed61dd916a9767184c3c84ba7882a18d25d2c4e309de40525cac27305c52e3e7fe82e2971b0f1c1094b8b84ae2cd25c2c25720492dfe0df83bb041d2dee0b881a2902b3f4c7f184471ca1053601e8f71102a05325bcc2a30542068a2e9c2730ba6172c8b14b758b9e18d25b4c663166923e633188f896cf03b486e435b86b643c2155c25b0555279602a805c91f31e9447c83e091171e8c3cc8b308c9700c444542e18c960b821ccc725073121f63ce89e490430d2441046498e4621f20bec6d702f914f6324853c92eb0efc8ad43f787ee25d25b1c3130eba0c625a9c7610eb60c7244dcffb1dbe126480448558b0a226c42a4b518ada15e45c84aa395be2d4455182c51d0213a47444b51858e0b0474b84e91d3d2bf62f5804115f92d3e57f83ab14652d2e73a82c51e352b7e56f82c1058e3a4a54fca9f1cf11f0e3d187c30b512cfe3d1905f0cf52bbe577833096770bdc84a42e18c220b82509c5e5088a01643e346758c1e12d433a485384aa214a33bca130ced2cd657790e0926b24d43374b0d8d6e14ba579ce2d088238c2577d07907f12b8e0568e0295bf3c8c1628e7a95ab0b1c1608e8a95a73af47a482c31f152aa61608e2495473cb479184e91e492a7e7a184991e892976856888894b313bc2718e64946b099c50ac3c320f928362fa866e941740a484b49d78bce3db24dbcef31df213a477a49a5825613ac56f49a1863a04b418a499b89d224024cac0351201263e4c784f509d63f124c7cfb709da3ec24bfc6850d5525b634186aa825f15e4127812e929714bc29381730a3922663d18898928f0d1c4ca492980ae1f1e01987c71ee123b601f84f512011a7634e894a8cef19dc51147e78fce28641d28ad291cf288c2bf8b168dcf282c37348d38696271a463c24f146922c623282a490cf148482048018aca2d623f3c3ab073e28323eac1a3035205cc293477386922aa21ccc3bd0731177e2ef897e8dcf275c4d04677874a2b6a334c3a515a9136e09e84da8bfb0eac1cf8a148bbf0d2c4b64127824e2a7c1a589988b6f3c3c2748f0288b32a8c1a289a487bf17ac33b43318f4a0f9a191c3470696264a16ad0550cf10876566834513dd04b609b816080b70484091812500b60b9c17486410f1e19743c386550b8e24d433485f50bda12ec25a812d06ce0cc4152827b128e068c0d58323028a055c293851d09be072c10e82d5165e289c3d1824f20d50b562fe879f20d619ec10c824f118e27dc82b82d4843b1b9c595412d85ce190432a8935096a12ec2f685f50d7619a4090812300b60ba432e85df025a0cc41a18353043a116429782550f3e1b748358afa825b19742ef8787025a0a9413d86e713ae1e7c83583df0faa16dc4768aae8dcf2ca45818a2315f203443108e311d9a0f8e2218ed0825b177c1a183530ee6275c3cf906b160a28941f185b701a20ef4096463b84e60a922feca2515ba1b9c58c45df936e2cbc595825503a516de5828a2507c62b74068886688b326cc556834916522ab42fe8af887c72c142bc8a24843b26d44d385fd131d04b63b989d70b561e7c45383df118a) (ReplayFast.packedGroup 6 0xf742ef4639877618e208dc445023513ee34884fa8f1b15fc5a846118c221e32482c0ff148523de06687dc91bf1e8c6a1488d86960aaa343c6870692358c45247438cca2cd239dc5cb0bb219521f9c6650f462e521b8cd63108d0d7613b827306ba34521b1c22d07d90366132907c80330064173801901b2130a1acc3c719b10d063cd8be08677095c5b4433987462e1206cc1010ce60fca014c88d11bd006648880290032243c48a909d0ae2244a062c66304b62cd2014c019121e0e7c1d6890d0e86246a012c5792139006600c80c504ee172c2ec8361062600a432940198672242c1b18277004a09cc00c87ad06de0ba4482833b0306242406c80c91d1a3a941908ea28677172c2ec83c30ca50ce61ac827704e6345419d83390eee08b41f680c5818a0f0c48d40c592320d8c1a080c5121a1c5c48b858106e2241c47b88a90d0e24522c0c7970e750dc6226841c86c70d841ce80c5121a09dc18a83130052246c1d48909177a3272014ccf5089a00a21a0c2770d3e0d041ce836286830d04484869f04ee0f041b143418d3e09dc1a0891b07860d8e1b083148683073c1a083630d3e09dc014836506310d8e1a080c5121a1a7c13b83711226160418c814506c61fcc47b89170ecb1e5c8c8436383d60344488434192321a8448940c584ee09d46898909076a0e4c11583950eea0fb41b1890704e608d43bf834112161d0c48d836512320314489474384ee09d41de90948e831d0c3b2874099fb1dfc3bb83b519fa0e5a213c427230935961db8c429ac71b0c0b287e9105a238c0c888210dca05148c04d5f8a0630c26adc6ed0dee1e425a6cb4d145e15bc5a34d53877e083a39fc57b0e7d35462ad85550e46165a6a6c5e70811352e1b88cf49a87096488d4d3d833a4662265c6c5099503d633280f507f12c7e3d48b1e9a771e043b147d9888e3e5a213c7d9084d34e61db81829a6f3ebc7584d2f8efe1d8a28ad0011d9a126c7f841b5836a15b41d585149a5b0d840c14b4b9d6e125c75c4ad595aa2d2a21bc259086e033489e44cb899613fa694cecb1db613a47714693a0921a4a689c3b71a25349e12c898e9a4b096c3cc90d707c9248649088a281f703ec25c49f586e627d268fcf411f0e0b0c75a483781d6453a256c8370959346e68d82c705823a6268dce83058a3c9a178c23b0f21061602085eb092e0bc40c24d158d9a0cea689c1bf0725226e44d8d131fde126c7644d13892e127476a461d85ee0cec19c877f0c39344627485b895371ea454d4d0d8a6646d2683cf011ffe3c4c275900e9a070964085c10b0b5908961d3822499ff096459f4cfd84560fb267cc82d22f933de12c81d299eb09841e2907c955338a45548e2299df198c0e94ceb85ee0c52674c235045a083a66bd00d1ff613a480b45d78f4e335a2e4c5c90bae1952673c10120a1336612e815b041d25b62f3896c99af2f045ea42f986ba0be20ddc1bb02b2083a0f6c1ed0639221612e8884999317cc32a4cc18f2215345ff4cab8eaa1d243c84ca984aa096c4da4c8d836615e41d280d119ad314e2b085790ae2291a624c57b049e406a60ec49d0932375a35ac6410c861e42357c6af0d6a1772248d0b70d5503de07d80f7092126b634883fa84ff09fc4d645b98bd616e2577c579167d21be32381b6886f0964437426f8d0a09ba057c447086e02ba26dc13d0a8a136c57785070baa307230bc617052616fc1484c1d83be0912327c0bf0c9e0aea5ffc69509bd135e44084d695df151426f49f58a4a0bca1afc6cd06bd278e1a28aee842f15bc10b49d78f5a32a2206c5f7087e1032104c20913ae3122104c20922820ac2104c3ff0412278c4eb831101dd275e4eb8cc093c735c44fa8cc11ae20f6c4f18c4893eb0b1c6604209998238244eb82088b8313bc26a4209998201042f583ff189203bc4fa8d71041230746fe8dd1050613bc24b85c093eb0f6c4f1d15f058234524ebd1b305863452367c5a50d9d24ce34b82fc8a2b034423c43878a2a10f210cc38705f9043e41c89f48213042410c810e8c3b08d41cb427f93be0ba4499861d12ee0324172898b13ba09fc2bc89c0933f113c25c461d93be18744f0836f13ae278c30e89e10f5a09841f683b7133e0b94169898a8c3b0f044eb89e30f2a09844ee89df05ca18744c5487985aa16ba30ec8790cca03ac12c82d30fba44942d6899f018618724ebc9d710f30ba449940f590f203d24ebc3c504c241f44ef89d706de27824ebc79d05ca262c33289d7172b44cc83649d7854e0aa4895899e92470adc05c8922936f1adc386498f8f46449a4bcc24b21f91ede4c789b68f631a741bd47118c8a124a328c62d0c6217720e8c1d1182518963db82448c031a748c9831488eb178c4eb441d8bb2172c328441b8b9a171431a43f384ea2e5217cc6cd06790bd617c833885e7026c0d442b19a8632ac06191b319b10abe5198b610af62d6a143c0b720b509be30083210c4a22dc40681ad050e002c179426b84de02843d84061999209ac03082b11b3e0fbc02085eb07e60abc5ff841b1bb614dc62982f5001a028c24c8ce7113e41dc02b89e5052e33da20dc06112f2346c20e81d6855f0abc1f982b11b3e2bf44bc8ddb0932314c05ac0b520b50bd603085ef05e90fce1588d9f087e0fcc5ff84751b821104151805c87e710fc2d285a7088e)) (q (ReplayFast.packedGroup 6 0x54600780550b72168c0d280610b1e1cc4098809f06861dec3c480d309ea05440c081a7a11622ec3844151850620243e585eb006616f48f9815118da1f4463d419f8b460694030858f0e6204c404f800f00aa00cc2d28dab0d1617a47b88809100e1f2c46086a50db61b84295805d030211548f98d888263003c1a1809f00aa069403085a30b1e16447068671039e17a40988a371912463c005814c82631cc463686e91bd63664069c6830921017e1198241001e0d0c0d1805508d6422c02e805f0db602ac408409f834a23d40304055998a2f4c0078343048208cc04f8055028a06240d186890db632bc362805d08aa1bec6598cd508862db44764055813e1b6c5e98c610486015402e84550df600246598cd5195e2db427484431329027e3c4809f00ba11540698c6118da11944a540d3801e0d0c098409f801e0d0c12085a5046601540d1852a80ab18640a2800d100a305a007c00f00aa0a6c04f8caf19ba14dc60b88970019027e29b800f182e2f4c14d8055013e1b6c38286ff00ba003466a844716da13d44ca409f801e2f4c14d8055013e069c02e409f813e31841ff85a510321b12007c29b00aa1ed4007819f01a601720cfc1a700661b6c382805d0156111c6db400f8f6a00cc14d80551336269402e805f015616540cf908b1202003a4d2c70519ba027c63b499b8a6e225a3dac5370f6a225e0a281a5112e01823dac53717960a6c02a8bcf001a067c3da4901887e1b6c6db4805834a13f403046c5995e178c22389a5197e35844e18cd518223282069c5eb01a6111c3e381030d891ed6382908a8537015414d86c58b4e130a14dc10717f23314081829b1b321b1422e8a1300b90a6e08381030ce22fe466285a50b4e0ffc2f5892919e642a414d846c8ce310fc08344bf97a62f94254c0411201090e65f8c6d18c108ee2548dab0bd616f202ac243048208cc11d87b5028a068c02a843f097d015611982410f6a05140d182430476015425fc4bf1789015611982410f6a05140d182430b4a08ec2d18bc508b6350402a846b1ab2422c36d867080ab051402e805501d11ed66528bdb0066090c12085a5046608ec6378bc51336149c295843f030230ac6a08ccf1ab2279422a8d4523e61ed4402828293cb01744f28c1923b130ae6378009228200346154ccf98da352421f8d10933731bc6368d4900661b6c66786fb08aa00246ac8d451a821a0c221899a999f00cc02e800d015630ac6db9141088e3502608c5e7216522ee3bd85a50f1222ec385490398162fcc2748be4917718cc294467191da1a0434184d91a9101561198241034601540558d610b4a00fc2f1867117e62fe427585290a5610fc6674671807e08cc12081a3015616940698447120614ac36d867111761f2c42c808308f606242758d489207090c120823304762f146f58c11120524065f28901181533762d2870508c2149a60cc7bf1831333e36d9145081130660198c18993b008c15e41d9a09a22040ec4c41806611ca51bc243048208cc11d8a36880b00fc0a98e63080930d61e182ea88ab16942d38455039125fe2f4897e96db1a0c3428cbf138632825acc5e3007e102a56ac4410b7128de5e28bf9031232224f9d19d0bee09042d28233206e149c294804d0dfe068a408c03d1b6d11ae12082330df6422c71b846b034514e634086830d0a422469943598df6069e2328e36834b157411d8539034a0d640d34783868a2ada38dc9f31435069e2ae82330476069c38d4569828a003229cc5390b4620442b48b6a834f15743c1877b0b46169c1e3876318da323c37486b7211636646f581a71ba915a65b9856916b5204640885730abe2db2079c0f3138920465b0856316b1069629c85a3034a200640885751001204651b855f146514e629c8ced102114e62d384bd092e126c29c8537186914e622e8ced1022126c29c8ced1022126c56a8be18bea46ea56ac537189920464088d8d093a14dc62048118b4e12f422d8dd481a7015c02c80d28e370f1c10746c59b7611246cc428180260a02345c6830d0a364c4e18d2a834b168c0d28a491472159c52941a58b4606943c68b5a8a031b148a883510a021a2c408871a8e7f15dc0d044ff95aa3dbc74682c31e390d8e3cb83b10e7d0d4636284fe867b0d4467e88eb067a1dd41b14a3586ca28d25d9c6b90d621772349c693235912462f5804109d2124217fc2fd05fe310a5cac577213901a6036806896a30f0c3b14b3b837e354a577c25d2126082a530c0ff0055290e1d5909c941717d47d449d1808234c41414629849e2bba313c7870ef21c222d9c6290b66189a307c60f17651abe14b82e2805300a426545c98b921aba328c5c90ca1246e2e48cce8913172424447278b921c9a0e2c5c9038924662e49058922f172489846c98b921b2248ac5c91415244e2e48a60922317244e848cb8b92232a47dc5c911f50a662e4829887a317241e840898b920222047c5c9011d19b62e4866c921f172483240e38b92038a486c5c92055242e2e4902882ef17240bb402b8b9200aa2eec5c90bb90bc611c82f086731e6c19c4765874e1d920c2c4e30309185e0378616880f1264203490984b633721c3c613070d086609f82188b83179c2e044758bd611d217ac5e5050905d60ba82f491171e9c4454907877a2cea008c59d002123f602088fc8bbf) (ReplayFast.packedGroup 6 0x35406b802a923305ec48c47b58e761ed418e4ba785ee0fd25bac72300a91e860ac815f00550f863d083e08387245c0e14061804201825b6cad9074a287a3dac15f0f6914e611c8538969b3a141628f2896230b1c1608e9a8257139c0954af395fa3d3a552d1b315492b8648b8232941f0e7c1d58a0e946f137468346ef8dde28da1c7c38f027e0bf2569cea51e620b0c7bc4ac59f1a3afc1618f4a83a307440774abd9d6e3b0c75d80d31cf12ae668d8ad29567193c6218c8e954b329c61682c31a0929f60e2849294df008c4444a69863645bc17e4a37848a2eca0b0c00702c128c657f90db16b50d6e17b835a8ad720045b58b5b0ad628e2400cc53100126f609886bc92e33e644b88ede93633dec75382c31e6513f65a684fd136228c20e1c1c30791269e2e185cf0d7926465708af709922d02275c4eb137a26441a389a6945b1d2c321865893e71b2c0bf44eb954a0d141a58ab28647475c2758323135113ae27591ae93cb0d9c18c49db8a1e01524e1c231047e068a4dcc5ed133523d62f68654873724cc1cd40b7816e12e2394c5ed0a86053c3ab874b033d045e36b841e82231ca439686508113044408b80430112035447a4895912a06b24d2c6451225266e12286528c1b183438486cd0521246606a8918932b1b84796438980360e2221dc13d20f50036006843a931b04740a881cc8eb3097c106474d8e9a1d624a7c80f09b11b46368805486af0d5c5d9870887c7253c579844707c5261e3668357163d25963d480e8929f3b1476684451c55252e58a8aff0ac22c5a4a4c4f108bd24ee22f84f5200524ce32187290bb91b3e36786d30bb924be2978c070a51248e4a78965068e252240ccaad10322caa488c5c90c4d243e370869292171cb42ee4903827a240604f907a8eb31d6402a44eb89d60d2455346d59632277c1a28ac48da31b5436885dc91eb242c00848ed838a156215ec2bd0baa0bf245dc6ef0df20152457cf331e7e110479a48978c8e17721c4c02302fd06c61c480bb036122561c480108e071d2c3ab80548de71bcc38180549073150c02e86430e1d1a9676086a51d6d20661a489b2902f0ec44dc481180b622d2402c2450ca6016c38747e5944a0e9456e47df94d20d144c647d9912a1f7c3ec8e448fbf11042218e468fa3196438f85dc8f970344066893a8f73065c0cd80108f6b0564047426f8dc217841374791870e143423647898db208ea05ec0bd11111dee74e86e11d3d16f62de8ec08e1f1a5432940ab84f600840558333048a1772059c0b3115d1c166a885908dff08dc117820e8d931dfc3ba87088d8b143430a833702fe1ad629286d88d0f2c5c13f868715551a962238e288d2f13b423946958d92017a345c74f02611a2625c84c28ce317d432a462590164762307c04b01b911c62f184708b7b1b8476145b794de261c1a58a7c8b4f054406e45a580c20a422d1ce870dc23a222cac9170021047608e81130021155e0e285568ad3016c02f4563818200aa087c83913b6043a2a8cb11068a2af229cc7850ab10a162f482848a6f154417841d98e4e1562095c12b03ba00dc0ec87df02a514d673b8f3d03ba3b9227ec57b0ac628b20e1c1c7038600aa249c0bd092513ae1a2834b1571136e1dc864f188513261cf90da897f08bc87d44a987b205c4008449198861a721aac355126d0cf617b83b50679123e2f587b8890f17843e3406780d6019c0084083888e16e2018c059088a0624018808288d7179c8604461892e343222fc45f08c23c442778efe88c3138c2728f0688bf16dc78b44558176004220fc35312211056365851f0e1d01a65ba86bc801b00340344359801a183a14dc00d1ab5091600686b4848700346604241801a2ffa11dc00d195508ce006862480f3003403c41ad801a248a0d3c00d1265069600684da833f00345d34151801a24ba09ec00d0d2904c60068be6820f003460240e9801a3032072c00d082902ae0068696814b00348b6409f801a04f2030c00d210d017e006890e80bb00340724007801a001a02ac00d0f2100460068244801f0db467a400d8ce2017c007810700aa11a40088deb001a13ac04f8cc4801b06940308c89001a13f46264011820e003c02a846900ba114c6dd8bc300be01cc2d285a30992358463689c31c1a322469a803f09ea01fc055868510a2216c42b88ed035a1f9446086e10022029424390c302ca09245d18817032502ae02f8d61138638346088d34813f16e402fc05f001e169c22f841e80bf366402ac00f08ce041a007c09f17f2027c074809f001e2f9402f867100aa2bf42dc84991206123c5f7400f8156027c00783430b4a4504293908b179611842b4909080bf19c404f805f028a0d6409840ab8ce202ac02f86fb028a14d2055c0ab0db619c404f800f06861dec3c48c0b0e1211845f2815118da270c5e7853911d9054604f8c0b0ce22fcc4818683097d02ae2d285290db619c404f8055001e0d0c8488c6d17e602ac37d800918162f944818683095102ae36d8671013e015400783430ef61e2402e8709015627cc6db804117c904c600680e98a6e2f2a04fc09f087e04c42d28529001e0d0c0d280610482168c49b8590813f04c404f800f068605448e286e901d10546098809f001e01540198343033e0a0c40487cb02a2069c0c091f30475069e3bd8789034d))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c66b83e6901b2c6c1558b988f8320ec41f883d101a216440384091ee23c7c71e87c11eb5335e425884510ee206c24f85b90591335618e836105d60a4c6554b7187a23ee466240d986da0362588c46d098612d42158066960f0a94560c28905d52af62b88ac10b611cde3628f71100e23044af8737058e1c7239bc7371579257e5888ac49213333c5b8895f12122c1a667cbad05562cba4f6c56113d91e2e3bb878a896f41bc25b4cc58986330622884b8949b420c5268b1b173200945af4cbf87320bf2482c08d051a05e44824caf8dc23d32503ca07149a0d1c50f478d8f1a397225bc73b096e11b2570c29715a342ac1484a89824e0c8c2ef8a890af23a147658ee301a63b6a544c92d0196177a543c45d0549013681a8017009a2b4234bcefb1fc23f9c34b8f48818306f40604a6ba3aa0bf245fd16b117d1c3e3878b168bcb179426346898e76112465784c28bcb112434444758bca11d47ae85e11eb5204e28385051025278e5028a1b12e628ec4f189f894c713bc8e9402994c629ac5448029150d067e3a2874f033d28a67eb84991fb9276e0af8ae08dcb1e7c3724801827a276a33fc69917e115ae1b3867e8acf20042b3856a929328a44a44cb3a10235542e781d8933f267c261453b805e3dcc7c48fa11fa23f4c02b853a995f298425c4ca587b2074a530c0fd14c119d6122867500a929063bc8d3a8e6f290424b8ed30e6e3b6264bc13b034d323e3bb8d2e94bb29746474a6f89b241ec537880e898313043884bff9a9a179c8b241fd83fa07cc0084b159ebe39f424c8f508c13182411d49dba11a151c4ed8bf48ac72c545388ad903722c2a25bc4c3085a12dc257856297e3226c6534b018556286a523c0e30ec51fde3fb85710abe2c02520ceb71d9e1cdc76345e588ea17a42f2900493d727ac6528bf0946727f450f8a4b1466290407a8a4697eb04f48404ba59caa3f5c2238fe894b32e9452c46998d32335a5f8cbf51eb929667fb84e5200927ae7b58bf11eb1279e80c900109d240423c6ca591cb2139472f471d893612747e846998d3213bc64b469997fe3ffa2b5c8010f1a15aa1c9cc430d3a0e541c986990e391fde3fb8b02933326644f589a30052279a529d0011dc2126480545678ad6159c2bf8a5297b715c45ed455583821552655cc610985329e5ad8b5d15fe24244ab4ca589de138c7b34ca190e6128a1e9c3d319b53276065810883bf19140ef478b8efe1e1c3c586ce892719142494c9789ca3fca248c491238129f632284b314f92f0e34e8bc309bd0d6e17b835b0efe0e5252dc0df02be07e42d343b5876a275a326c64d071a32740d3455b8e4e156a507ce4f088e3f7a4c0c2ab16b519a65078669143525be4ad80c91471254e4a98b2d0762288a4a9c3ad0756296a22acb1715860d1c5cc40b98172115244ac87b11291f2e3e58952902f205c4c0896e902f0eac40b4ac7802e10ea527c50900cd289e56383451635090e28282428f071e0c5814981875a260205bc17b144d02c605880b6944f03fc52749af935e2be2501c0c90bbf177c501896f0692289a38dc2ab0e35234e58188d316e12f165e2831c991304f426c4379862a0de418e4c7b8eb6195a63bcc7701a2033449f4c77946603244ab43f787ee019c2364c6f8ebe165a636c22f204d01c6217807097f31ea40a7400d8c1600325c7c67319ce04045c7481397f200422ccc8db0cde0b8a2c5c7c10b16204c066859898c319cc356c10105c50d6683e822b0731019e02a83590db1007600d81cd00cd004e009801c8d4f0b1479045b58d5a16d43534c539092231433c4c4d8856130a492c2db124927ee42683e48fcb1eb40c1433186620f9c43e8bac846b08d47a1478d8f1a2922387caad164a2c840148ada8c5717b4315870e87b3199433189fa846b3e241618eb684172bfc5ad84c915c907fe11a820a83eb07fc0fa8010827f0f648aa813b827604fa2fec5fd0fc924ee5f986569033303432b445f9276117c27988188efb1e2c3be870898573ebc69b8c2b092e3aaa329c5f3048a1d143294bf98a6e027a354c7a90e110d3e354834f17f12dd63d58b74985b1cec02f47078cae1ea45f9870698573ebc753434f8d520d3c278901898331dac8864c178f521d8a368c3d90da1304665c882892ef281c50f89771496278c4fe4c0d80b608ea605c58d042530161c58c9705f90afe0df82be97ff138c807453b814214ea37cca7f16ba2bfc55a89e313811bbe37c86ee97f34014279900097e717cc3a782450ca92fbe02d87028d8b1b145f78f59093639ea5f7c49709323a12362ce7f1ea612747b1422d9e6e39dc24c8f32841708b4105406b80d61b124f1c25313c51abe33986ae871f0ec4839435582e20d521c3c69b071d01b603683869613024c046873b0055018613d80608fdb09243f649e38cca278a10cc31904320c722becb2d160615f458b4949961215ec50d481989ce25247fc4127824e20623c1c783138d2f9e1a28ac294fb29f4008413f827e00425f2c73b011d0e8e5cd8aeb07462c5a5edc573161128fe12a89a8857f02ec15f493ba00624ec7fa845e855f45c4157409f813e0902157c2af0ae615d451f4a298aee15e45144bd38562307407749218f3224842d64bcf8aee15c458e4bcb97663efa367c6cf00a92f1618c83bd05f92f0e348831a9767) (q (ReplayFast.packedGroup 6 0x195c3d483bd08761f7c4c8406f80de0a3609a8542822f2e943528815022e393c72b896d1c99045e40a8117088e283c4b68fea822f3f64272853a80df045413187c106ce0a9413d8021000e065c008852721d2174c173815d060a0c5403783e3022e0a341bd81c50c01045e24883870a3a1ddc3c381a7188622fc64784fd05b501be13d802104c6338c6af806f0a12206408b87930d4d0c163e0811506ce0a9429390e908ea0b9c17488b9060a16fc30b83e30cae09ec010826302061d5c3a5805b077a1694409899100a21f7e4f587c70f191f6686d8a188fa72db41d58a068f830b9c1b3826316f6068c84989c30faa05bc3e085ed0de21c044cd8bef06391f06152860d17f2041a1c5c2ab16d90af605d813b07160af23c5c78b0a391e6e08382a480fb00d4205906100f91dd62f68772808f013c1528913008e02a40f643e38fa61f6416183e28ceb143c33a41558bce0552329c77f0eea194a3cac00d18620a923c9c8e50f0a155a3c8cb0316de23e45aa477b8cae04d452347738caa236c4d247398cae1b0446d8cbe8e2317d446d46af8cca18a2276c011027613b22b6c56d175509362b68b25170e09345b446879942228a2d3c0df0402169a171c29f05c5184e5378a5c85c7195c17186b30e8a1d3c2f9836906ce0d8414982a105d61cec33683db0c26191c655461380aa1774367861312a10b8e1b4802d0cae0ef43a5875706a60d8415082eb07b61a1c1b0844f05c6130a2bec57d179e2bfc5ed857c8d5b0eb488646a78ace0b6a34bc3b120351a4e3b0802c8d0f1b04588467f928e26aa326d11f15a116f62cd859f0b422e0a2dac061052116c63ca87388b4729644f3455193b2295a280ca230ac22882210c6330e19075621081d50dee1bb4122427786ba09da1a6c34d0aa113b605d8c0489b30edc89043d587aa2dd2260c79b17bd12de08086ae86af09d444b416b82d6140208fc11f131909de366835682f705ec3c840ab84ee02aa034c5ef00d111f62f9891a88df0ef45d343f58fee252a1bec37d1d850f9e46085b487a3273c5be888d17010ece5858b1919de2c5a1becf8f05863d3a1acc93322d50d361a5877286531f7c53a431f8cc62a2a16dc95f169a2b1216cce711dc613b476d42479d6a3eb41628f86845b245c108419b88ce22c209bd0211f6d00b6016813706ce026c0d486e918da195c22681350d821cec5b88367013606a40ad80df02ae057425b82d9054a0b5c5704137805a026c32b844d089e1194261813703360ca209bc367063901361f38ad2805b04dc32b836105ca013416d88dd22ba0d6483e822f048e130c06f86e907ba1b0418a89a106f20bb40168045063e0fd41e88ab901be113c295899f09ee1974520855d045a0d3451c8b6f12b62b9c4bc8a80869b16ac3e188a115d228ec541883503660aa41d2837c845b11bc554834d1d223a94160822c869b11d41d98f71100e20cc1a685bd05821dea1d9c475162a0ecc3498e8688df0dd406880cd03a6250a1fac3d50cae3ee42588711054a0ccc5ba43d18e760f4466243e7858e1a9a1d9c5a307660b146578f4e87672654795437581a203344a042db8cae125409b417f858e2b7c16084971d2904de02681370e761b041e88fb905b611942f688db02fd0dc667382ea85b71cec0af815909862984662417f81be2ae209bc04d0dd201340bf82db026d0d3e32383f522210b6e022829f134104de09b817f05b6130c026843f08da12bc21584b50d8204d436c80df0cae1cc417583db04760d3c1528343210219fa1a7c29305ae0c541bc8c431a8e1a645448bf0826f130c026873b120a0d4c16c8315008a114c09b834f005505fe16d84c3009a1b040ac837102fe11b41a78b0882ff1cec0ac84c302be2984257842b085a41ec0bf820914b607f434c889b06462fc21b8c73b02b2057c48282d90056114c1a7c2eb052a339c33980bf0d590b6e233844f0986013416d826906530b64360865705d60f6c67386730202001c19482a50d5a0c0460882e286530a4c16b831506f2429c62184c085b7113c261804d0d82195c16d830112ea0b8e1758293171d0b6e23382d906f20a9417582d722550b661a98b06836f45d4534404d809a0c741a9831b0bea195432288db0cde1b0432b85e5046e0e6453541918452037c89582fc809b130c18d804d063a0d841a98343026a195c39886c1087e0bac150829f05260b3c1ed8c610ce611d42368647095e10ac51b86d9032208ec3c98775101e13644068bf1079606dc2c981cf06ea2dfc01682470d2e1f0416c41918c9a0152026c31d053e0c74150831d032217d446d866f06c20d4c32b86c105d60a4c1718237073201320c8ccd523660c741b083530686195c149819109850b661d982ab07ce27741b88ac285931d543a48a4f0475064617582d905b61294153831b0e76113c4cf846f1ffa02fc414838b0322037c134804f002205dc295419188ea0c6c176843f181642942c680c301ba1e4c107802d048e1a1c1a782c9065211f44d98b03155a05944108d63105e21d43f584a1093e13c40c8447d8b622af445289a91ac62a9a194c909157a2caa164c31b05da0aac1f3884710962114416887710360ca41648f711006412c23e8ab71042271a23ec4a1093e13c42778f0908fa3bb2194c9f1159e0b240b28b1306511a1e21f8ca7101a) (ReplayFast.packedGroup 6 0x237439886c1020614bc1648813087e12ec444806f003e19dc5518132803f11d41be8a9f003e034c023406f8206082c334806e816f04d41a9829109fe11d41b08343016e15ac55c40b785b6040c21f84bb111202dc362817f12521c7471440b78cd205b204ac6690bfa285c31082b680df11d400f804709d22bca027c25f042205640af8106803b0a8400e40479e863dcc4948e4c8057125c8e9401d86a6011c18d8657022a049409d90a702420b9c149806f08ea016c1b486c105fa007425d802b103206ac0bd84ed117d00ae1a9831b02761b0417e801d09762acc21f81b706c2002408190e51786159c22f86f914661b1474789291c4100761a986c1036e0c6c09d804f00b60da400484bd0056457432784ed057a03ec1c48511003a0d841a980090ad6117c44d86f8805712f41a986c105fa016c1b4873b20ea0bfc24981c701f600ac04a8ab880df011c2fa88db024243a422d8ab8808f0d4c32b874b0eae1cec09a86c1024a045414982e902420b9c45c839d06860da41e383bd17de444436c80b7097605cc0bd8011017a011c33a8509176201ba023c1af02f6013c23680f90a0a071402341738976444432b867108b619140d281af00121b9c4b8816d0346333c0b98457144a15d459441a3834615e465241a38346239a0b6c00913c61e442ba86f880df00243738971034e05b403783d9166a14020d3c71b0f21069684d856712e1068e47c8b350cca2a2a05bc1350d82195c5f786d9077a44441e3874b1172002425e80b721d2013c29789710ace23b42ab851314f905ce00482ab07c22e244f78acd1532212c1298165099d05be004852e82db15444ec856c82bb0574508839f143905761d283ab15ad0256004844f097a02dc29640898a0e2402037c5790499007611d85910356143c6a8400982ba0254004801d047e0d9c842401d8012056c00e800900de035406b873b0112245200ec2a1003901be004815b003a0a84131809505ce00245bc84bf0352424c4318aef0eb205b40b984650a4e1c0437d916f078e279403782fd2382069c34d84b10ff5007604a81210012056c00e410797ca07f200ec273193209cc00482f305e2098c173810723760a942e1801c820f0bc431d8263020e00248498759097a068c0b7816d097e09cc29181a50ebe163c35886b905321e540278bb700550696178863b020e00248498759097a098c0d1816f097e09cc29186270d9206941e3858f0ff6122c02788ca834b069448084b90b9e142a179c37315dd0bc61b98273820e098c1b387d4820f00240ad81070a4a32620d5c6c1026a1e22083c00902b6041a0aec15b0011041e1b382e705d2045409084bb04c60024179909310c62bbc3ac819b003a18442e186150e9a1ebc4de858f082201ba004c10700120822083c1230242041c1b3800904c606ac0d4815d0e761dd2083c12106ce002413182e7035605c483782a5020e170c00481a902ba098c15282730ee606aa15bca5314561452004c0950011077e3d885be8013048400441c38ea21d1c17841ad963a2b241a38ba0832f2ad45af834715fd055e57b8ab1068e2d0a099c7d3071502fe7d38fad09d23e8a037cb7b03460c640b68c97117a0bf200fcfdb1ca23d1c5098fe2801b17dc10a4009803e1194004811504c60034037852305ce193c05f878f07ae0adc00d919f22e502fe0cb87b9035a02ec1c8892500f101be20d82e705720aec1eb80bb0f71003600f8465001209d408a836704c6068c84989c30faa05cc00686fb0be212f40278915017e339c25c81ed11ad018657d90db1691007e1b3811500120b9c1528263115604d400d80bb09520a4200ec27b00422dec84981068013002400e85250a42007c89783110be647d432a8c830d4d007e00e8521001204541318367138613ec84c816d21262dec292846509760b9c00f8061134e1e6a030d09304c62dec359907505fa0c4a00fc16f2126149422d819b009e09cc14889130b9a269c246875f0265007600482e705d204541b382630be6007c037881102ae0c2432b873b0d6e1acc3ad874f0e8a425429385bf003a0a34152401d84f6018401083fb0522204c2a9801c80df17cc13189c30faa1bdc37686b71335007e2f9875d06220f240a7841d21260c1c1cd400985ce0ba408a836700121b0432b873b003e01bc3a488bf03360c54466837906663032037c367022a0ba417380090e76007c360865700de148425d86c10cae420452e86a70e46203a037c26321322dec849831702da41d417e401f8cae1b042908525089e119425d845b073a22e43a58613101e29bc00f819b04f600843dc81af077a011e2b38103008e27ac694878d0b460b0c5098f94808f159c52681df146228cc2b1887d08f1007e131909916f6011a004c2e9022a0d9c3e0806f0a46070c00482970bda18b4378870106be055c00f873b062a201411c8738803f17b400f83c907ae266a00fc8b90bda1cc45f7837b056208e40e4919f095e007c29c8cb30ace37b46638e1517f613a4620437b8bda12f47dc866f09710c163ec8a2e83bf28c40688a1f21b629220e1c7c1032e0454131836700de1df400886c90c4e148c1528c310386077c60b865683bf077c8b941c382ba40e41528c31022a098c3be80070c4e0b9c17488b90386014423a83e30609070e139860d0f52070a182c2e90206))) (q (q (ReplayFast.packedGroup 6 0x48409f8ab9073a1d743b081ab1461065623282bd0c6617b433788db1f7211440ca82e9098612e41178a14832b0bac00481210646065215ec5ed11b60ade17384b70985089663d869283e72a9420182c5193506c63cb822482b3056479f418b94fe2d745b082d315c903b622784af0979038e071805c815f12bc21c40239dd202bc0908e7303163c1c0918e3900463c642238657057a2bf41a1818b1e0e12745a98f168047008c6498f130bda1cec09a866f1071008e15b80af0d82195c25d81211ce6048c71c8125022a3ba46498f1901da0b0c16382c91de23bf400e81b111560b843818011004601aa057cee903163c1c0f98e3905e20d0c1798e730796195c2638cf5087e0adc17581bd1e263c6402582df089e06fc7848c6300b2163405789d085e73ba417985ed05910bce77481f31c723c64076865705e60b0c16382c91de23bf42e283b9119d0bce0f98e391dd203b417582d705863bc2178c1f31c723be415082bd1e3107ce0f984c685930b0c46d8ef0857b3be414980ed1dd107ce0f98f0708c63c4a0f9c29507fe3c4c04c81f283172f8478940ed9dda186403980ed031639cc16382c31dfa3bc432386711e0e111c2c583df059e040c108418b8c3201cc02540ed8c3201cc0258e73058e0b0c77e8ef111721c4478b849d1e0d012e090804b098e0b8c15240af9e0e178c30c8f17006a01cc21f8c93082e17fc02c846d057a0b24040810301da39cc11480af084a412c42888b7113e10248d2849708be1b6c785802d0cae1b0429e8757048641ea076c49d15fa3ba2057c059006a0b2404080ed094a3be40c585ff018647947858497094e02bc23886e30fb90b2602c85ff0bc61f143e6904b10b610945f5889f094a39cc24b91e51e150af602382e2856f119478942ad8c8a151420c8a550046137c12085c70eaa46fa11ec7f50fe212e43bf823c852317b430386350c12053a145c237045e083209bc28b026e3f3a145c28b1f8613a47da428ba04213947d842679f563e9c7d18f9d055a3e92079c0f30aee27b20a9c4f1007e054c731840a833f17cc0cf41a98bda053c13386348087010c0ad83bb06d60c72021c04302b609dc37e82a30351010e12e815b04ee0dcc0d49071176a45bc004804284ef14940d2427385ae0a92133c7010de226e2131ca9717362e7c693896684b71eac126c26707d905864ed8160847315c43e142258cca0892102c6b706d21aa2096c6510d91025e18e83150092025c1028009025908d65639034829b190c3e840758af61a5a005c00b00ea053210ec4f508d5021617a81890f7e021210cc50320f5084617583e90549012e0259105141608a4506868883e70b8c0cd41f1808a06744f441c790de037c4ba86568087010c2c941c58d9a1aa20dfc99f098d06f617581b785ba0a92044c0890021068e39d89191f7d024e3c3878f17e62902047c2eb011b0dbc67a406f8bd247247b840618b1a1c8c3d583c50ec5007603080b7003a0184263401d8be617b43868061003a17d42e3808f07b6195c34984c3005a1d2c3ab81a308da06dc04d808d012601bc1f58268836f339c414829518c1068e26183db034610b4215821d054905661618f84811f195c2f985ed0e1a018461a802c80df1d2c2e585c7038a155c2ac84b3096229f448085130e0501862fa85ed0b8a170c091808f02420b9c152827b0042018425d846d15c2195c854846f0dae44445f78ab880c3195c02d85ed0246023c152827b00420b9c09281210be61c34174801d0bea171403081b7064e338c618846f0dae08ec5f7806e80c317b4152827b00420b9c2f980090b8e170c03081590522004c10c40618be617b438680090b8a11bc3f386e7004e018418285b7220e263c57c41b78bda17d436e41aba0f61a620c3cb0301a2288a047c1230be60824023401d803a195a027c123008d0076047804f171a013c0e385f30bda172c2e381ab047206f40df812303e2323c0c3801d02be107c1bc41ab811e013c0e3825f078e08420acc2e70f35023e09081c6809f071c0908657038e06dc04381590b96057c04785ed0be6082445c85c30246195c02d80870e921d5412f8c0d009e07cc41186390e1a06ac17387c9054907ce0f98047062907ce19a8c96836f195c45c81c704be17cc2e3823903e630345a9831b065e06da0e3c0b7038e33d432b41c78be617b438685f50b8e195c26384c3005a1d2c3ab81c7054a11b48d182eb051610ac10ec28907ed071e32b85f30bda1c34263802d077e130c0d18295034f2e3c17541a58012131a0d1c453098d05ee07489f28223044413b417392ca1c7c3908651130d05b63228cc882bb12b423f413b82762c0c12989c68277096c51f41338012087208bcfb315fa3cea034c6fb08ca01a2083c621142d03ee218851a81f3116c17140b786c2131c17184c30ce219142248370812b00b4263406f812a26ea023c3690039007e677815c803b0a8400e830b0e760d8418083530242007c0ac815f05ce023c32b86c1069e0a4c398805b008e07f440c81ab0a1a2ae2023c6e908ea097c39d821105b608b40e0849300a2423402386c5064a05fc08b8736808f11d400481030df22a8c3c681170c4608d200fc361003a0c0418583530242002432b813500b6237400986e905ce0d3c1489095022a049405b8ab90cae06ac3aa86e90012) (ReplayFast.packedGroup 6 0xe7447841df952206cc53880f106fa25140e7857901960d940ef859701be3ac20efc3650d6e10820d9ca9121b60e7407883ad073e2a5c5368a910d6e1c945df8c1682130df4175844d15222a5c078837d128a2a4c26689fd008629b40848bbd14e104261be85d7128903c6078837d05d503c6549826513162a441be89451772229c462865b1146230c3f78a9501e20d24532833d14da04244fe8495152e19e41d387170dc21602084c251019206cc1d281090312078a078ca9304ca262c548837d128a2ee4453865b114a238c1288a9505aa00640f489fd0192133489b8a9706c22a141e1802d0d3e1aec35980f10dca0a6454686bf0d8610ac1ea81df14c907a65498a9106fa25145dc88a7118a229447182d5152a0f0424a8a9703d21dbc372869f005909965498a9106fa251412c826505aa2a5404d836d10ce2a345dc88a51146229c447882d118623142268a970cf207a4266861b0c3e1dac32f89fd02b60d5449b83c12126083c53281630aba0d44490876504e21b8419542d594f22a5416a8a90870f229c46286210cf10b56549862106fa25143cf82d522510df6173836a86f72444120437397ce27721b5c3731522436c1b5437386d60eb454b83ab13fa0dac1ce839f14da1c9400a916a86d70ba41738a7086bf1cec175866d02d10b7e16f82ea86a7280c49642b79e6e3ce42998f3c8043008415b40b3804202ca156c021055906a601081a881c70084071419f8042067a148c021052108d601082348173008405c41a38042068a0eac02103a90d3e0108812869b00845fa4333804220020fec02103f90cc60108c9682c300840b0432f80423222033c02100cd0cb6010843a862f008432941f5804207d2182c0210e0d0c06010856885ff008461642fd80422062179c02118190bc6010862a857f008449d409f8042027a158c0210e050a6e0108bee852b0084367427f80421bba08fc021023d09be010872884d7008445d424980421bca122c0210d1509060108694823b008408e423f80420a6a11dc021048908ce01082408463008411d421d804208ca03cc02100f105460108150827b008409e4131804204c2072c02101c9017e010805e80bb008402e40078042001a02ac02100a90046010801084230084481408980420222104c58d182e00b2086c251021907ce12a824914710746010825d0b29072600a80de838700842f686f50dd618b412285c91335069e671851921510656010883882ff119c0b7c01d1f51046609184c681df046432b80df098e02d414f82952256114c2618cf5034d011e0108046813b1cec366861d19d623ac14786b90d62242a040c0cb0af21a1c2d5407d8d8a0b6c0bf82bf1695015e02b88e9132e0d1c13f4057944e2782015c0210eb60752010c02104f600ac02b81f30549015e10480570ad500ae01580570be1018e1a6867f13a9015e015845b041100ae02b829f00c600ac03e8bd1047e08c41ed819505862f5a031c057005633ec14f8bc680af07cc0e4402b856201f4015802100ae02740b780ef19f6315462d8c23088e09bc1858c2680af00ac031802100ae0ac401a807300fa09ec0e1844703a2040c04087cd10b60a94185830d0f8e317c10e8cd083a300ac03e8073004209ec1ed82108387332c16191b31a3901f68d9807d0056070c0108057056205bc2018cfb18aa316c2238cf1090d070e8d981c303a22f640f9c123234507468d9829f17ba2f441608bd6838701f40e141c9805631e20e1c34302de027418a407d818601f40f9416f99f60742015c209005611940b791a280570a8401581c30d8223320e1c6fb041101f61638aa4805701f467d82b1047e08c41ed82a32346040c0158c1317a217b40ca88b91f52326c6638cb50d8a070c1888cd0838718f401080570bce17043118851087e110c826820919622eec5718cbb094a140c0e4402b854633ec8d18103056208fc11883db0bda065445c8fa90386074462d8c4f187a13bc01541c380420b0c60e8bd71a320f7c21f84430412342c30585430df6298c690407d8562008411f823107b60a8415180ef038617ac16191a3020617b40ca88b91f52319c5eb8d0117a6346402b818909e201f20e1c02105462f4402b82a11946317c60080ef19f6327c15883ef047e08c41ed81952346326c081826b0f8a192a076c44f01da149c13b852881db113c25e84b501da140c284843103860bc429782f305361cec3a3858f0be6156a179c785161a1fea178c44f0349070e0e187fe85df13d42f382ee85c30f5433442d99ae603b46b342b389ea0aca164c7a31a050ace2f381290d0a0aca15fc71d145105560aa8d4c816702cc08e85a6857b1aac85a847a857707a43cb902c856f03540f7890d0239071e00a81c6848733ec52d40af88a602ba07dc6d301f508b600a859283db191c858416b82d60cb20d5c8ef06610586121843a810f1cec116404f85b2013c01184e71db9013e27284f31cdd005600a801b803a236a00ac2e7002a46cc0be804e802b191c15d9111002a05f400488dd03d90056004864704ea097c32b91b305ce457c15f82bb222221ec0438011002a006c1df8975200e206417b850d02c1065632391b3112905f62f988da827f17b446d82b708ca17b446d813f05d633d406f83c3157104fe2328297032a05f42f688db0d820ba422e8115024a)) (q (ReplayFast.packedGroup 6 0x13942684039807201746c385a10b3e0114623842310ba368c02c812399ca0a745f1405184ea34241618cac808b01746c38d9d0246011402840398bda368c656803904f1014609c84df00ba361c2ee87270c82437c0ca81f11b4611145f140458b42167c2fc842900a201640228be2824716742cd812317c607c40e78bcd0b11048e2d0859f088a01643028da280bb4684281805d0b9e17542e385db086a12d4120852681e30194030800b0bce048c0c9840709d213bc0c180b51bde1cec07886c11c2246842208dbe830701940bfc4c700121f8417e412380ca048c39d80f08247005c0058065006e303c09184ef18a202142748c450bce167c2cd8c5702fe2f242238b450a0630e448784c7008e30a20bfc19d0ad624ba091c59b124e2d040788c57088e131c0918bc882d7123c60a406580c243a400b800b00ca365c2f38c910326312a032c00b002e43a403080651b2e36e462585e7080e110c2208bf705463812032d0e91b2e002c00b803700c2019462540858eaa195a032c5e7003a064c2748de9190e195c33787550665018601b90e90232005c0058c3f1b1631f40308dad1ba600ec39d80f11bba02142238bed00ca01160228d3c810b167c2cd8c5918e62d12030c1190016005c61f90e91b1600dc63e80611bb2166c042817f0e76359c0788ddd08822cdc06682c512aa005468740f18bda195c09a866f01c5021608c8dd280c316742cd85c1093a13bc42888572096220444e84d10b0e37340e780611b5a03c45f681f1030501860b784ef0b82214444084d11b9a1cc46e9805d8c7e468201bd0e90232005c005859d0b3601740308037010a362c27a816b1b5a06cc6ec85c1093a07220d9c8b905b2050e1638cb6810b002c00b811921d2018402e85e10366050c2798d9d1172002c00b811921d201742f080610366357404282c51a11050e02e85e100c206cc0a1886d0902126c0e3414380c201742f081b3113a050c0e3cd9d117235741638cac828716742cd849b1875018602e8c33187e01844368c7f010a3082030c59d110e337c622889d104e1fe446084f5007e05ac61c86570d821cc40308c51117230bc1598c251896050c10c405d838e315c2f688f5026a19bc321805d1895071e0e881c703be37720e4c1c910ad077e2f688f5026a19bc321805d1ba5074627a84f31b4636746cb85ed052206a437881350cde0bfa0e3c1c70bce064a0e3c0a3038e368a0e4c1dd1909071e2d0859d0cae23d439886370836120c36d83e710d906ce27a81928233191400b800b11ea3ea42fa86570e62046462b8da3199a05bc70888b9058e35f20b7c59d0b36170424e84ef10a90466005801702de3ea42fa83270b8e167c0d98c33195a361c0e3811917c5071e01c811b0206131a0d9c1b3038e13bc2748c45197a37bc45c82c71ad9071e0e48c39038e30520e4c03b02d636cc62c844702322fa20d9c2ad036630e46288c1509de071e020816a83670ab432b87310b3a166c01d81b302d636fc2e0849d10a906ce1568645016a42342a784c701ee049404441938932120479784e08307179c01d840b10a241342408dd282ff1d8463e82070b2d05ae2208d4d02131eec62340178242005a030c59d0b36125c2c24017802e008e06183cb0cae1dc42ce821b044e1da42cd864917561f744b54017804647946318c6918ca005c32b86c101be01841758c6105120a4c5e240b589de13d4645402390de005406f8085038e195c0a38385071a0822005c00b0046180c62e4085802a131a011ccd30586348c00a84c70017002c6f1802302fe3022011c02302123722011c0231c3a334c21f8c470c4a2192011c00b1f72378a005c1831b52002c70e846908a217b46048dc901e2218443588db18fe348a005c16b18ba10fc0058c0908a602d46e48d23188e411c63f400b830636a4669843f0016348c63f904d10a2112c16084971b0222e470b400b99a6060c6d485eb02d6317421f8015039208b417181cf0092355c01191ef001602120c1c16b228231720b5ccd3087e167c01c816b1b5244fc224845d1812372470e8c470236218443580cd090105ae2f58406828f1dc42ce821b044e1da42cd8b6b12d623dc5d54109889e382a078c5a10b3e016422184228123195c36086b7078e0de2046cb1f0cad022e849873b0122022c0e8405f86fa2514084898b04a203c400c808d028e29c41a28a650d9a2a4c0b586190c5a18c40c18a9700be197439a8a90830705ac30c8a9306fa25140a38a7118a60d020b5c14714e20234084898b068a29940788987152e0eb40a38a7121b62a420a3c08d0686051c67a89fd06fa2514084898b04a203c454986b707862a443d180c909f229e431986a9191e2ee42ae88a309560b243f78189043e07920a3c0f1177a27f454b8a9315220df42668944811b2a441be89450212262c0468a79028e2ee4549414780f6094445288a70fd2196c0c982230219023654880f1036629c41be89450212262c128808d0a3e2a340b381df0b56214c45288a3111e20b43f7818313fa051c064881d14da05ac19e8a64830703c41b7818319ea2a5a0efc0f103be2ef44fe41df8aba03c43d6857b0aca2a5c54787230d6e2d42046ca7f01e206cc53881df13fa07a40468a9683d32a440d98a710aee060a0f1c14503fd060e07887ad06fa25141b781831526) (ReplayFast.packedGroup 6 0x3612e820d07e208dc045400b8bde04c42ee40018016000409085f31f52008a005c0510b42166c0058b550b36002c5ad859b006e005c4b784bb0012271c51c8045001a000434f876d04421da43f6814b16e62c34643400b800205b40054045801a00dc0ed81e11915005e0068051042600042ce859b0be61d7432c8a2d0c8a437c0058b6a801b01640228001002e1a44840805d00b216842cd8b55123e0194872800d2136192411b8089097201a428782e081131a4403fc6bb053101a611b85a10b362d5400086910972143c8d085370ea635ca006c59b00ba016403290e515ce2d6c0a280010d3e1db4110821b0ed22dcc00680650b36247c2d08b5500ba016486f878100fe01a425c407f8002005c34890810b42166c5aa891f00ba0704032843108f901962cd891f0b422d54032859700d2000400b8691210216842cd8b5500ba01942cb820716e6157402c81fd0a22339c1848a8119722dbc0d88ae680d303fc07e87a080cb1d6c000401780ba01640a280010b362d6c032875b028a016402e859b16b6019448f85a116aa005c00087fb0b2e1a3c395823d086217cc2ee4065992a166c57380010d3e1db4110821b0ed22ec42aa8b73001b003451c405d8b3a166c02c804516d5002e0058037093212746ec4045801600dc0008499093a31ec6ec400d8752079a005c00d000210340054031814e17640e1841a801b00046cb81d50eba35742f988db15bd002e0008c7b001a011403280890856361c01b800b00d231d41098d970002119c2328be31b46017443287cd006201fa044c4c3006e002c006806500d216742cd85a1170e070463a80010012026429f89d317c6062403fc30d1a7d01a663a80010b42166c03f8069148901fe000859b00fe28e4034c1dd03b601a46ce407f8976166c1ba404580ca00dc2cf859b008a29442de84bb16ca032c4b44045808a16742cf859b1746163432b404580ca003400580451b3901962cf859b168a002c0068c75006e166c032807f1b3a0774517407f80ca166c000800d001631d401b8a2f03b601a66378d5c80cb002c0068c75000216742cd806500fe2d1c2c68d9700d2368c6c38c4710ca202c17a8cac80ff00040768d9680cb003401b85a10b3636740328b3d095e362c24d8b3680cb002c1f880010b4216742cd8b47167a24741fe81c1110a083411785f309120a642e680fb09721e2c297854d047d01162ae8213073a1dc42ce859f0b362e8c2de81c1097608345d4896904c22e2c590400d801a019422d8cc308b6112403f8865008a36e203fc45b08ba1894702406588b600042fb841317ed00366408000801700dc000800b001a32b400082c7058635740548d08801b1124006400b8002002c8198d868017000403280890bde002c03f8d8b0c8a46fc23b87450e9e1cec07289ad07f6297425882448017002c0228122811301946d18c47000217cc03f8fa91b1501fe000886110d616842ce80a30902120c24d863708ee3672032d033000101766238045180500de0008037181e01748198c3280bb312c01b8c0f000217cc02e80650eb61d143a78c5109c6311489785050cde0152032c1d50001017600085f3006e303c2d0859b00ba44bc348850500ca1d143a780550e760a645be4065806e303c000912f0a0630e42cd8069238e315c28f8441168101760008037181e1674622805d02d62144440827d0612309202ec0010be600dc607859f00ca30fc322805d00fe1d143a78a5d0e7612c43688295048a015455f830907f618541878c2518360c84614407f83ae0002032c001092e00ac628405982da000201bc001189600dc62b846500d21bec0cf40379896014462880371872019461984f100b10196000845b190100de625805118a20004227803709ce13c46228c330d22140c809910e806f00dc5e48c4b089e0144628800100ca32046194065888e019201bcc4b00a23144000859f239a30cc278803716b2214444084d3188a140c5ab40378002473461985a10b36125c01b40658b422ccc59c8497095e30fa030c0e50c690176015800080b31104084807e806f00dc61f405198f60002022c5a10b3e307a01bc4af16f9005e2cf859b16c9002e2d0859f0e6500060058017006e10fc02880450bce0164000803b080e31646e686451f7219546fa801d197a113c6d98c47209623f2000c43f0b42167c62284e918b21344000803511062f2442f8453084630e202cc00b002e00dc028804500b2179c2cf86c100ba0b8c6148c4b08ca113c2338c571872243c5e4405d8b4216742cd84bb170e2df42778125022a312c628854901110166005803700a2011400b85e70b4216742cd80590c8a1b0432b86550e6200740b7805d002a12ec07b8b8716aa02f42a280d116fa022416d8a4503f602d202ec6450caa0074233844f11ea167c17181470a8a38446df8bfd121e353a02cc00b00a201142f38037087e101c32b873102de37643b081431acd014601b845b0bea00dc0288fa91ba5014622e8449087e36e42fa84130b42167c0288c4708460164601405190c221ac63f801b1a2d01166cb80370016167c232844f08ce368c6c38be30bc2243c69f804701f100e609e834d211a14142a38054806f43a40788065001604640308017186600dc63a817f1b3a126c240887110da21a44058887113a217c02880391b22)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c02e81c5016100ee07e875b00ba189c07787610eaa1cc45a986e90072033c7d68fa7017e3e8c341803b02a9033e3aa875b00ba03f43138b53007205140e280ef0aba033c3e58c770a4a039403f80cd128224e439e892a81cb0324068895912ba24c44ad81671131033e37480c301de1d843ad8731002a096c06780d1048e0b145a78f7b09d23dfa067c0c300fe033c12382c51ef63dfc34180e481ff00b43e540fd8ec21d6c293852b001200b2069ce771d6a034c18e86e91d4d0396274815480bb0174232803680bb1d543a480e50bda017431a40ef804e10fc26380090a5e10fc07e843f0e92017602e80ee81fb1d6c38686a904ee1f82077c079004f009c72480ef01f9016601b84c6804f03f430180271f9203f47dc809f01be114432b8cf500b103f679d8eaf058601c47c04027804e030607490e8804f186403980271f66111c7d48fbd022e126424b8eaf01823f1a030c07900c103ee0a0889081f3049c0e9810e81ef1954261864519cd027e090809e81eb028c2ef810f0d5e049a04fc0990976195c00e866f01ea1144076809f056103d604c80e908da007432a86450cae03a401b813f0242226a074c0850cae44fc05b80e90eba011a074c01b22822ae2055c31f1669021689f81350cae006c5068a0b08ba02142f2822f142a06f2042c45d227e45045438a0d003a0b9c3748b630c9a2ae43ab80aa806f00dc04c8c7b008e00dc45c8085001203a447080ed802a2ae2074cb530cad027e15282e701d1021e3748b52810b00dc25d80150012157412f80ed003a22e463d80850cae04d4337873b049a42941ac8421010e0b9c08a809f19c203c6004820b06fa158c0d083d1172e03d45c840ed806e026463d8046806f130c32b8c7b01ba00740428655006e1b2c337864508420b8c07685e50202023a076c6550c8a19bc04282e30bca08d411b870481d342a428781a681bb089432b40c19172048430183cb18f6195c016858d0fca189c3868c63037a06fa05ac0c11cda02d477240c18cae0f2c00bc019002d02ce0bb80b2817b148435a40b5858601c47774041807600d40208e228153021c35b8343015202d40e286a90d8e00a404783c706f202ee895897505f60ad4584827280530b9c04383430d6e02d405486c90f52301c0e28cf5078e429460b80150aba44ac25d802902661b5465485ab114a223c05d8aaf1646132c59340bb89921162014c0290f861e0c387837313320d1455d8a67159606e455040298cca198c014836a816b02a431980868153021c35b83430152027438640a9810e1adc3d48343015218b4318870b0d820d5c36680b1a2560242054c7a9013a18c4378823b0ca9027635b87a9125d021e1e38087013a131a010c021191d021e0548343078e0064058808705e60cdc05a4087878e1cec12f81bb191e0ddc5d9821302be021a058c019078e02a41a181750176323c058833e817702a41a18019078e0bcc18a83350f6a17445a940b590561ed40fe40b18e7605e45e540a9868633d402b834319ea049c08783c7064615c411c85a90cca228c051887305ce24b40668401013a13aa053d13d0b55028e19489831309027600c802c811715cc4e04089853e011a03fc089143601fc1558a3880ff01fc0448a1a80ff0d0c03f8347069628144b98a39001224f41ee8a3b21b62ee41ce8669114218741ad905705120a9c83689f880ff01fc1a18a3901122c0203fc089143601fc4b98a39011628141a282aa81130ba449e8a39011228ea045c07f12e607cc0458a3914761e8c172912713f1022e51e8a391436436c1ce809d0cd101fe51c807f0116286a03fc009098e28f451c83dd13ea026c292863308420c44837907106120e5c03f408b9476002449e80899a4e0b944fc407f8cd2436a038c07f0cae457405d801505d6191c15c87ab1126005403882eb00ff0b5c00a801b0336131a038c3850e4a191c0f6801504ea05f43b184c7003623d409a8693122206fc172864e80d33e6c77182c31ed501963bc8787047623d202ec4bd0cd623d202ac0e9049216d415240498292015201ec03d009101560b0832d04660764282853680930a1440487e3100622042398cdf0ade209201bc23b11ea0c1200cc0190e8a1d3c01085f31022015200cc74f0eba006469682ea80331d143a7802100aa17cc3598018804317cc46d875d0eb600841099033006e022c8c990230d1a1e1c3a2874f0d6e01740b6804900fe06fc8118fbf0a2e01a4032403780421d743ad825f0426401c18480092046005404591931f7e1adc39881cf02da40cc03f80490dae0224586830f013201c467a827b00fa0b6c09d832307ea00dc13340898112145a032c433097901263ae852b15710086346875d0e761d6c35b806503f207bc02480a30226047401081a3026a1b62051c065009240cc34687870e7617cc3a2874f0d6e131c261822901ba298403480b080cb04842f988db0eba1d6c67486ff0d1a1d3c05182eb06be16641448064814709841f681510c1e0b8c301408b8be63ea43244089886610bc25e407fa0460304109873b0f4101a61718cf505d616641448c4d00cd01961218191062501763ae875b11f5016609083710985014609082da80330b3c00c866c800300041e9404580021f3a01bc1ab05560e7c42389a315ea33e455040238d6601fa00bc3c70639) (ReplayFast.packedGroup 6 0x1fc46985750415011e04c8047002a025c181875d0e8a0e543ad8019012a026425d805d026a0afc0b6805108da01b404e80e1012610f42878bb0813b014404b875d01d9024e06d811e80a3025c3a2875d0eb6024c13582bf0be6195400a8019001214ac2828c830ace014204bc5f30e76053c31f827f0d7902561508465013d02460908026806b00d408d408b8072323a043c00901ea0c8a042caff16be22345ad407980b605ca03ac3bb0c3a0bdc459828f203e1cb40884073800a1d8a035c2e500bd018e23f871920cd005e0ad8367002d012e149829f0542012a030c15b13e9017622d80e880b3093c03a404f869e0842026cc191669012633288df19fe030c2ae84d8807b1e6446c403b807a273401d89a9075a012401d89a9213a271a024c03d139a022c4e3403b938e00f44e689c905d224c401d899d074e454c4e0403b938e00f44e6808b138e00f44e689c905d224c4266807f076e00ec65c82ed0092262413082590b5e21e459f88a50ed6198c4168bbd067a24844df89cb13260404370832b02c6029201dc9c7007a27344e482e91262133403f8259138a03cc38a8921177a00ec4e54049938e00f44e689c905d224c4266807f0cca0fcc1698cff054e26746b280f280830ec4127857b167e1dac624403d807a010201fc3ab21b500f61748931139200f44e5879d05ca0d844c48cf50cca03ac8a6807e807b00f417484c6807b00f40278049133900f601f82e9135200fc03f83ab097600f201fc6b7009226744e3803f073a0ee4026403f926201244ce804f00fe1c944e389c9182e00fc171855d19fe21e433286190192262425588bf00e609ca027c72501520efc35b916b182e005401f82e30009012602486b70152271c3d489c1177a0f1c4d490a5138a157c0d0404da1b626a2024c07f138e27042ba89c9074a23cc4988a35213a26a2020c0411382271c4d480a9214601fa020c9a90556271a01fcbe1018100f64e489bf135203144e3403b8d422702017c041064a38f40178e7a8063479432282871f72195c36086550c06007409083cb009614f4259822903ea01ac15840278076013401880270622347a013c031007e26c401d803d00920b0c7c1802702b209b42e040278b82215c46084ef0bd6009c23281a904de1cc43ab86db0de21a8c11d86810e761942024c03d1e7a00ec018803f1362127479080a10cae1b043ae8d1f09de1704428904b209a01242f6801d02b2013c02c8f37236a14c484682b680b317b401e8f3d007600fc4d8849d064e22bc599404f9e7a119c2278e3b1e6a1ef48d684a509ee420479c8a5d08c23cda024c6570d823ea433786551e6e0ac431b83cf236a129429882b718e2141425e809f098500fe2fa8215081e0212018c03d007600c450586570eae012479e85351e6e126c01f4049807604d439d85f5141a282c05a803d05863e0c7be812b004e3dfc22d8048806302d401e803b1362013c2f582c31f0613c426a885b101600c41428d1e806302d41618f8309e207741838f77025212740a984050bc610fc0188158809f26c401d803d1e7a127429a8657007f0f1c03f403b807600f6002865680773a4401d8ea7007a3ad475884ef007e3ea47dc85c31d6639dc0418e27015e2b54754403f9d623ad47538e911d5630ac01f80b51cee18f405684ef091e214442b904d1182121423085311d5a04e434e84df1d4218fc398897e807f3a9c75a8c2b1062216c40582851ced00f673b85f31f523aac63d803b1d620c5c75382c11d4a1d7445a8027047e0c1c8e38ea1030a3ab201dca0d0cae1cec09a80051cee0b0475287570eba39dc75885f51d6a009c22d840f009202d4027803d1d59008e10287e1136d002e261803b20fa08bc3d5873b0c6618bc016802319821914005403b8f561cec01d803f0386067a01fc5ed0e761dea01dc0390e920a34032807900b100e63a48755006e00e401d80090eb624ba01dc5ed0cde018201cc75b0ec2005404b8ab8806f00dc3b080150e921d6c23284bb117e00e40e286c106f100e6004800500521d8412d86e70a56007c36b82f2803f043c07c866300c50016013805d0eaa1d6c04880050e7600e400f80fd0076035c06a80b280771d843608039000a007c07e80152256163467a875b0aba025200fc0050072163401d805d01de1d843aa875b0e62189c603832f0242007a01cc0050b1a33d401d805d01de1d843aa87490eb61cc401682eb0c4e1aa46038525065e007c140822903ee08040bd81510022416c0db401f81a63ab2002c0870eb600ec0588eb500ba3acc2f0809d01de1d843988ea7003e3ab434184e9007200b436d86a317fe164446a80050a62135a01cc5e101320af4713401f816200ec753809d00ba03bc3b087550eb600e400f802c80733a9475a8627180e00e426e80b51d4200fc177401f8ec200ec0588ea5013a002400a825b0dce0e4c33b85fd0976007a058c7610eb6025a04ec05d0eaa1d6c048c4c7001224ba01dc0910eb61d84077875500ba00ec60380ff0d8200543a48761117e1d6c17986d706f102463ad875500ba00ec60380c30d821d842ae8cf50b1a02440048015125e44ac04ac2e7012a045425d81fd126a143411840958a7e116c25d80fb0f6e03c2048c7610eb6025201dc0fd04ee00ec02e875b01fa071404e80b1002a023c05d80908163)) (q (ReplayFast.packedGroup 6 0x2df46308ac100d900ae4ee8fbf05f20dcc01583691d4900ee575871704ae00ea020cb1712c21c5c12b803b0e2e2c5c4b08339108620d41c182a707020bb442288c300060a2c00b858100be0cec34f8b7d0ce600f60b48318801f003c011403b8aba1ab2015c18104ae0f34561837302ca0114082818c8027002c4b08b17000600ac0098a48805700ac0c0865707761adc05487a90e4a0122015c9dd0086008e524800300162c5c4b0801380260002005c06b008e00f452480510006002c87b8b9a80170b3c023803d14920d9401d87ad0e76000c35b83c30056002c3b18023082a164402084db0e5d00f6001803d00a301ac023893f12c2000c3578000808f011c00187ad06de0b9469c8cf500be25341698966808f011c001803d85ca00f2023c0030f5a0dbc1728d3919ea017c57582d3173500ee01d8d4b0086275c1ce8003008e2bc4575894d11e215dc00040478076352c172800300be0b4c131403b80760b9449f8a49000600f6693805e807700ec00182e5089a00f2020c96112f22baa01ec05f12ce25e41da8af08077000c172805f0cca00ec41b8960807701040014017903e2582001cb97002e2c643d3800314960eac01d896317822e1200bcb970006292c01d89630192092c000857905ca029c02f4003800600ec26340038076005c4ef825d02b62e5c01e8b9f008e2c6415590db06860e741cf806115da000c89590bb02e22dec05c854a807b014c01d8963002e277c5cb825900a215743cc85ad115a21342604017972e00ec4b182510302011c58c8017163200045cf803d13f622b2028c05100a7011c58c40518076258c5cb825902b609743d3800100a22e4c2b085ad115a213402983e5173d014e01d896316762f54576405180022e5c0ad825d0382083c0298051173d014e1ce8b9480a3000402881c10396292c5768053172d01460008b9700aa292c0288cd880ab15e42268a431631014e2bc803b12c6032c46383a1089a2c62028c39d078a436c58c40478076258c00080cd05ca017c0758047173e2e5c12c87990aee042a023c05f0076258c0478b97086e2e7201dc03b173e0ba458c804700021cfc5cb4047808e0ba458c404780120f74023403b8012277c39d82e9163200ec36a834b00f22e7201dc2e900762c62023c0470da9012600c8072808f277c1a1837d05d22c641a58b9d009201440238a4a80a3277c1a58b9d04a60d0c39d807501522bb45cf839f055213044219057106a0b441bf827b05da3452024c9df05d22c641a58b9d04a60df41a1873b043e011c525807501522bb45cf839f05521c5c8b084c0808f1b341748b190e76011c14b86310c5a345418082ed05ee2e7c0ae8aec808f277c1298987173e130442588a911fe2e5a01dc2ab172d00de03185410a6630da00fc01f0cad006605b80190796027404440198cae0064044403580322902015c7210e3e04b2007c061098d00060078aff00022602007cb5b16ba0b94174805f1a4e255a000cb5d00562bfc000800912ae0b9402f8035001e036403f83b912f22b9201ac05f0cca00244ab80eb16c2062c8a7807f00922d6a000c02b15fe0d0c01a8b3300760ba44ab8251006e2d7c31987ad082a2d5c0b38bbd00fe31dc03580eb0cca25e488b8001229e2b943eb81af16c2415c88a8398806f0d0c0158aff05d2255c01d8349156a0b9419e805f15ca062c4bc8cf500fd00ae1ee804700fe00dc054802b16c100de01a8b33013601840ad825d006d011e01f8b5a806f218c0cb403596ba2d6c3d18035007619f4453865b006e011c4ab810d01d601aa023c2e9006f2d745ad80350076095401b8957131e0df201bcb5d16b600d401d808515fe26041a28ab50d9a0d0c518839d0f4619f4453865b114a1fa412a807b09f2043421380c30446017c0c78b4f03c6199a01ac43f034900ae1d68a30803f006406f401781520aaa001c6df00ae000c22a803f140e436c1d680170359004e2628849118a211440d884b10ee1f6c1d580c916ce1e940da83f9221241cc64e86790cbe039c04191d918d6127a001c0570012248c22a825916361e745558013140e032400f843f032e18a42bc866110f212ac30f8d030102014c00180770811004e02b80170025007e02b80091246115412c8b1b02ae0e1c3fe40138026115402b800919ee248a009c1ad1636015c00489230ed611545dc88a3114e230c46286790dc215f42d84007808e025404c80090206001c02e84bb013e113c0158657057e05b400c875d04b61bb4373852b09ee1b5c282801f1762159c01a4007808e027c32b8047006e1b0404a801500a21ea43848627180e1b240e28c8f073a001c32284bb129e0ba4043801301260df4167807c8027195c3d480950132002400980548127011c01b805d08bd021e32b8095008e014401b87a90e120f1c647407d94620024373897707660094090806d86e6009a02ac2e700a9001e09a80950cae011c39d805106f617d401b87a90e12323c1ce81c50d92301c31386c1001212ec3098a6f101e01b41de8115024a0cc45b1801311ba001c0e6821c80db00240148cf5024230ac09b8a30806b3f347258fbb006a3ed2028c65705ce011c17480090a56005402883c705361b5c043809080a3195c173804705d200dc004852b0976005418e86e902420b6c0138029010e2374427888900fa) (ReplayFast.packedGroup 5 0xdc4c787670b6d00de4d78621165500d600490db135e00d43a187b2806b002401a40258032048401380230052002417486e7004a436c01b8035975a0d2c4f7402580320484013802305d2004c0148009004a00ae512810f16522cbc483887d15ba3234582402580320484013802305ce00a400482e90dce004c33c88d1119222a440d87fd024e29cc4838adb0552061c16540238026006401c81210052002417486e700b6008c01a802b0d6e009454d801d0c32022c7d4839d113600ec582867911a222a43fe8b028077436c099803794f619e2015c35d02e500960098035136d004e174802900121b9c009895300562ebc52b89ef1652130442588450fe621dc40d8037087e2dbc0688583004900de01480090dce004c4a9802b175e295c59484bd0982212c4208037108a206c43b87f3094a2dbc0688583071e443406384a109460a0c3898c6a805700a4009895300121b9c01584a50076288c596818716061e5c10b8583007a19ec15d88d111921c4c3f988771036230c06381eb09420b343a08c6b050900f633282e714e500ee59a87430ed60b9c5408a9d13fe160c356402b8052004c4a980090dce12f421f802b12a6288c5968b0f030e26cc58187970cc6160c33d88d111921fcc43b881b004900ae173802a802700a4009803b007e00a400486e7002600ec01e82af167e19941738a00807b00f403f83ad0aee013201ec57b075e013201dc88b00121b9c4a485ad167e228c3b58665118600ec1b182e713ed00ee1738a768027222c01480090dce004c21f803d007619f469288a3144a1fbc40d887311860ec42bd805922ae1c4c1d88b05097a034406384a3071e12942508c6b0505004e01480090026289459889b5076223fc2bd88a3160a1fbc40d887301a20096251838f10fe16e2009cd2514be004c0128b76807b004c86d8b308077002440b897d13de3bac4da40298032002401d80290cad00ee00a8090806b00d402d86f10c5a18c417f40358f521adc0048019000e24ba015c7430155008e00390e8802f056c054401394be0eac598400f80e2009a005c121003d001639d80230016131c35b87a9078e0184054836900e6190c002803505e21b22005c00b162e25845cd800f043e448c000400f80162c5c4b0801315d62e6c19c88451186210c41a87170746008c001838105da003c00b85810d3e012c18a401792c22c5c00180c316ce2df438b8339108620d41c182a707020bb442288c30406005c2c0805f0d3e19cc080803c801f004c5758b9b0e2e002c1d18b1712c20ce4421883507060a9c1c082ed001e211c3f48023000601040a2803b00560c2c00b805f0676))) (q (q (ReplayFast.packedGroup 4 0x64152802100520b9413981b7051202f436c80230a1a00440d780270646177c09781268053195c00a800b0055008600c80150056002432b801b003a001c09a86c100160a941728273051202f401e8026803b006404682bf056200aa00dc657002a01943208787057e04d400c802900560a941e1803a800f195c00c83cb19ea001c032803b0549001e00a86570796006c14b801d0c8a00c4817858d000d007632b8019079633d4012801b05ba00cc004401b802a00640cd80098cae002400c801500360074210802b0eae0f0c00a8135006a19bc3608021004a010408091670856019a005c3c30049002632b875d001617cc46d8ab8800b00240024041801203da01fc00901b900f600483528077002416f40398e76038a01bc009037900d639d814c806700240df402d8012023a015c009005900a639d8910804b00241754023801209a2010c0090985004e0098a22803f00cc6db85bb00dd001e00c800701be007c01086a90059005e2d189eb033216ca006c017001a02a200ac009098d004e504834512f5002600a80190242009c01182e7000e00a400482e90dce004c012802b006a043c48385fc806b1ff44c788a7014616dc4628907020e19e2015c127120e19da012c0190242009c01182e7000e00a400482e90dce004c01280350056) (ReplayFast.packedGroup 3 0x2c3b1907d0b2208ac0018d5109b60de2001c4dd21020c6a000c2e50cae006400681c5002a006c00e877f0eee1b0401b827300021d8c45f83788003002400d8657002a00743bb800d0a4a001c5f08019038a0044011804f0db610fc398839d0ec2003c0008013000a000c86d87a3077a2b646468a1e8027195c3988015087e001c0048be1001a1b6c2928019038a003c0008475005e27ac2d1878d1b6e005c00f85fb0472004c2bf8068800301fc000878313d6168c3c68575003e01a2008c0190152003a006c657002a001c00c803f002233d4006802504e6009a008c01500560e7400486570036007400381350d82)) (q (ReplayFast.packedGroup 1 0xe2000c65700021d7400c8003045e41f401b40038002002400d816d0065000632b8015003600743bf87770d82002400c800d0a3e07140008025005a) (ReplayFast.packedGroup 0 0x2a00242338657001204d400d80010bda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26374 : (runProg 6 (evenMask 217) (s26374,get4 s26374 0) p26374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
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
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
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
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h90 h102 h104 h106 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7763,(R u1 Z3 1)⟩,⟨Z712,Z5101,Z712,Z712⟩,⟨Z1723,Z6018,Z1723,Z1723⟩,⟨(R u49 Z2598 49),(R Z6676 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3697,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5477 u102 102) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,Z6146,Z1893,Z1893⟩,⟨Z2912,(R Z6911 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z3884,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1317 90),(R Z5720 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2214 u44 44),Z6302,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3114,(R Z7132 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z565,Z4920,Z565,Z565⟩,⟨Z1470,(R Z5821 u106 106),Z1470,Z1470⟩,⟨Z2367,Z6531,Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z7429 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3553,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z734 15),Z5143,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1786,Z6043,Z1786,Z1786⟩,⟨Z2664,Z6713,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z200 1),Z3758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5594 u112 112),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z6184 u82 82),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z2977,Z6959,Z2977,Z2977⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4621 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1343,(R Z5739 u112 112),Z1343,Z1343⟩,⟨Z2277,Z6346,Z2277,Z2277⟩,⟨(R u127 Z3152 127),(R Z7190 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z611,Z4997,Z611,Z611⟩,⟨Z1503,(R Z5852 u106 106),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6558,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),Z7578,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z753 79),(R Z5165 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1821,Z6072,Z1821,Z1821⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6761 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z244,Z3808,Z244,Z244⟩,⟨(R u22 Z1081 22),(R Z5633 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R Z6214 u44 44) u82 82),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u63 Z3024 63),Z6989,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4764 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R (R Z5770 u106 106) u112 112),Z1393,Z1393⟩,⟨Z2318,Z6456,Z2318,Z2318⟩,⟨(R Z3202 u54 54),(R Z7237 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5022 u102 102) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1538 90),Z5930,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2524 49),Z6588,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z7673 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z787 79),Z5432,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1858,(R Z6104 u82 82),Z1858,Z1858⟩,⟨(R u63 Z2811 63),(R Z6851 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3858,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1168,(R Z5665 u106 106),Z1168,Z1168⟩,⟨Z2135,Z6252,Z2135,Z2135⟩,⟨Z3086,Z7031,Z3086,Z3086⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4885 u106 106) u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5801 u102 102) u106 106),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2350,Z6498,Z2350,Z2350⟩,⟨(R u118 Z3223 118),(R Z7262 u82 82),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z691,(R Z5040 u106 106),Z691,Z691⟩,⟨(R Z1628 u24 24),Z5990,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2543 49),Z6626,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z7718 u44 44),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R Z7808 u44 44),(R u1 Z7 1)⟩,⟨Z717,(R Z5123 u112 112),Z717,Z717⟩,⟨Z1736,Z6027,Z1736,Z1736⟩,⟨(R u113 Z2622 113),(R Z6686 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z172,Z3706,Z172,Z172⟩,⟨(R u84 Z948 84),Z5483,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,(R Z6152 u44 44),Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R Z6916 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4130,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1324 90),(R Z5724 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2223,Z6311,Z2223,Z2223⟩,⟨Z3119,Z7144,Z3119,Z3119⟩⟩,⟨⟨Z579,(R Z4957 u102 102),Z579,Z579⟩,⟨Z1481,(R (R Z5832 u112 112) u120 120),Z1481,Z1481⟩,⟨Z2372,Z6536,Z2372,Z2372⟩,⟨(R u127 Z3258 127),Z7434,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z741 15),Z5147,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,Z6055,Z1791,Z1791⟩,⟨(R Z2673 u20 20),Z6720,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3762,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u22 Z1025 22),Z5600,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1990,(R Z6192 u82 82),Z1990,Z1990⟩,⟨(R Z2989 u26 26),Z6973,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4711 u112 112) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,(R (R Z5747 u112 112) u120 120),Z1362,Z1362⟩,⟨(R (R Z2290 u106 106) u112 112),Z6410,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u127 Z3163 127),(R Z7198 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z615,(R Z5003 u102 102),Z615,Z615⟩,⟨Z1510,(R (R Z5857 u112 112) u120 120),Z1510,Z1510⟩,⟨(R (R Z2475 u40 40) u44 44),Z6567,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3291 127),(R Z7638 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z759 15),(R (R Z5174 u106 106) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1845 104),(R Z6082 u44 44),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2738 113),(R Z6824 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3827,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),(R Z5637 u106 106),(R (R (R u22 Z1099 22) u24 24) u54 54),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨Z2083,(R Z6220 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z6996 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z463,(R Z4831 u106 106),Z463,Z463⟩,⟨Z1404,(R (R Z5783 u112 112) u120 120),Z1404,Z1404⟩,⟨Z2328,Z6472,Z2328,Z2328⟩,⟨(R u118 Z3211 118),(R (R Z7243 u44 44) u82 82),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5026 u102 102) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1550 u86 86),Z5955,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2528 113),Z6599,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,(R Z7679 u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z810 u112 112),Z5441,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 Z1863 104),Z6112,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2826 63),Z6880,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3863,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5677 u102 102) u120 120),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2144,Z6260,Z2144,Z2144⟩,⟨(R Z3097 u44 44),(R Z7052 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4890 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5806 u102 102),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2354,Z6504,Z2354,Z2354⟩,⟨(R u63 Z3235 63),(R (R Z7283 u44 44) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,(R Z5044 u120 120),Z695,Z695⟩,⟨(R u88 Z1643 88),Z5995,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2550 49),(R Z6655 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z7727,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7837,(R u1 Z18 1)⟩,⟨Z721,Z5130,Z721,Z721⟩,⟨(R Z1761 u102 102),Z6032,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2633 113),Z6691,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3722,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z969,(R (R Z5490 u106 106) u112 112),Z969,Z969⟩,⟨(R Z1920 u102 102),Z6160,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),Z6934,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z380,(R Z4334 u102 102),Z380,Z380⟩,⟨(R u90 Z1333 90),Z5730,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2230,Z6326,Z2230,Z2230⟩,⟨Z3123,Z7162,Z3123,Z3123⟩⟩,⟨⟨(R Z588 u44 44),Z4981,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1493,(R (R Z5843 u106 106) u112 112),Z1493,Z1493⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6547,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3263 127),Z7444,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z745 79),Z5156,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,Z6062,Z1808,Z1808⟩,⟨(R u84 Z2688 84),Z6728,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1043,(R Z5610 u106 106),Z1043,Z1043⟩,⟨(R u104 Z2006 104),(R Z6198 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u90 Z2995 90),Z6978,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4742 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,(R Z5751 u120 120),Z1381,Z1381⟩,⟨Z2295,Z6426,Z2295,Z2295⟩,⟨Z3177,(R Z7227 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z620 15),Z5007,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u22 Z1520 22),Z5879,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6578,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3317,Z7646,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R u15 Z763 15),(R Z5179 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1850 104),Z6087,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6833,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u22 Z267 22),Z3831,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1150 u24 24),(R Z5650 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2104,(R Z6230 u82 82),Z2104,Z2104⟩,⟨(R u127 Z3057 127),Z7006,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4857,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1421 90),(R Z5790 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2340,Z6482,Z2340,Z2340⟩,⟨Z3215,(R Z7248 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z677,Z5030,Z677,Z677⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6610 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3370,Z7689,Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z139,Z3670,Z139,Z139⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z6126,Z1873,Z1873⟩,⟨(R u127 Z2850 127),Z6897,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3873,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1256 u26 26),(R Z5692 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2154,(R Z6274 u44 44),Z2154,Z2154⟩,⟨Z3105,Z7081,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z544 79),Z4911,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1439,(R (R Z5812 u102 102) u112 112),Z1439,Z1439⟩,⟨Z2359,(R Z6514 u44 44),Z2359,Z2359⟩,⟨(R u63 Z3244 63),(R Z7338 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z703,(R Z5052 u112 112),Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6006,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6660,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3454,Z7745,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7850,(R u65 Z22 65)⟩,⟨(R u15 Z728 15),Z5138,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,Z6038,Z1770,Z1770⟩,⟨Z2647,Z6700,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z186 84),Z3741,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1004 84),(R (R Z5503 u112 112) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,(R Z6172 u82 82),Z1931,Z1931⟩,⟨(R u113 Z2955 113),(R Z6941 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4362,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5735 u106 106) u120 120),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2238,Z6334,Z2238,Z2238⟩,⟨(R u63 Z3138 63),Z7171,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z602,(R Z4987 u112 112),Z602,Z602⟩,⟨Z1497,(R (R Z5848 u106 106) u112 112),Z1497,Z1497⟩,⟨Z2401,(R Z6552 u44 44),Z2401,Z2401⟩,⟨(R u63 Z3267 63),(R Z7479 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z749 79),(R (R Z5161 u102 102) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1814,Z6067,Z1814,Z1814⟩,⟨(R u49 Z2712 49),Z6747,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R Z5623 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2029,(R Z6204 u82 82),Z2029,Z2029⟩,⟨(R u90 Z3006 90),Z6984,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4755,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R Z5761 u106 106),Z1388,Z1388⟩,⟨Z2303,Z6440,Z2303,Z2303⟩,⟨(R Z3198 u54 54),(R Z7232 u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z634 15),Z5011,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1530,Z5914,Z1530,Z1530⟩,⟨(R u49 Z2514 49),(R Z6583 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R Z7655 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z767 15),(R Z5188 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1854,Z6092,Z1854,Z1854⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6842,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R Z294 u86 86),Z3847,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1158 88),(R Z5656 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2130 u106 106),Z6242,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z7015,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z491 90),(R Z4870 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u84 Z1425 84),(R (R Z5797 u102 102) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2345,Z6492,Z2345,Z2345⟩,⟨Z3219,(R Z7253 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z686,(R Z5036 u106 106),Z686,Z686⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5982,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6615,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,Z7696,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z154,Z3680,Z154,Z154⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5466 u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1881,Z6134,Z1881,Z1881⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6906 u82 82),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),(R Z5713 u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2203,Z6284,Z2203,Z2203⟩,⟨Z3110,Z7117,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),Z4916,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1453,(R Z5817 u106 106),Z1453,Z1453⟩,⟨Z2363,Z6520,Z2363,Z2363⟩,⟨(R u127 Z3250 127),Z7423,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,(R Z5093 u102 102),Z708,Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6012 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6670,Z2594,Z2594⟩,⟨Z3462,Z7758,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7765,(R u1 Z4 1)⟩,⟨Z714,Z5116,Z714,Z714⟩,⟨Z1733,Z6019,Z1733,Z1733⟩,⟨(R u49 Z2607 49),(R Z6678 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3699,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z939 u20 20),(R (R Z5478 u102 102) u120 120),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1894,Z6148,Z1894,Z1894⟩,⟨(R u49 Z2920 49),(R (R Z6912 u44 44) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨(R u90 Z1318 90),(R (R Z5721 u102 102) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2217,Z6304,Z2217,Z2217⟩,⟨Z3116,Z7133,Z3116,Z3116⟩⟩,⟨⟨Z567,Z4953,Z567,Z567⟩,⟨Z1471,(R Z5824 u112 112),Z1471,Z1471⟩,⟨Z2368,Z6532,Z2368,Z2368⟩,⟨(R u127 Z3255 127),Z7430,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z735 15),(R Z5144 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,Z6050,Z1787,Z1787⟩,⟨(R Z2670 u20 20),(R Z6714 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3759,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5595 u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z6186 u82 82),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z2986,Z6960,Z2986,Z2986⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4653 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1344,(R Z5740 u120 120),Z1344,Z1344⟩,⟨Z2278,Z6347,Z2278,Z2278⟩,⟨(R u127 Z3153 127),(R Z7192 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z612,(R Z4998 u112 112),Z612,Z612⟩,⟨Z1504,(R Z5853 u112 112),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6559,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z7633,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z755 79),Z5166,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1822,Z6078,Z1822,Z1822⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6783,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z247,Z3809,Z247,Z247⟩,⟨(R u22 Z1082 22),(R (R Z5634 u106 106) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R (R Z6215 u44 44) u82 82),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120)⟩,⟨(R u63 Z3025 63),Z6991,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4765 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z5772 u106 106),Z1394,Z1394⟩,⟨Z2319,Z6458,Z2319,Z2319⟩,⟨(R Z3203 u54 54),(R Z7238 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5023 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1539 90),(R Z5934 u44 44),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2525 113),Z6590,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,Z7674,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z789 79),Z5435,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1859,Z6106,Z1859,Z1859⟩,⟨(R u63 Z2814 63),Z6870,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3860,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1181,(R Z5668 u112 112),Z1181,Z1181⟩,⟨Z2141,Z6254,Z2141,Z2141⟩,⟨Z3089,Z7033,Z3089,Z3089⟩⟩,⟨⟨Z512,(R (R Z4886 u106 106) u120 120),Z512,Z512⟩,⟨(R u90 Z1432 90),(R Z5802 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2351,Z6500,Z2351,Z2351⟩,⟨Z3226,(R Z7268 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z692,(R Z5041 u106 106),Z692,Z692⟩,⟨Z1629,Z5991,Z1629,Z1629⟩,⟨(R u49 Z2544 49),Z6627,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z7720,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,Z7812,(R u1 Z9 1)⟩,⟨Z718,Z5125,Z718,Z718⟩,⟨Z1737,Z6028,Z1737,Z1737⟩,⟨(R u113 Z2623 113),(R Z6687 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3716,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z949 84),(R Z5484 u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1912,Z6155,Z1912,Z1912⟩,⟨(R u49 Z2932 49),Z6917,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4318,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1326 90),(R Z5725 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2224,Z6314,Z2224,Z2224⟩,⟨Z3120,Z7151,Z3120,Z3120⟩⟩,⟨⟨Z582,(R Z4959 u106 106),Z582,Z582⟩,⟨Z1490,(R Z5838 u106 106),Z1490,Z1490⟩,⟨Z2373,Z6539,Z2373,Z2373⟩,⟨(R u127 Z3259 127),(R Z7439 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z742 79),(R Z5148 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,Z6056,Z1796,Z1796⟩,⟨Z2681,Z6721,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z212 1),Z3763,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u22 Z1027 22),(R Z5601 u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2001 u40 40),(R Z6194 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u26 26),Z6974,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4733,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R Z5748 u112 112),Z1364,Z1364⟩,⟨(R (R Z2291 u106 106) u112 112),Z6412,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R Z7199 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z616,Z5004,Z616,Z616⟩,⟨(R u22 Z1514 22),(R (R Z5863 u112 112) u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6568,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3294 127),Z7639,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z760 15),(R (R Z5175 u106 106) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1846,(R Z6083 u44 44),Z1846,Z1846⟩,⟨(R u113 Z2739 113),Z6825,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z262,Z3828,Z262,Z262⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),(R Z5643 u112 112),(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨Z2084,(R Z6222 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3050 127),Z6997,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z472,Z4836,Z472,Z472⟩,⟨Z1413,(R Z5784 u112 112),Z1413,Z1413⟩,⟨Z2330,(R Z6474 u44 44),Z2330,Z2330⟩,⟨(R u118 Z3212 118),(R Z7244 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5027 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,Z5956,Z1553,Z1553⟩,⟨(R u113 Z2529 113),Z6600,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z7681 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5446,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1864,Z6120,Z1864,Z1864⟩,⟨(R u127 Z2846 127),(R Z6884 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R Z5689 u106 106) u112 112),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨Z2145,Z6264,Z2145,Z2145⟩,⟨Z3099,Z7064,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),(R Z4894 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1436 90),(R (R Z5807 u102 102) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2355,Z6510,Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R Z7289 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z696,(R Z5047 u112 112),Z696,Z696⟩,⟨(R u88 Z1646 88),Z5996,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2551 49),(R Z6656 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,Z7731,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7839,(R u65 Z19 65)⟩,⟨Z722,(R Z5134 u112 112),Z722,Z722⟩,⟨(R Z1762 u106 106),(R Z6034 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2634 113),Z6692,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3735,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5491 u106 106) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1922 u102 102),Z6166,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),Z6936,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4342 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5732 u106 106),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2231,Z6328,Z2231,Z2231⟩,⟨(R u63 Z3126 63),(R Z7166 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4982 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1494,(R (R Z5844 u106 106) u120 120),Z1494,Z1494⟩,⟨(R (R Z2397 u106 106) u112 112),Z6548,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3264,Z7450,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z746 79),(R (R Z5158 u102 102) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,Z6063,Z1809,Z1809⟩,⟨(R u84 Z2693 84),(R Z6731 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1049,Z5615,Z1049,Z1049⟩,⟨(R u104 Z2007 104),(R Z6200 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z2998 90),Z6979,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4744 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z5754 u102 102) u106 106),Z1382,Z1382⟩,⟨Z2300,Z6428,Z2300,Z2300⟩,⟨Z3183,(R Z7228 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z621 15),(R Z5008 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1523 u26 26),Z5882,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u49 Z2509 49),Z6579,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7647 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u15 Z764 15),(R Z5183 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1851 104),Z6088,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),(R Z6834 u44 44),(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨Z269,Z3832,Z269,Z269⟩,⟨(R Z1153 u24 24),Z5653,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2105,(R Z6231 u82 82),Z2105,Z2105⟩,⟨(R u127 Z3061 127),Z7010,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4859 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5791 u102 102),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2342,Z6484,Z2342,Z2342⟩,⟨Z3216,(R Z7249 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z678,(R Z5032 u112 112),Z678,Z678⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6611 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,Z7691,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z141,Z141⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5460 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1874,Z6130,Z1874,Z1874⟩,⟨(R u127 Z2852 127),Z6900,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3874,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R (R Z5702 u112 112) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2155,(R Z6276 u44 44),Z2155,Z2155⟩,⟨Z3107,Z7108,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z545 79),(R Z4912 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1440 84),(R (R Z5813 u102 102) u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2360,(R Z6515 u44 44),Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z7343,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z704,(R Z5053 u112 112),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6008,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6662,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3456,(R Z7754 u44 44),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z730 15),(R Z5139 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1782,Z6039,Z1782,Z1782⟩,⟨Z2652,Z6706,Z2652,Z2652⟩⟩,⟨⟨(R u84 Z187 84),Z3745,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1005 84),(R Z5504 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1933,(R Z6174 u82 82),Z1933,Z1933⟩,⟨(R u113 Z2956 113),Z6942,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4366,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5736 u106 106),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2240,Z6336,Z2240,Z2240⟩,⟨(R u63 Z3139 63),(R Z7173 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z604,(R Z4988 u120 120),Z604,Z604⟩,⟨Z1499,(R (R Z5849 u106 106) u112 112),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6554,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z7485,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3598,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z750 79),(R (R Z5162 u102 102) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,Z6068,Z1815,Z1815⟩,⟨(R u49 Z2717 49),(R Z6752 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),(R Z5628 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2063 104),(R Z6210 u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u90 Z3009 90),Z6986,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4758,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5763,Z1389,Z1389⟩,⟨Z2304,Z6452,Z2304,Z2304⟩,⟨(R Z3199 u54 54),(R (R Z7233 u44 44) u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5017 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1532 90),Z5915,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2515 49),(R Z6584 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7656,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u15 Z768 15),(R Z5189 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1855 104),Z6098,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R Z6843 u44 44),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),Z3848,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1159 88),(R Z5659 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2131 u106 106),Z6244,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4872 u102 102) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u84 Z1428 84),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2347,Z6494,Z2347,Z2347⟩,⟨(R u118 Z3220 118),(R Z7254 u82 82),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z688,(R Z5037 u106 106),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5984,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6616,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,Z7699,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3682,Z159,Z159⟩,⟨Z917,(R Z5469 u112 112),Z917,Z917⟩,⟨Z1885,Z6136,Z1885,Z1885⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6907 u82 82),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z335 79),Z3880,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),(R Z5714 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2204,Z6290,Z2204,Z2204⟩,⟨Z3111,(R Z7123 u44 44),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z556 79),(R Z4917 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R Z5818 u106 106),Z1464,Z1464⟩,⟨Z2364,Z6522,Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z7424,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z709,Z5094,Z709,Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6014,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6672,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,(R Z7759 u44 44),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7767,(R u1 Z5 1)⟩,⟨Z715,(R Z5118 u102 102),Z715,Z715⟩,⟨Z1734,Z6020,Z1734,Z1734⟩,⟨(R u49 Z2610 49),(R Z6679 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3701,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R Z5481 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1896,(R Z6150 u44 44),Z1896,Z1896⟩,⟨(R u49 Z2921 49),(R Z6913 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z354,Z3990,Z354,Z354⟩,⟨(R u90 Z1320 90),(R (R Z5722 u102 102) u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2218,Z6306,Z2218,Z2218⟩,⟨Z3117,Z7134,Z3117,Z3117⟩⟩,⟨⟨Z573,Z4955,Z573,Z573⟩,⟨Z1478,(R Z5825 u120 120),Z1478,Z1478⟩,⟨Z2369,Z6534,Z2369,Z2369⟩,⟨(R u127 Z3256 127),Z7431,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z738 15),(R Z5145 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1788,Z6051,Z1788,Z1788⟩,⟨(R Z2671 u20 20),Z6716,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5598,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1977,(R Z6188 u82 82),Z1977,Z1977⟩,⟨(R Z2987 u26 26),Z6971,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4657 u106 106) u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1355,(R Z5743 u112 112),Z1355,Z1355⟩,⟨Z2288,Z6402,Z2288,Z2288⟩,⟨(R u127 Z3154 127),(R Z7196 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z613,(R Z4999 u120 120),Z613,Z613⟩,⟨(R u22 Z1508 22),(R Z5854 u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6560,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),Z7635,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z757 79),(R Z5168 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,Z6079,Z1828,Z1828⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6784,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z251,Z3823,Z251,Z251⟩,⟨(R u22 Z1084 22),(R (R Z5635 u106 106) u120 120),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R Z6216 u44 44) u82 82),(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,⟨(R u63 Z3037 63),Z6992,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R Z4806 u106 106),Z459,Z459⟩,⟨Z1400,(R Z5775 u112 112),Z1400,Z1400⟩,⟨Z2326,Z6460,Z2326,Z2326⟩,⟨(R u118 Z3208 118),(R Z7240 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5024 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1542,Z5942,Z1542,Z1542⟩,⟨(R u113 Z2526 113),Z6592,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z7677,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z790 79),(R Z5436 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1861 104),Z6108,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2815 63),Z6873,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5673 u102 102) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2142,Z6255,Z2142,Z2142⟩,⟨(R Z3094 u44 44),(R Z7041 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4887 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1433 90),(R (R Z5803 u102 102) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2352,Z6502,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z7279 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,Z5042,Z693,Z693⟩,⟨(R Z1630 u24 24),Z5992,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),Z6628,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R Z7724 u44 44),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R Z7833 u44 44),(R u1 Z12 1)⟩,⟨Z719,Z5128,Z719,Z719⟩,⟨(R (R Z1759 u102 102) u106 106),Z6030,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2624 113),(R Z6688 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3718,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z951 84),(R Z5488 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1918 u102 102),Z6156,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),Z6921,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4322,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1327 90),Z5726,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2225,Z6316,Z2225,Z2225⟩,⟨Z3121,(R Z7158 u44 44),Z3121,Z3121⟩⟩,⟨⟨Z586,Z4964,Z586,Z586⟩,⟨Z1491,(R (R Z5839 u106 106) u112 112),Z1491,Z1491⟩,⟨Z2384,Z6540,Z2384,Z2384⟩,⟨(R u127 Z3260 127),Z7440,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨(R u79 Z743 79),Z5152,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1798,Z6058,Z1798,Z1798⟩,⟨(R u84 Z2682 84),Z6722,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3764,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1037,(R Z5604 u112 112),Z1037,Z1037⟩,⟨(R Z2002 u40 40),(R Z6195 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2991 u26 26),Z6976,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z421 1),Z4738,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1366,(R Z5749 u112 112),Z1366,Z1366⟩,⟨(R Z2293 u112 112),Z6416,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u127 Z3165 127),(R Z7201 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z617,(R Z5005 u106 106),Z617,Z617⟩,⟨(R u22 Z1515 22),(R (R Z5869 u112 112) u120 120),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2477 u44 44),Z6571,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3297 127),Z7642,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z761 15),(R Z5176 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1848,(R Z6084 u44 44),Z1848,Z1848⟩,⟨(R u113 Z2744 113),Z6829,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3829,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R Z5647 u112 112) u120 120),(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨Z2095,(R Z6223 u82 82),Z2095,Z2095⟩,⟨(R u127 Z3051 127),Z6998,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4842 u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5785 u112 112),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2338,(R Z6476 u44 44),Z2338,Z2338⟩,⟨Z3213,(R Z7245 u82 82),Z3213,Z3213⟩⟩,⟨⟨Z669,(R Z5028 u102 102),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5958,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6607,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z7682,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1868,Z6122,Z1868,Z1868⟩,⟨(R u127 Z2847 127),Z6889,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,(R (R Z5690 u106 106) u120 120),Z1235,Z1235⟩,⟨Z2146,Z6270,Z2146,Z2146⟩,⟨Z3100,Z7067,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z539 79),Z4908,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1437 84),(R Z5810 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2357,Z6511,Z2357,Z2357⟩,⟨(R u63 Z3239 63),(R Z7291 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z697,Z5050,Z697,Z697⟩,⟨Z1655,Z5999,Z1655,Z1655⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6658,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3439,(R Z7736 u44 44),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7841,(R u65 Z20 65)⟩,⟨Z723,(R Z5135 u120 120),Z723,Z723⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6035 u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),Z6698,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3737,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5492 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1923,Z6168,Z1923,Z1923⟩,⟨(R u113 Z2952 113),Z6938,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4354 u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5733 u106 106),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2235,(R Z6330 u44 44),Z2235,Z2235⟩,⟨(R u63 Z3127 63),Z7167,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z593,Z4983,Z593,Z593⟩,⟨Z1495,(R Z5845 u106 106),Z1495,Z1495⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6550 u44 44),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),Z7457,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z747 79),(R Z5159 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1812,Z6064,Z1812,Z1812⟩,⟨(R Z2694 u120 120),Z6737,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,(R (R Z5618 u102 102) u106 106),Z1063,Z1063⟩,⟨(R u104 Z2009 104),(R Z6202 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3002,Z6981,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),Z4745,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,(R Z5756 u102 102),Z1383,Z1383⟩,⟨Z2301,(R Z6432 u44 44),Z2301,Z2301⟩,⟨Z3189,(R Z7229 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z622 15),(R Z5009 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1527 90),(R Z5886 u82 82),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2511 49),Z6580,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z7648,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u15 Z765 15),(R Z5184 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1852,Z6090,Z1852,Z1852⟩,⟨(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),Z6835,(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨Z275,Z3842,Z275,Z275⟩,⟨(R Z1154 u24 24),(R Z5654 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2107,(R Z6232 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z7011 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4864 u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1423 90),(R (R Z5792 u102 102) u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2343,Z6490,Z2343,Z2343⟩,⟨(R u118 Z3217 118),(R Z7251 u82 82),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z680,Z5034,Z680,Z680⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5968,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6612 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R Z7692 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3674,Z146,Z146⟩,⟨(R u113 (R u65 Z856 65) 113),Z5462,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1875,Z6131,Z1875,Z1875⟩,⟨(R Z2855 u120 120),(R Z6901 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R Z5703 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2156,Z6278,Z2156,Z2156⟩,⟨Z3108,Z7112,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),Z4913,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R (R Z5814 u102 102) u120 120),Z1447,Z1447⟩,⟨Z2361,(R Z6516 u44 44),Z2361,Z2361⟩,⟨(R u127 Z3248 127),Z7349,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z705,(R Z5054 u120 120),Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6010 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6663,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3458,Z7755,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z731 15),Z5140,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,Z6040,Z1783,Z1783⟩,⟨Z2655,Z6707,Z2655,Z2655⟩⟩,⟨⟨Z189,Z3746,Z189,Z189⟩,⟨(R u84 Z1006 84),(R Z5505 u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1942,(R Z6176 u82 82),Z1942,Z1942⟩,⟨(R u113 Z2958 113),Z6943,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4574 u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5737 u106 106),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2241,Z6338,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z7177 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z606,(R Z4993 u102 102),Z606,Z606⟩,⟨Z1500,(R (R Z5850 u106 106) u120 120),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6555,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),Z7567,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z751 79),(R Z5163 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z6070,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6754 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3800,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1074 u86 86),Z5630,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R Z6211 u82 82),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120)⟩,⟨(R Z3012 u106 106),(R Z6987 u44 44),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4759 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R Z5764 u112 112),Z1390,Z1390⟩,⟨Z2313,Z6454,Z2313,Z2313⟩,⟨Z3200,(R Z7234 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),Z5019,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1533 90),Z5918,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2518 49),Z6586,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z7662 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z785 79),(R Z5190 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1856 104),Z6099,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2806,Z6844,Z2806,Z2806⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3849,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1161 88),(R Z5660 u120 120),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2133 u106 106),Z6248,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,Z7026,Z3073,Z3073⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4873 u102 102) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u84 Z1429 84),(R (R (R Z5799 u102 102) u106 106) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2348,Z6495,Z2348,Z2348⟩,⟨(R u118 Z3221 118),(R Z7256 u82 82),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z689,(R (R Z5038 u106 106) u112 112),Z689,Z689⟩,⟨Z1606,Z5986,Z1606,Z1606⟩,⟨(R u113 Z2540 113),Z6619,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,Z7708,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3686,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z934,Z5471,Z934,Z934⟩,⟨Z1886,Z6139,Z1886,Z1886⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6908 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,Z5715,Z1287,Z1287⟩,⟨(R Z2210 u44 44),Z6292,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3112,Z7127,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),(R Z4918 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1468,(R (R Z5819 u106 106) u112 112),Z1468,Z1468⟩,⟨Z2365,Z6523,Z2365,Z2365⟩,⟨(R u127 Z3252 127),Z7426,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z710,(R Z5095 u106 106),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6015,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6674 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,(R Z7760 u44 44),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,(R Z7788 u44 44),(R u1 Z6 1)⟩,⟨Z716,(R Z5120 u106 106),Z716,Z716⟩,⟨Z1735,Z6026,Z1735,Z1735⟩,⟨(R u113 Z2621 113),(R Z6680 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3703,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z941 u20 20),Z5482,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1897,(R Z6151 u44 44),Z1897,Z1897⟩,⟨(R u49 Z2929 49),(R Z6914 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z364,Z4062,Z364,Z364⟩,⟨(R u90 Z1321 90),(R Z5723 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2219,Z6310,Z2219,Z2219⟩,⟨Z3118,Z7136,Z3118,Z3118⟩⟩,⟨⟨Z576,Z4956,Z576,Z576⟩,⟨Z1479,(R Z5828 u112 112),Z1479,Z1479⟩,⟨Z2370,Z6535,Z2370,Z2370⟩,⟨(R u127 Z3257 127),Z7433,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z739 15),Z5146,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1789,Z6054,Z1789,Z1789⟩,⟨(R Z2672 u20 20),Z6719,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u1 Z207 1),Z3761,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1023,(R Z5599 u102 102),Z1023,Z1023⟩,⟨Z1989,(R Z6190 u82 82),Z1989,Z1989⟩,⟨(R Z2988 u26 26),Z6972,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z406,(R (R Z4658 u106 106) u112 112),Z406,Z406⟩,⟨Z1356,(R Z5744 u120 120),Z1356,Z1356⟩,⟨(R (R Z2289 u106 106) u112 112),Z6406,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3162 127),(R (R Z7197 u44 44) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z614,Z5002,Z614,Z614⟩,⟨(R u22 Z1509 22),Z5855,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6566,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z7637,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z758,(R Z5173 u106 106),Z758,Z758⟩,⟨Z1834,Z6080,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6790,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z256,Z3826,Z256,Z256⟩,⟨(R u22 Z1093 22),(R Z5636 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R Z6218 u82 82),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120)⟩,⟨(R u127 Z3045 127),Z6995,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,Z4827,Z460,Z460⟩,⟨Z1401,(R Z5779 u112 112),Z1401,Z1401⟩,⟨Z2327,Z6470,Z2327,Z2327⟩,⟨Z3209,(R Z7242 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5025 u102 102) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1545 90),Z5954,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2527 113),Z6598,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z7678 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z792 79),(R Z5439 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z1862 104),Z6110,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2820 63),(R Z6875 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3862,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5676 u102 102) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2143,Z6256,Z2143,Z2143⟩,⟨(R Z3096 u44 44),(R Z7043 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4888 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5804 u102 102) u120 120),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2353,Z6503,Z2353,Z2353⟩,⟨(R u63 Z3234 63),(R Z7282 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,(R Z5043 u112 112),Z694,Z694⟩,⟨(R Z1631 u24 24),Z5994,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),(R Z6654 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R Z7726 u44 44),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R Z7836 u44 44),(R u1 Z15 1)⟩,⟨Z720,(R Z5129 u102 102),Z720,Z720⟩,⟨(R (R Z1760 u102 102) u106 106),Z6031,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2632 113),Z6690,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z178,Z3719,Z178,Z178⟩,⟨(R u84 Z952 84),(R Z5489 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1919 u102 102),Z6158,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),Z6928,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4326,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1330 90),(R Z5728 u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2229,Z6319,Z2229,Z2229⟩,⟨Z3122,Z7159,Z3122,Z3122⟩⟩,⟨⟨(R Z587 u44 44),Z4980,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1492,(R Z5842 u106 106),Z1492,Z1492⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6546,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3261 127),Z7443,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z744 79),(R Z5153 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,Z6059,Z1800,Z1800⟩,⟨(R u84 Z2683 84),Z6727,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z218,Z3765,Z218,Z218⟩,⟨Z1038,(R Z5605 u120 120),Z1038,Z1038⟩,⟨(R u104 Z2004 104),(R Z6196 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2992,(R Z6977 u44 44),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z424 1),Z4740,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1371,(R Z5750 u120 120),Z1371,Z1371⟩,⟨(R (R Z2294 u106 106) u112 112),Z6420,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u127 Z3166 127),(R Z7217 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z5006,Z618,Z618⟩,⟨Z1516,(R (R Z5870 u112 112) u120 120),Z1516,Z1516⟩,⟨(R Z2478 u40 40),Z6572,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7644,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3620,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z762 15),(R Z5177 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1849 104),Z6086,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2745 113),Z6831,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u22 Z266 22),Z3830,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1129,(R Z5648 u112 112),Z1129,Z1129⟩,⟨Z2096,(R Z6224 u82 82),Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z7000,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z481,(R Z4852 u106 106),Z481,Z481⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5789 u102 102) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2339,Z6479,Z2339,Z2339⟩,⟨(R u118 Z3214 118),(R Z7247 u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z671,(R Z5029 u106 106),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5960,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6608,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3366,Z7684,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5454,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z6124,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6895,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3868,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1248,(R Z5691 u106 106),Z1248,Z1248⟩,⟨Z2153,Z6272,Z2153,Z2153⟩,⟨Z3101,Z7070,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z543 79),Z4910,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1438 84),(R (R (R Z5811 u102 102) u112 112) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2358,Z6512,Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z7296,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z702,(R (R Z5051 u112 112) u120 120),Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6000,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6659,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,(R Z7743 u44 44),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R Z7845 u44 44),(R u65 Z21 65)⟩,⟨(R u15 Z726 15),Z5136,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z6036 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z6699,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z185,Z3739,Z185,Z185⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5493 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1929,(R Z6170 u82 82),Z1929,Z1929⟩,⟨(R u113 Z2953 113),Z6940,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z390,(R Z4358 u120 120),Z390,Z390⟩,⟨(R u90 Z1337 90),(R (R Z5734 u106 106) u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2237,(R Z6331 u44 44),Z2237,Z2237⟩,⟨(R u63 Z3128 63),Z7169,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z595,(R Z4984 u106 106),Z595,Z595⟩,⟨Z1496,(R (R (R Z5847 u106 106) u112 112) u120 120),Z1496,Z1496⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6551 u44 44),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3266 63),Z7458,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z748 79),(R Z5160 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,Z6066,Z1813,Z1813⟩,⟨Z2700,Z6744,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R (R Z5621 u102 102) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2010 104),(R Z6203 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u90 Z3004 90),Z6982,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4749,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1387,(R (R Z5757 u102 102) u112 112),Z1387,Z1387⟩,⟨Z2302,Z6436,Z2302,Z2302⟩,⟨Z3196,(R Z7230 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z633 15),Z5010,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1529,Z5895,Z1529,Z1529⟩,⟨(R u49 Z2512 49),(R Z6582 u44 44),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3322,Z7651,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z766 15),(R (R Z5187 u112 112) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1853,Z6091,Z1853,Z1853⟩,⟨(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),Z6838,(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨Z284,Z3843,Z284,Z284⟩,⟨(R u88 Z1156 88),Z5655,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2108,Z6234,Z2108,Z2108⟩,⟨(R u127 Z3063 127),Z7013,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4869 u102 102) u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1424 90),(R (R Z5796 u102 102) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2344,Z6491,Z2344,Z2344⟩,⟨(R u118 Z3218 118),(R (R Z7252 u44 44) u82 82),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z683,Z5035,Z683,Z683⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5970,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6614,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z7693,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z152,Z3677,Z152,Z152⟩,⟨(R u113 (R u65 Z857 65) 113),Z5463,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1879,Z6132,Z1879,Z1879⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6905 u82 82),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),(R Z5710 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2189,Z6280,Z2189,Z2189⟩,⟨Z3109,(R Z7113 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z551 79),(R Z4914 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R (R Z5815 u102 102) u120 120),Z1452,Z1452⟩,⟨Z2362,Z6518,Z2362,Z2362⟩,⟨(R u127 Z3249 127),Z7411,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z706,Z5091,Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6011 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6664,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,Z7756,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z732 15),(R Z5141 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1785,Z6042,Z1785,Z1785⟩,⟨Z2658,Z6708,Z2658,Z2658⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5591 u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z6182 u82 82),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨Z2965,Z6945,Z2965,Z2965⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4606 u102 102) u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1341,Z5738,Z1341,Z1341⟩,⟨Z2276,Z6340,Z2276,Z2276⟩,⟨(R u127 Z3151 127),(R Z7178 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z607,(R Z4995 u106 106),Z607,Z607⟩,⟨(R u22 Z1502 22),(R (R Z5851 u106 106) u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6556,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7573 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z752 79),(R Z5164 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1818,Z6071,Z1818,Z1818⟩,⟨(R Z2724 u54 54),(R Z6755 u82 82),(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u65 Z239 65),Z3805,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1075,(R Z5632 u106 106),Z1075,Z1075⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6212 u82 82),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z3018,Z6988,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4761 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R Z5769 u106 106),Z1392,Z1392⟩,⟨Z2314,Z6455,Z2314,Z2314⟩,⟨(R Z3201 u54 54),(R Z7235 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5021 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,Z5922,Z1536,Z1536⟩,⟨(R u49 Z2520 49),Z6587,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3326,Z7663,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z786 79),(R Z5191 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1857 104),(R Z6102 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2808 63),Z6847,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3854,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),Z5661,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2134 u106 106),Z6250,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3082,(R Z7027 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z502 90),(R Z4874 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1430,(R (R Z5800 u102 102) u106 106),Z1430,Z1430⟩,⟨Z2349,Z6496,Z2349,Z2349⟩,⟨Z3222,(R Z7257 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z690,(R (R Z5039 u106 106) u120 120),Z690,Z690⟩,⟨(R Z1627 u24 24),Z5988,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2541,Z6620,Z2541,Z2541⟩,⟨Z3412,Z7709,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z163,Z3688,Z163,Z163⟩,⟨Z935,(R (R Z5474 u102 102) u106 106),Z935,Z935⟩,⟨Z1887,Z6140,Z1887,Z1887⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R Z6909 u82 82),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1315 90),(R (R Z5718 u102 102) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2212 u44 44),Z6298,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3113,Z7131,Z3113,Z3113⟩⟩,⟨⟨Z562,Z4919,Z562,Z562⟩,⟨Z1469,(R (R Z5820 u106 106) u120 120),Z1469,Z1469⟩,⟨Z2366,Z6524,Z2366,Z2366⟩,⟨(R u127 Z3253 127),Z7428,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z711,(R Z5098 u112 112),Z711,Z711⟩,⟨Z1712,Z6016,Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6675 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z7762 u44 44),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26374 ok26374)
