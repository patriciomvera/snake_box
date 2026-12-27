import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s39511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 8560036929110215540756) (lf 57349)) (node (lf 1269903) (lf 119856968712216) (lf 8117504244514963456060) (lf 1269903)) (node (lf 129207314800843) (lf 8265123246295321624660) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 990896933730746424) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3260743) (lf 8560226080294565445652) (lf 13624500363)) (node (lf 1548459) (lf 8043735265026314502172) (lf 1548459) (lf 1548459)) (node (lf 120410819158163) (lf 105012756086796) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 1062972120894373958) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 3457393) (lf 846770192997908522) (lf 14161191059)) (node (lf 2007229) (lf 131953610063926) (lf 2007229) (lf 2007229)) (node (lf 104576584825608357357961242) (lf 1062954525352886292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259417144) (lf 6567707497755597504520) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416458905) (lf 136349106503696) (lf 1099005860212703280) (lf 12416458905)) (node (lf 1548475) (lf 9298276011418640646208) (lf 1548475) (lf 1548475)) (node (lf 106390194929471084095471648) (lf 108864469516336) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056863) (lf 9002956938666584981512) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 81368424251412) (lf 4630683653)) (node (lf 4362346513) (lf 9298140881439586730008) (lf 1044949469739221060) (lf 4362346513)) (node (lf 131405666967755) (lf 122606687084582) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639378441399517284) (lf 1004411581171810364) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301739535) (lf 3342673) (lf 936839987327270950) (lf 5301739535)) (node (lf 91277957943850287122137102) (lf 102266258800686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 1004418175020449804) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 945870277333106768) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 3187075) (lf 936846584397054000) (lf 86321931657363)) (node (lf 1515577) (lf 9150449853951027707962) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1004411579695415334) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 9002758780282980319240) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 7084252369413516525592) (lf 1098976173398458418) (lf 14698373275)) (node (lf 532543) (lf 131955623329876) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 129755190755376) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 8707529812508821061644) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 8560090972305744085012) (lf 11208417415)) (node (lf 6912663591) (lf 100066027552796) (lf 8117513262709334491216) (lf 6912663591)) (node (lf 53331750412305) (lf 860285394489851912) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 108864469516356) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 3539291) (lf 8560118003799113007142) (lf 9346855575561)) (node (lf 7583834161) (lf 136351119769646) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 105013292957716) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 1099000918718709842) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893331) (lf 7084234350616960499728) (lf 103358656905264) (lf 10268893331)) (node (lf 16711688377) (lf 9150593969139103825978) (lf 16711688377) (lf 16711688377)) (node (lf 123709890978005) (lf 122606955397162) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727732084797) (lf 1062924286098276360) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736280076) (lf 7600878297068635340824) (lf 7748479288848530505784) (lf 85837127663781805736280076)) (node (lf 9445602264933595545760) (lf 136353267253326) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798663) (lf 1004411580500721714) (lf 7986798663) (lf 7986798663)) (node (lf 17249050873) (lf 8560090967907697573900) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1006739467) (lf 3375425) (lf 891794094777991188) (lf 1006739467)) (node (lf 7046750217) (lf 113260167282716) (lf 7046750217) (lf 7046750217)) (node (lf 1080987069898670224) (lf 1004418174752014344) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722499121) (lf 129755190755396) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674566190327676371080) (lf 3228003) (lf 9003056034351061729318) (lf 7674566190327676371080)) (node (lf 12685090995) (lf 9297996782744185028662) (lf 12685090995) (lf 12685090995)) (node (lf 16711950551) (lf 891794096455729172) (lf 16711950551) (lf 16711950551)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345598996) (lf 7822239221555506102288) (lf 1098987168514752560) (lf 10330428900450345598996)) (node (lf 138001260044443) (lf 123158187999296) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 1062972119015325738) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 9002839845076273135624) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615939724) (lf 7822284261949826400280) (lf 8560235107285029503032) (lf 8117414157133615939724)) (node (lf 118211393151111) (lf 138553095848026) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121098345) (lf 1098983324385181746) (lf 8121098345) (lf 8121098345)) (node (lf 3260675) (lf 990868890010025996) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155655) (lf 3227925) (lf 6567806583544469602324) (lf 155655)) (node (lf 1564823) (lf 138548666662936) (lf 8560280145480326545468) (lf 1564823)) (node (lf 128656686538890) (lf 9298167936022699835476) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040943819) (lf 1044936275599810616) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3195211) (lf 8560235087493820203028) (lf 9887580933094851559428)) (node (lf 15906349227) (lf 8265123215508996046876) (lf 15906349227) (lf 15906349227)) (node (lf 133605361344659) (lf 860288693293219852) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011597586640) (lf 945866978798223434) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14161240211) (lf 3178869) (lf 891806189405896746) (lf 14161240211)) (node (lf 31339772796967) (lf 7896134305132256542774) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 1099000914557960212) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130793) (lf 7453151213295266594824) (lf 16712130793) (lf 16712130793))) (node (node (lf 3959660571) (lf 117657408552976) (lf 9002839868166017318962) (lf 3959660571)) (node (lf 16980091067) (lf 1785946) (lf 16980091067) (lf 16980091067)) (node (lf 15101304993) (lf 122609103093808) (lf 15101304993) (lf 15101304993)) (node (lf 974943) (lf 9003074032256896827400) (lf 974943) (lf 974943)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 945837291111579668) (lf 2617319431)) (node (lf 10805813393) (lf 9150666008041444212760) (lf 1062964968028782660) (lf 10805813393)) (node (lf 131405666967695) (lf 127558314950719) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484331) (lf 1004418178241675324) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301985295) (lf 3277139) (lf 1062940778772693030) (lf 5301985295)) (node (lf 855780147877691534) (lf 8855274920576303972398) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 1044912086343999500) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 1004423677142073424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 3416479) (lf 1062947375842476080) (lf 117108525670547)) (node (lf 3825655833) (lf 119859250413626) (lf 3825655833) (lf 3825655833)) (node (lf 53332555816989) (lf 1004418176765280294) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 765686708007419912) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537051025429) (lf 8264843990133075312664) (lf 7748569357542543196210) (lf 33537051025429)) (node (lf 1581247) (lf 123159664394326) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 134148203995184) (lf 7852597349) (lf 7852597349)) (node (lf 1827007) (lf 8560036924712169029644) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1122313) (lf 3506487) (lf 7674674278363839266836) (lf 1122313)) (node (lf 127005338427527) (lf 102265050841116) (lf 8560280157574954451026) (lf 127005338427527)) (node (lf 1513262256791076880) (lf 846751500964691976) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040943823) (lf 111057050353732) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398541) (lf 3293533) (lf 8117414160427787976742) (lf 44533509398541)) (node (lf 63225610002451) (lf 136351119769646) (lf 63225610002451) (lf 63225610002451)) (node (lf 12618104422856248672278) (lf 1004400583371014164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028053) (lf 1062970465587028060) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159251) (lf 9150269686876188377104) (lf 990895278289027120) (lf 12282159251)) (node (lf 1531963) (lf 1572928) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 1004403883382341674) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 7674647250169005228040) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572230797) (lf 8855256894083166552088) (lf 9002857885863061717048) (lf 121506572230797)) (node (lf 178126521409540) (lf 123159530176596) (lf 178126521409540) (lf 178126521409540)) (node (lf 15638257863) (lf 1004417078058942514) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 8560117989505461846028) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 5033287691) (lf 3506497) (lf 990873288056537108) (lf 5033287691)) (node (lf 7046897673) (lf 131951865233436) (lf 7046897673) (lf 7046897673)) (node (lf 50033618231379) (lf 1044940126038065160) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225344864161882050265136) (lf 134148203995204) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 936836693155217544) (lf 3178857) (lf 93463052156970) (lf 936836693155217544)) (node (lf 1548467) (lf 8043645207327418089526) (lf 1548467) (lf 1548467)) (node (lf 15101239449) (lf 1004413777510744084) (lf 15101239449) (lf 15101239449)) (node (lf 16577880247) (lf 6789032397843495747592) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122774184073) (lf 102264245534736) (lf 990906273405468720) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 7896134310629814681664) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 105015306240048) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 8560136001704948105224) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221207) (lf 9150449835259330035736) (lf 9003002001051137835064) (lf 221207)) (node (lf 117661570228358) (lf 136355548954736) (lf 117661570228358) (lf 117661570228358)) (node (lf 136355549880550) (lf 105015709040696) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326211) (lf 8117504218126684389388) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 7453250299084138692628) (lf 1204359)) (node (lf 8191210140627507527822) (lf 9298086838244058185752) (lf 909835981346619460) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 9298167939321234718810) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 1062972119954849848) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206980094170578948) (lf 3342667) (lf 8707908119275567382548) (lf 1206980094170578948)) (node (lf 1941645) (lf 9150593952646429409308) (lf 1941645) (lf 1941645)) (node (lf 1089990970819895442) (lf 76970377863180) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 7852679219) (lf 1044946177043005514) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496403) (lf 3309941) (lf 1044928579018194986) (lf 15944596496403)) (node (lf 101717107859607) (lf 8043744286519220420662) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 1004400584578973734) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018101) (lf 8559955857719852957704) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361555) (lf 136349106503696) (lf 7748479285549995622450) (lf 10537361555)) (node (lf 16980123837) (lf 2064508) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 115455096930352) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 6567707499954620760076) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764917767) (lf 3244331) (lf 1098959680723877908) (lf 4764917767)) (node (lf 12953329817) (lf 7084333436405832597532) (lf 1098999263142838340) (lf 12953329817)) (node (lf 131405532684431) (lf 666607518017028104) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211051) (lf 1044938474623066172) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3408215) (lf 7674647266661679644710) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 7822284274044454305838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206611) (lf 1098983321835044876) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 1099000918584492112) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295441557) (lf 3383707) (lf 891813885987192880) (lf 14295441557)) (node (lf 8120705081) (lf 116560715481146) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 1044957720237375526) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 801715503818473480) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129505521685) (lf 6715398552731947221016) (lf 8707809056576439468082) (lf 51129505521685)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 846774590708875314) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 846753699786522636) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9739988966106397196292) (lf 3440955) (lf 9002839851673342902292) (lf 9739988966106397196292)) (node (lf 126455515504774) (lf 105563585773596) (lf 9003056064037875679324) (lf 126455515504774)) (node (lf 1513271053890756624) (lf 74773166587912) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16040714415) (lf 115455096930372) (lf 16040714415) (lf 16040714415))) (node (node (lf 79724190736521) (lf 3408225) (lf 1044926379994939430) (lf 79724190736521)) (node (lf 1378164162030886930) (lf 9150593962542034059310) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 14430134423) (lf 846758098034458644) (lf 14430134423) (lf 14430134423)) (node (lf 1135043461982863572) (lf 1062977068226936936) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429905047) (lf 85771570872336) (lf 111055641018416) (lf 14429905047)) (node (lf 32439015923739) (lf 123158187999296) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218653) (lf 122606955561002) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 9002812823478508863496) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638221) (lf 102264782405656) (lf 1098979471933341752) (lf 103914654638221)) (node (lf 1630279) (lf 119861129461846) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1004423675128807474) (lf 16577781959) (lf 16577781959)) (node (lf 17248952513) (lf 8117414146134136815628) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597722763) (lf 3195205) (lf 7453376399873705295892) (lf 9597722763)) (node (lf 1342130966160039946) (lf 116558702215196) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 12470404365078758055954) (lf 1098983321566609416) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 132507192107241) (lf 936857580520210502) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 3195245) (lf 1044928579018031146) (lf 3422724115)) (node (lf 16443138197) (lf 116560447045686) (lf 16443138197) (lf 16443138197)) (node (lf 123159665344664) (lf 945837291984273428) (lf 123159665344664) (lf 123159665344664)) (node (lf 9150697582724241866934) (lf 7674476113383164837896) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393367) (lf 7822284257551779889168) (lf 990907372917112880) (lf 12416393367)) (node (lf 68723839311931) (lf 9150539929242110165056) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 122607894986800) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 936823494653018120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778263) (lf 119856968712216) (lf 891816085010546748) (lf 778263)) (node (lf 1663051) (lf 8043735292514105196622) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 891813887665029176) (lf 1925227) (lf 1925227)) (node (lf 3260681) (lf 8707908114877520871436) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1409359877) (lf 3522841) (lf 8560054943508725055508) (lf 1409359877)) (node (lf 6509830173) (lf 9298113859841822457880) (lf 1044946171204288580) (lf 6509830173)) (node (lf 43435743043599) (lf 9298276037806919712880) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408036) (lf 105015977476156) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3178833) (lf 801731996492890150) (lf 10537246859)) (node (lf 26941189349415) (lf 9298275991627431346204) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045651) (lf 891789698409218060) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1062960569982378058) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046451145187346) (lf 3424633) (lf 9003074050948594499626) (lf 10182981046451145187346)) (node (lf 9076653869361651925158) (lf 105565599039546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 105014501081126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018089) (lf 6789149491433807593480) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550627475) (lf 9150666003643397701648) (lf 936846584397201458) (lf 12550627475)) (node (lf 1548445) (lf 136353267253326) (lf 1548445) (lf 1548445)) (node (lf 942183) (lf 122610311200816) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 7674512144379207122956) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 7453286327881157722132) (lf 11208302727)) (node (lf 15101075617) (lf 8043564128240474112028) (lf 9003074066341757288518) (lf 15101075617)) (node (lf 8781650092566125265038) (lf 1004393985495842824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 1062952873400983612) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706439) (lf 3359067) (lf 828753595465138214) (lf 13892706439)) (node (lf 35737416622097) (lf 1425454) (lf 35737416622097) (lf 35737416622097)) (node (lf 14832803989) (lf 747678908379611156) (lf 14832803989) (lf 14832803989)) (node (lf 13724918087124272316500) (lf 1044957723190165586) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3691192343) (lf 3539327) (lf 990893079265738800) (lf 3691192343)) (node (lf 12416639129) (lf 136351925076026) (lf 12416639129) (lf 12416639129)) (node (lf 12839492374438441861204) (lf 1098983323579875366) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 936823494652854280) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 6863008534118911098904) (lf 9003056040948131495986) (lf 51131384569877)) (node (lf 96718788228421268019740704) (lf 116562057658446) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274567) (lf 105015306387506) (lf 7047274567) (lf 7047274567)) (node (lf 8658034753) (lf 1044912086343614476) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9664798854) (lf 3244349) (lf 7748479269057321205780) (lf 9664798854)) (node (lf 3288653833) (lf 8855301932278463594524) (lf 3288653833) (lf 3288653833)) (node (lf 132506252353681) (lf 909801897895477256) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 127556167467076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697043081) (lf 3514795) (lf 8560226090190170095654) (lf 114908697043081)) (node (lf 12550824083) (lf 7084387493895012302902) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 105013293121556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 1099005867393450088) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 7822203192758487072784) (lf 127550328700976) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 113262583201856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9298167940976811344028) (lf 1004423674591936554) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067245789) (lf 7674674271766769500168) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730829) (lf 9297996766251510611992) (lf 8117504242315940200504) (lf 121508719730829)) (node (lf 1468229558850871302) (lf 138552827412566) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1908841) (lf 1062947375842582578) (lf 1908841) (lf 1908841)) (node (lf 3187075) (lf 891789696731480076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 3342661) (lf 8117477200926966628372) (lf 11476787339)) (node (lf 15772016811) (lf 131951865233436) (lf 15772016811) (lf 15772016811)) (node (lf 120410953392339) (lf 1004384090159480844) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507057856721) (lf 1004423676470984774) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5570453523) (lf 3342701) (lf 8707664936990316838954) (lf 5570453523)) (node (lf 1515669) (lf 131953610063926) (lf 1515669) (lf 1515669)) (node (lf 136354475966616) (lf 1004423673115541524) (lf 136354475966616) (lf 136354475966616)) (node (lf 66528306077753) (lf 8707493781512778776584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876937) (lf 117657408552976) (lf 1044956066809086000) (lf 10268876937)) (node (lf 1423205656265465914) (lf 9150593972437638709312) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 70925010313249) (lf 122608163455024) (lf 70925010313249) (lf 70925010313249)) (node (lf 9335178535360133824700) (lf 1098953083654275080) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319055) (lf 138548666662936) (lf 990895278289092668) (lf 1319055)) (node (lf 1486237360290619402) (lf 9298122896727891165262) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7449960523) (lf 1004413779926663224) (lf 7449960523) (lf 7449960523)) (node (lf 3244301) (lf 6567788569145960087572) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 8707610881700160389140) (lf 90117)) (node (lf 1564827) (lf 123155503644696) (lf 8560226102284798001212) (lf 1564827)) (node (lf 120410416439435) (lf 8855419056655101018196) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 990893079467360312) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 8707800032884510294036) (lf 7453250302387237781643)) (node (lf 1400973) (lf 8265096193911231774748) (lf 1400973) (lf 1400973)) (node (lf 133605361377491) (lf 76972189679628) (lf 133605361377491) (lf 133605361377491)) (node (lf 1085498367919587536) (lf 1098987173548294214) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 3482023) (lf 7453331375972059414570) (lf 12013723795)) (node (lf 2007189) (lf 136351656640566) (lf 2007189) (lf 2007189)) (node (lf 104576584825608357357895706) (lf 1062930883168428052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710125199416) (lf 6789068426640514777096) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416393353) (lf 138548129792016) (lf 1099008059235991600) (lf 12416393353)) (node (lf 12685107357) (lf 1687630) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450596896) (lf 108858027065392) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007727) (lf 8560280116893024223240) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1105927) (lf 3522845) (lf 891794094777827348) (lf 1105927)) (node (lf 6509830161) (lf 8855446045267516456984) (lf 1062963868517138500) (lf 6509830161)) (node (lf 114912858300559) (lf 12818571332) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441600868452) (lf 1004413780195098684) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5301723147) (lf 3162451) (lf 945847186716229670) (lf 5301723147)) (node (lf 96218744414351) (lf 102266258800686) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 990868890211549196) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 1004418179583852624) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876947) (lf 3219847) (lf 945853783786012720) (lf 10268876947)) (node (lf 4362543159) (lf 9298023806540972556346) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 909818390569893926) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 765686706665242632) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 85772107743256) (lf 8707755013380910923826) (lf 8043618171440365453450)) (node (lf 516155) (lf 136353669906516) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 129749620613168) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 9002677717688710758412) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3326259) (lf 9002812830075578630164) (lf 13355901063)) (node (lf 56628540137479) (lf 9150404801462079504412) (lf 9003002014245277368400) (lf 56628540137479)) (node (lf 62127843434513) (lf 801715506838388744) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 108858027065412) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143082815497) (lf 3178845) (lf 8707691956389057855526) (lf 18143082815497)) (node (lf 7583703057) (lf 116559910174766) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003847) (lf 81370236190740) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 1044956072647655516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893319) (lf 83572547584016) (lf 891816085010481200) (lf 10268893319)) (node (lf 16711622809) (lf 9298167921729048674362) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218715) (lf 860285396771553322) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019293) (lf 1098953083654111240) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86322065875085) (lf 7822239225953552613400) (lf 8117414170323392626744) (lf 86322065875085)) (node (lf 1153027620231151776) (lf 138552290541646) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 909832140035276850) (lf 6912794663) (lf 6912794663)) (node (lf 17249050865) (lf 8707664920497642422284) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2885787659) (lf 3408193) (lf 909808493555908628) (lf 2885787659)) (node (lf 3825606665) (lf 116558702215196) (lf 3825606665) (lf 3825606665)) (node (lf 1080987069898670224) (lf 990896930509520904) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129454063665) (lf 129749620613188) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936828446616682632) (lf 3260771) (lf 9003074048749571244070) (lf 936828446616682632)) (node (lf 1515699) (lf 105565330604086) (lf 1515699) (lf 1515699)) (node (lf 15101255833) (lf 1004411578487455764) (lf 15101255833) (lf 15101255833)) (node (lf 16712130775) (lf 6124949611188743929864) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428896601853558792) (lf 9150404794865009737744) (lf 936859778536783920) (lf 10330428896601853558792)) (node (lf 7010609527555859234970) (lf 131954281152576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 1098983323848310826) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 846751501300236296) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414155484147122316) (lf 8043645190834743672856) (lf 9002956965054864048184) (lf 8117414155484147122316)) (node (lf 127007486173319) (lf 131956428636256) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196226605860044900) (lf 1099000916571226162) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3285391) (lf 1044912086343778316) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 6936741465019331723284) (lf 155659)) (node (lf 1826967) (lf 7822347312344609701912) (lf 9003002003250161090620) (lf 1826967)) (node (lf 128657491845258) (lf 8265123247394833252438) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040943787) (lf 1044957721445335096) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887580933094851559428) (lf 3244363) (lf 9002956945263654748180) (lf 9887580933094851559428)) (node (lf 15906201741) (lf 8855419025868775440412) (lf 15906201741) (lf 15906201741)) (node (lf 1089990970954121427) (lf 1004403881369075724) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1990771) (lf 1004418179181199434) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 3195253) (lf 909820588183814186) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 8265096208204882935862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 860280998456541222) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 7674512142180183867400) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 119856431841296) (lf 846774591044419634) (lf 6107144219)) (node (lf 139100906021021) (lf 1835104) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821457) (lf 114362027737136) (lf 17248821457) (lf 17248821457)) (node (lf 115457138689183988937637950) (lf 6124985642184786214924) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 990873288056373268) (lf 4764803079)) (node (lf 12953329821) (lf 9298239960631389061144) (lf 1098993765584617540) (lf 12953329821)) (node (lf 131405532717255) (lf 127556167467103) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517101) (lf 990895278490615868) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956875) (lf 3293523) (lf 1098969576328527910) (lf 9731956875)) (node (lf 1071961176664260774) (lf 9297996778346138517550) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832804051) (lf 1044957718492545036) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 1044949469739343952) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 3506557) (lf 1098976173398310960) (lf 14295408787)) (node (lf 8120639543) (lf 123157785346106) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605909) (lf 990883183862710310) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 7674611221371986198536) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069845) (lf 8855139800492854706200) (lf 8117504239017405317170) (lf 51129237069845)) (node (lf 1564859) (lf 123159932829786) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 134155384815664) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 9002758782482003574796) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13745036271623) (lf 3522871) (lf 7748461254658811691028) (lf 13745036271623)) (node (lf 127005875298439) (lf 8264979100320919928860) (lf 9003002015344788996178) (lf 127005875298439)) (node (lf 1513271052884099088) (lf 846751503112175624) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040943791) (lf 122609103093828) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 3342685) (lf 8560136018197622521894) (lf 44533509398537)) (node (lf 63225878437907) (lf 138550143057966) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248573974) (lf 860288693830090772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 1062972122370768988) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 6862891436130552741904) (lf 1044938474622779440) (lf 14429642899)) (node (lf 33539064487979) (lf 113262583201856) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 1004406082405629994) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 7748434226463977652232) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730843) (lf 9150404799263056248856) (lf 945857082321043512) (lf 121508719730843)) (node (lf 178127595151364) (lf 131955623329876) (lf 178127595151364) (lf 178127595151364)) (node (lf 15638257831) (lf 945860937054306354) (lf 15638257831) (lf 15638257831)) (node (lf 17249018081) (lf 9002839847275296391180) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2885902347) (lf 3522881) (lf 1044916484390289428) (lf 2885902347)) (node (lf 1400875) (lf 136349911810076) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 1044909887320743944) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225898279995991998988336) (lf 134155384815684) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1204243) (lf 3211625) (lf 909820588183650346) (lf 1204243)) (node (lf 16443220147) (lf 9150449851752004452406) (lf 16443220147) (lf 16443220147)) (node (lf 16711852185) (lf 936830092729516052) (lf 16711852185) (lf 16711852185)) (node (lf 16577781975) (lf 6936606350433440595976) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 9297996761853464100880) (lf 1044949469739221040) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 9298086860234290741312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 122607492284464) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 8707709954294892953608) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 221199) (lf 9298023787849274884120) (lf 8707908139066776682552) (lf 221199)) (node (lf 126457663250566) (lf 138554572243056) (lf 126457663250566) (lf 126457663250566)) (node (lf 16108036326) (lf 101161445654584) (lf 16108036326) (lf 16108036326)) (node (lf 3178761) (lf 9002956940865608237068) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 7674611227969055965204) (lf 1204363)) (node (lf 2214830105) (lf 8043735262827291246616) (lf 945864778902454340) (lf 2214830105)) (node (lf 44535523139599) (lf 9298239996915272777818) (lf 44535523139599) (lf 44535523139599)) (node (lf 9224444023324234301610) (lf 1098983324787834936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206980094371930116) (lf 3359055) (lf 9003056024455457079316) (lf 1206980094371930116)) (node (lf 15906349197) (lf 9298167905236374257692) (lf 15906349197) (lf 15906349197)) (node (lf 1089990970954113170) (lf 105012756250636) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8255332403) (lf 1044946171204460618) (lf 8255332403) (lf 8255332403))) (node (node (lf 46731190542357) (lf 3342709) (lf 1062942977796112426) (lf 46731190542357)) (node (lf 135802102669479) (lf 9298167919530025418806) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 860288695038050342) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712114409) (lf 8707529810309797806088) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361547) (lf 138548129792016) (lf 8117414167024857743410) (lf 10537361547)) (node (lf 12953559197) (lf 116562057658446) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 122609640030256) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 6936642381429482881036) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3260715) (lf 6936777493816350752788) (lf 4765048839)) (node (lf 15100813465) (lf 95667980976156) (lf 1062977062656868420) (lf 15100813465)) (node (lf 8781650092566125297862) (lf 1004384089891045384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211047) (lf 1044957721713770556) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3424599) (lf 7748434242956652068902) (lf 11745222795)) (node (lf 4362477615) (lf 8265006131814288850990) (lf 4362477615) (lf 4362477615)) (node (lf 121510330785941) (lf 1098955282677751820) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 990907373118521426) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295474325) (lf 3408255) (lf 909828284765110320) (lf 14295474325)) (node (lf 66524816023577) (lf 117660227125306) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555767837) (lf 1062954526560845862) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 828737101985349640) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129505521677) (lf 7084333434206809341976) (lf 9002956961756329164850) (lf 51129505521677)) (node (lf 35738222010417) (lf 138553498501216) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 860290894866645042) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 76970377740300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 84122371432583) (lf 3506491) (lf 846758098370002964) (lf 84122371432583)) (node (lf 126456052375686) (lf 105563585773596) (lf 9003074078436385194076) (lf 126456052375686)) (node (lf 132506252353743) (lf 122604673859592) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 122609640030276) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697059469) (lf 3440993) (lf 1062940778772856870) (lf 114908697059469)) (node (lf 12550856883) (lf 9298167915131978907694) (lf 12550856883) (lf 12550856883)) (node (lf 16577650887) (lf 860290892853379092) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 1062977062656868447) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 7084333429808762830864) (lf 114354578554928) (lf 7896026202252887867526)) (node (lf 67623924949035) (lf 131954281152576) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053717661) (lf 1004413778987139114) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 6936804508817045258248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 102264782405656) (lf 7674755362948341383224) (lf 121506840682637)) (node (lf 47834057990151) (lf 123159664394326) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 1044940128856637490) (lf 16577781927) (lf 16577781927)) (node (lf 17248821441) (lf 8560136003903971360780) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10403029131) (lf 3227973) (lf 7748524305053594992660) (lf 10403029131)) (node (lf 1342130966965346314) (lf 117658213859356) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12470512451469814947858) (lf 1098953083654496264) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 132507192107217) (lf 945864779774967878) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570207763) (lf 3244397) (lf 1098971775351783466) (lf 5570207763)) (node (lf 1548473) (lf 117659958689846) (lf 1548473) (lf 1548473)) (node (lf 1117015867253227672) (lf 1004418175557320724) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2039929) (lf 7748263089678137262088) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 9298023783451228373008) (lf 1044950569250865200) (lf 88520954912905)) (node (lf 68723570860061) (lf 8043744292016778559552) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 103358321360944) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 945830694041976840) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572614215221262) (lf 123155503644696) (lf 909830483788464188) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 9298113889528636407886) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976939) (lf 1004411580903374904) (lf 7449976939) (lf 7449976939)) (node (lf 3326217) (lf 9003056020057410568204) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 4630585349) (lf 3375389) (lf 801722100888240148) (lf 4630585349)) (node (lf 2214797329) (lf 8043744270026546003992) (lf 1062960569982206020) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 105012488036360) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 103360468910140) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537279629) (lf 3211601) (lf 828753594659766310) (lf 10537279629)) (node (lf 61026049777679) (lf 6863008546213539004462) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995624981) (lf 909804096918732812) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 1062972121162809418) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981044251920580612) (lf 3449251) (lf 828760191729549360) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 7600923351756606799930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 91265841004582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 7674593206973476683784) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111123) (lf 9298239956233342550032) (lf 990889780730953778) (lf 14698111123)) (node (lf 2072765) (lf 117661971955796) (lf 2072765) (lf 2072765)) (node (lf 942187) (lf 127550328660016) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 7748299120674179547148) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 7674647256766074994708) (lf 13355786375)) (node (lf 8265006124671490523280) (lf 8855220867485170778140) (lf 9002956974950468698186) (lf 8265006124671490523280)) (node (lf 8781650092016033906830) (lf 105012487651336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 1062972120223285308) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892968591) (lf 3391835) (lf 7453313359374526644262) (lf 13892968591)) (node (lf 62126769446959) (lf 116559910174766) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443416725) (lf 1004393986301149204) (lf 16443416725) (lf 16443416725)) (node (lf 13724936101522781798484) (lf 1062964968028889170) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838675991) (lf 5756068777307456864272) (lf 1044936275599491120) (lf 5838675991)) (node (lf 16711622839) (lf 138550948364346) (lf 16711622839) (lf 16711622839)) (node (lf 12839366271999406669852) (lf 1099000915765919782) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298289549712696230074) (lf 945830694041813000) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569869) (lf 7084369463003828371480) (lf 9003074055346641010738) (lf 51131384569869)) (node (lf 106115557171361) (lf 117661569302606) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274535) (lf 97862910771250) (lf 7047274535) (lf 7047274535)) (node (lf 8657969249) (lf 1062926485121531916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10201669766) (lf 3277117) (lf 8117414150532183326740) (lf 10201669766)) (node (lf 7046832167) (lf 9150449837458353291292) (lf 7046832167) (lf 7046832167)) (node (lf 131956429430990) (lf 1004413776705437704) (lf 131956429430990) (lf 131956429430990)) (node (lf 70926084186217) (lf 127550328922180) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 114909770817677) (lf 3539297) (lf 8560235097389424853030) (lf 114909770817677)) (node (lf 16308986035) (lf 102266795671606) (lf 16308986035) (lf 16308986035)) (node (lf 15101255893) (lf 81370236354580) (lf 15101255893) (lf 15101255893)) (node (lf 7986798647) (lf 1099008064269221996) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759285257) (lf 9150368766067990708240) (lf 129749620391984) (lf 31337759285257)) (node (lf 102816351084699) (lf 116561118134336) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 1044940128319766570) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 8117396129536604045320) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6936696433977169445004) (lf 105563317338136) (lf 8560226100085774745656) (lf 6936696433977169445004)) (node (lf 1468229559387742214) (lf 123159932829786) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 66528037642343) (lf 1062954527366152242) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195139) (lf 909804095509397516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624270987) (lf 3162439) (lf 8560199058696801173524) (lf 13624270987)) (node (lf 12550758539) (lf 136349911810076) (lf 12550758539) (lf 12550758539)) (node (lf 133605092925651) (lf 860278797688422412) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419347153) (lf 1044943978019749958) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10134659219) (lf 3211631) (lf 9002812842170206535722) (lf 10134659219)) (node (lf 2007225) (lf 136351656640566) (lf 2007225) (lf 2007225)) (node (lf 1794139) (lf 1044940126843371540) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 9002641686692668473352) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416393365) (lf 119856431841296) (lf 1062970465587003440) (lf 12416393365)) (node (lf 1423205656064114716) (lf 9298167925027583557696) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12987084341976450695248) (lf 12818350128) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872510601273245884) (lf 9002920909869565952008) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564833) (lf 113259898847256) (lf 1044938474622844988) (lf 1564833)) (node (lf 1486246156383641610) (lf 8265123242996786741326) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7449960491) (lf 936853738202202168) (lf 7449960491) (lf 7449960491)) (node (lf 3260685) (lf 6936723450620822208532) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 9002758786880050085908) (lf 155653)) (node (lf 1826971) (lf 131951596797976) (lf 8707800054874742849596) (lf 1826971)) (node (lf 128657491869899) (lf 9150566961834990714964) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906726091) (lf 1004423675531460664) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3342663) (lf 9002947938064399990804) (lf 1155085)) (node (lf 1941675) (lf 9298113862040845713436) (lf 1941675) (lf 1941675)) (node (lf 120410953375891) (lf 122604942131212) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837136) (lf 1099000917913403462) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161207443) (lf 3506545) (lf 8117414162626811232298) (lf 14161207443)) (node (lf 1098981675520901268) (lf 138550679928886) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 121510733439179) (lf 1062972117538930708) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 6936642379230459625480) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6789122479188201341064) (lf 113259361976336) (lf 7748461271151486107698) (lf 6789122479188201341064)) (node (lf 16980091067) (lf 1736788) (lf 16980091067) (lf 16980091067)) (node (lf 15101305041) (lf 122608834625584) (lf 15101305041) (lf 15101305041)) (node (lf 1007711) (lf 9003001974662858768392) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 909808493555744788) (lf 1006706695)) (node (lf 6510092321) (lf 9150593950447406153752) (lf 990907372917112900) (lf 6510092321)) (node (lf 131405666967751) (lf 122608834625599) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091627) (lf 936852082962071612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154239495) (lf 3195219) (lf 990883183661023270) (lf 3154239495)) (node (lf 131403384971431) (lf 7822257252446690033710) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 1004423672578670604) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 990906280049344592) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235091) (lf 3375485) (lf 990889780730806320) (lf 117108257235091)) (node (lf 35737953558553) (lf 1523770) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555817045) (lf 1004413778718703654) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 6567806576947399835656) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 85772107743256) (lf 8117477217419641045042) (lf 1286173)) (node (lf 516151) (lf 138552693194836) (lf 516151) (lf 516151)) (node (lf 16242262246) (lf 129757338239024) (lf 16242262246) (lf 16242262246)) (node (lf 1958111) (lf 6789149493632830849036) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 6936804515414115024916) (lf 13356032135)) (node (lf 100617059360903) (lf 7084387479601361141788) (lf 9003056057440805912656) (lf 100617059360903)) (node (lf 62128917192721) (lf 860288693024784392) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 122608834625604) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175837705) (lf 3244381) (lf 846767993974652966) (lf 26939175837705)) (node (lf 62126769446929) (lf 123156980039726) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856248672326) (lf 122605479002132) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549875) (lf 1044956066809110620) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282175639) (lf 83572547584016) (lf 936852081955274800) (lf 12282175639)) (node (lf 136902151184537) (lf 9298239979323086733370) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709890977949) (lf 1004400584847409194) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558125) (lf 6936777487219280986120) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572230805) (lf 8043600154838469885976) (lf 8560136028093227171896) (lf 121506572230805)) (node (lf 1153027620231119008) (lf 117661971955796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 1004413779524010034) (lf 16040927463) (lf 16040927463)) (node (lf 17249050849) (lf 9002812825677532119052) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 5033271307) (lf 3440961) (lf 936830091722784788) (lf 5033271307)) (node (lf 7046897713) (lf 119857237147676) (lf 7046897713) (lf 7046897713)) (node (lf 131956429430928) (lf 990866691188293640) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991999184976) (lf 129757338239044) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 936836693155233932) (lf 3309923) (lf 828755793683021866) (lf 936836693155233932)) (node (lf 12416606357) (lf 105565330604086) (lf 12416606357) (lf 12416606357)) (node (lf 16711868569) (lf 909832138022010900) (lf 16711868569) (lf 16711868569)) (node (lf 16712130743) (lf 630578717843881992) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598984) (lf 7084387473004291375120) (lf 1098989367538040880) (lf 10330428900450345598984)) (node (lf 9224227824150620029098) (lf 136352327729216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 1098971775352168490) (lf 778331) (lf 778331)) (node (lf 141304224653533) (lf 7674692286165279014920) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615890572) (lf 8265006119719660945432) (lf 8560280143281303289912) (lf 8117414157133615890572)) (node (lf 127008023044231) (lf 136354475212896) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 860290895269298232) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293443) (lf 1062926485121695756) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1161938600137375748) (lf 3293461) (lf 765693305077186580) (lf 1161938600137375748)) (node (lf 1564815) (lf 7896134288639582126104) (lf 8707908141265799938108) (lf 1564815)) (node (lf 1053962173398212746) (lf 9150566962934502342742) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846250187) (lf 1062954527768805432) (lf 16846250187) (lf 16846250187))) (node (node (lf 1206973497100812292) (lf 3260747) (lf 8560280123490093989908) (lf 1206973497100812292)) (node (lf 1548429) (lf 9298140883638609985564) (lf 1548429) (lf 1548429)) (node (lf 981902380739747986) (lf 846753702135431180) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7986913395) (lf 990902975072010314) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 3228021) (lf 945849385739649066) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9150539923744552026166) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 105014500917286) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130745) (lf 7748299118475156291592) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959644179) (lf 123154966773776) (lf 7305757427780161077298) (lf 3959644179)) (node (lf 1581245) (lf 1966192) (lf 1581245) (lf 1581245)) (node (lf 15101206689) (lf 114355585286192) (lf 15101206689) (lf 15101206689)) (node (lf 2105595) (lf 6272559594774731063308) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 1044916484390125588) (lf 2617368583)) (node (lf 15100813469) (lf 9298275989428408090648) (lf 1044956066809086020) (lf 15100813469)) (node (lf 113813078204559) (lf 630578720997998600) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554573168874) (lf 1004423675799896124) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9731956871) (lf 3342675) (lf 6936777503711955402790) (lf 9731956871)) (node (lf 1071961176664260750) (lf 105564793733166) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416787) (lf 1062926485121916940) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867123) (lf 1044957723055947856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537345173) (lf 3539325) (lf 846777889042399280) (lf 10537345173)) (node (lf 66524279136281) (lf 136351925076026) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 1004423674323501094) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 8707628889501600137224) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 9150287705672744402968) (lf 8560226096787239862322) (lf 18143888187405)) (node (lf 1564855) (lf 138553095848026) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 860288695843356722) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 765688907030675468) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1677795335) (lf 3359035) (lf 8117396136133673811988) (lf 1677795335)) (node (lf 100067236438150) (lf 8855274910680699322396) (lf 9003056058540317540434) (lf 100067236438150)) (node (lf 12396716473473078771728) (lf 1004406080123928584) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040911055) (lf 114355585286212) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429036952849072140) (lf 3318163) (lf 9002857875967457067046) (lf 82209907429036952849072140)) (node (lf 1378164162030911539) (lf 8855392014166615818286) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 14430134471) (lf 828743701672427540) (lf 14430134471) (lf 14430134471)) (node (lf 16712114389) (lf 1098999268176199772) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159239) (lf 7084252365015470014480) (lf 1062952873400696880) (lf 12282159239)) (node (lf 33539064487963) (lf 116561118134336) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103322218709) (lf 105014769516586) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366077) (lf 8117369107938839773192) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521223348365) (lf 9297978751853001097240) (lf 990893079265837112) (lf 88521223348365)) (node (lf 1459221260487139332) (lf 136353669906516) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040911047) (lf 1004418177570586674) (lf 16040911047) (lf 16040911047)) (node (lf 17249018049) (lf 846753700323491852) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033385995) (lf 3547567) (lf 1062930883168206868) (lf 5033385995)) (node (lf 1342104577880973322) (lf 138548935098396) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 63227757748243) (lf 1062924286098661384) (lf 63227757748243) (lf 63227757748243)) (node (lf 111225898279995991730552880) (lf 909835982755938374) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1543675923) (lf 3309929) (lf 936842186350526506) (lf 1543675923)) (node (lf 1466517) (lf 9298023804341949300790) (lf 1466517) (lf 1466517)) (node (lf 16711950489) (lf 1004417076045676564) (lf 16711950489) (lf 16711950489)) (node (lf 16577781943) (lf 630578719186059272) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 105562780467216) (lf 1062963868517138480) (lf 101715094462601)) (node (lf 1548349) (lf 8265096213702441074752) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 105015708942384) (lf 1827035) (lf 1827035)) (node (lf 139104664395965) (lf 9002857859474782650376) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778267) (lf 1245208) (lf 9003056044246666379320) (lf 778267)) (node (lf 126458200121478) (lf 138555109113976) (lf 126458200121478) (lf 126458200121478)) (node (lf 16644907238) (lf 122607895085112) (lf 16644907238) (lf 16644907238)) (node (lf 3211529) (lf 8560280119092047478796) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 9799024774) (lf 3424537) (lf 7748398204264028389396) (lf 9799024774)) (node (lf 2214830097) (lf 8265096191712208519192) (lf 990900775847247940) (lf 2214830097)) (node (lf 61028331806791) (lf 9150666047623862812768) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 1099000916973879352) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 3457359) (lf 765703200681836582) (lf 86321394720907)) (node (lf 129754989936780) (lf 9150666010240467468316) (lf 129754989936780) (lf 129754989936780)) (node (lf 1744981) (lf 76972189843468) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 1044957722653294666) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182728842672787832836) (lf 3252619) (lf 9002956957358282653738) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 9298276005921082507318) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 1004403883113906214) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641238713) (lf 9002677715489687502856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550643867) (lf 8855391997673941401616) (lf 8560136024794692288562) (lf 12550643867)) (node (lf 16980123837) (lf 117661569302606) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 120959097602096) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 666609715228344332) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 801722102096216084) (lf 9597689991)) (node (lf 12953329809) (lf 95667980976156) (lf 1099005860212703300) (lf 12953329809)) (node (lf 8191291231262545068174) (lf 860278797419986952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 1062952873400721468) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3490135) (lf 9002812839971183280166) (lf 13892706443)) (node (lf 3288719377) (lf 9150449847353957941294) (lf 3288719377) (lf 3288719377)) (node (lf 134704470319253) (lf 1099000914021089292) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250681444) (lf 1004423677276291154) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 954848893111279762) (lf 3441023) (lf 936849882931986480) (lf 954848893111279762)) (node (lf 8120639513) (lf 123157785346106) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 1062940778773078054) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 846751500763267080) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 9150368770466037219352) (lf 8707854092572713254962) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 136355548954736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 846774592856358962) (lf 7449944167) (lf 7449944167)) (node (lf 8658034801) (lf 936825693676109836) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 83572548509830) (lf 3522875) (lf 7453331363877431509012) (lf 83572548509830)) (node (lf 1035927981531652230) (lf 7600923335263932383260) (lf 9003074085033454960744) (lf 1035927981531652230)) (node (lf 123709085573265) (lf 891787499385962504) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 120952655151172) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059465) (lf 3473761) (lf 1098969576328691750) (lf 114908697059465)) (node (lf 12282388627) (lf 9150666020136072118318) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 846758100181942292) (lf 14430036119) (lf 14430036119)) (node (lf 8121147507) (lf 1062977070374420584) (lf 8121147507) (lf 8121147507))) (node (node (lf 1253401) (lf 95667175669776) (lf 115454224400432) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 136352327729216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232520916) (lf 936842187357421610) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672121417788) (lf 828737102790721544) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572181645) (lf 8043618169236979400728) (lf 8560199078488010473528) (lf 121506572181645)) (node (lf 1468229559387799623) (lf 131955757547606) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15503777959) (lf 1044932977064927282) (lf 15503777959) (lf 15503777959)) (node (lf 9482761497348356702400) (lf 8707709956493916209164) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11476770955) (lf 3260741) (lf 7674755343157132083220) (lf 11476770955)) (node (lf 12550791339) (lf 119857237147676) (lf 12550791339) (lf 12550791339)) (node (lf 12470512453668838203410) (lf 1099000913752653832) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 132507192074449) (lf 1004418178912763974) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422740499) (lf 3260781) (lf 6936777505910978658346) (lf 3422740499)) (node (lf 12685090965) (lf 119858981978166) (lf 12685090965) (lf 12685090965)) (node (lf 136353804877976) (lf 990896931314827284) (lf 136353804877976) (lf 136353804877976)) (node (lf 66528440393833) (lf 8117197971152999383048) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805780629) (lf 1179664) (lf 1062964968028782640) (lf 10805780629)) (node (lf 68723839311901) (lf 9298140903429819285568) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313297) (lf 105015977410608) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345000124) (lf 990866690986770440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319067) (lf 131951596797976) (lf 936852081955340348) (lf 1319067)) (node (lf 58829174300683) (lf 8265105228598277226574) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742795) (lf 909832140437930040) (lf 7315742795) (lf 7315742795)) (node (lf 3178765) (lf 9003074034455920082956) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1409392645) (lf 3391773) (lf 828743699055116308) (lf 1409392645)) (node (lf 4362346521) (lf 8265123213309972791320) (lf 945870276460675140) (lf 4362346521)) (node (lf 100949364644900102929432590) (lf 122605479125012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639371844329750628) (lf 122608163520572) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 85771571798154) (lf 3244369) (lf 846767993437683750) (lf 85771571798154)) (node (lf 91277957943850287122169894) (lf 100067235512366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135158341) (lf 936825694683004940) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 1098989372571549770) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046450943836164) (lf 3506553) (lf 846774590507466800) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 8265006138411358617658) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 122606687125542) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018041) (lf 8117315064743311228936) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627467) (lf 6715317487938654404632) (lf 1044932977064706098) (lf 12550627467)) (node (lf 16980091037) (lf 119860995244116) (lf 16980091037) (lf 16980091037)) (node (lf 1594336947366314084) (lf 127556167467056) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2056383) (lf 8117234002149041668108) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 7748434233061047418900) (lf 11208351879)) (node (lf 1368103) (lf 9297942725255005323292) (lf 9003056054142271029322) (lf 1368103)) (node (lf 1712209) (lf 74773166424072) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 1098983325056270396) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3440987) (lf 7674674288259443916838) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 123156980039726) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206549) (lf 860280997248581652) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936103172250566740) (lf 1062972121699680338) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5838659603) (lf 6420151563962208682000) (lf 1062950674377408560) (lf 5838659603)) (node (lf 136901614297241) (lf 8043744288718243676218) (lf 136901614297241) (lf 136901614297241)) (node (lf 105181121531399715726983196) (lf 105014769352746) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2072701) (lf 990866690986606600) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 100065759117336) (lf 846777889579302968) (lf 85837127537679366701088780)) (node (lf 869299194305118368) (lf 119860592590926) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449927751) (lf 122607492431922) (lf 7449927751) (lf 7449927751)) (node (lf 8657969217) (lf 1098955282677366796) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10201727113) (lf 3326269) (lf 8560136008302017871892) (lf 10201727113)) (node (lf 3825524745) (lf 9298023790048298139676) (lf 3825524745) (lf 3825524745)) (node (lf 123159329751184) (lf 936823495659749384) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129722695761) (lf 127558314950724) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 3162467) (lf 9002956955159259398182) (lf 114909770817673)) (node (lf 16308920467) (lf 8264979114614571089974) (lf 16308920467) (lf 16308920467)) (node (lf 16711868629) (lf 122605479165972) (lf 16711868629) (lf 16711868629)) (node (lf 7986667575) (lf 1099008059235991647) (lf 7986667575) (lf 7986667575))) (node (node (lf 84626873552489231146975240) (lf 9297942718657935556624) (lf 134148203774000) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 117660629778496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135028616763703452) (lf 1044928579018416170) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180221) (lf 8560117987306438590472) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117288054694580748428) (lf 105563317338136) (lf 8707800052675719594040) (lf 8117288054694580748428)) (node (lf 12027736550504854511622) (lf 131956025983066) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8121032807) (lf 1062947375842844722) (lf 8121032807) (lf 8121032807)) (node (lf 3219847) (lf 936825693676273676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476885643) (lf 3211591) (lf 7748569341049868779540) (lf 11476885643)) (node (lf 15772115115) (lf 138548935098396) (lf 15772115115) (lf 15772115115)) (node (lf 118211795902611) (lf 747674510333100044) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419314385) (lf 1044943972181205062) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 3285391) (lf 7453313361573549899818) (lf 10403094675)) (node (lf 16443187349) (lf 116560447045686) (lf 16443187349) (lf 16443187349)) (node (lf 51133398278219) (lf 1044916484390510612) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515448) (lf 6272559592575707807752) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715631349897) (lf 123154966773776) (lf 1098999263142838320) (lf 101715631349897)) (node (lf 1423205656265465884) (lf 9150666030031676768320) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 12986944728738600452128) (lf 6375899184) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056887) (lf 8117504215927661133832) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 116558433779736) (lf 1062952873400762428) (lf 1826977)) (node (lf 1486246157188947978) (lf 9298276019115222040654) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 8255266891) (lf 945860937456959544) (lf 8255266891) (lf 8255266891)) (node (lf 3293453) (lf 747678906567671828) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 765693303735009300) (lf 90119)) (node (lf 1237135) (lf 136349643374616) (lf 9002956967253887303740) (lf 1237135)) (node (lf 119860593516682) (lf 9150593983432754987092) (lf 119860593516682) (lf 119860593516682)) (node (lf 15906726059) (lf 1044940129259290680) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3162443) (lf 8117513229723985657876) (lf 15944059559947)) (node (lf 12684976269) (lf 8043744272225569259548) (lf 12684976269) (lf 12684976269)) (node (lf 133605092909203) (lf 1004400582834143244) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731804368) (lf 936859779543466058) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013756563) (lf 3539313) (lf 8707709972986590625834) (lf 12013756563)) (node (lf 1499191) (lf 7822347328837284118582) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 1098983322371915796) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130805) (lf 666607516205088776) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269787) (lf 116557896908816) (lf 8117396152626348228658) (lf 1269787)) (node (lf 12685107357) (lf 1753174) (lf 12685107357) (lf 12685107357)) (node (lf 17248821469) (lf 111057050353712) (lf 17248821469) (lf 17248821469)) (node (lf 974959) (lf 9003056017858387312648) (lf 974959) (lf 974959)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 936830091722620948) (lf 1543577607)) (node (lf 10805813401) (lf 9298167903037351002136) (lf 1044950569250865220) (lf 10805813401)) (node (lf 114912858267791) (lf 115461539487826) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177963) (lf 945859282216828988) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301723143) (lf 3227987) (lf 1044926379994775590) (lf 5301723143)) (node (lf 131403384938639) (lf 8264979110216524578862) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045589) (lf 1044940126306500620) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 990906273606893648) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 3391869) (lf 1044932977064558640) (lf 10537312403)) (node (lf 66524816023607) (lf 113262180548666) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 936839988334166054) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 6936741458422261956616) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944730714125) (lf 8043483061248158040088) (lf 8707773027779420438578) (lf 15944730714125)) (node (lf 516143) (lf 119861129461846) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 134153237332016) (lf 7315726437) (lf 7315726437)) (node (lf 1958079) (lf 747674508521160716) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 828743699860488212) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 102265050841116) (lf 9003074071839315427408) (lf 127005875364007)) (node (lf 1513271053890756686) (lf 1004403881100640264) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194287) (lf 111063492804676) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 3277149) (lf 7305757421183091310630) (lf 44531361882121)) (node (lf 1466419) (lf 131953073193006) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 860285395295158292) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662549) (lf 1044957723861254236) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429659287) (lf 8855121781696298680336) (lf 945859281344233520) (lf 14429659287)) (node (lf 1116998273120780440) (lf 9298276008120105762874) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 139103053766869) (lf 860288695306485802) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889558077) (lf 801715505026449416) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 103914386186381) (lf 8264961083723387158552) (lf 8707709980683172020280) (lf 103914386186381)) (node (lf 178127595274309) (lf 119860995244116) (lf 178127595274309) (lf 178127595274309)) (node (lf 16577798375) (lf 936846585403932722) (lf 16577798375) (lf 16577798375)) (node (lf 17249050817) (lf 7674674273965792755724) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2885804043) (lf 3473729) (lf 945837291111743508) (lf 2885804043)) (node (lf 7046832137) (lf 123155772080156) (lf 7046832137) (lf 7046832137)) (node (lf 1728595) (lf 1004423672310235144) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184944) (lf 134153237332036) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 936836693155233928) (lf 3342691) (lf 846770192460939306) (lf 936836693155233928)) (node (lf 16443187379) (lf 7822284278442500816950) (lf 16443187379) (lf 16443187379)) (node (lf 16711950549) (lf 909808494965243924) (lf 16711950549) (lf 16711950549)) (node (lf 16577880279) (lf 6567671468958578475016) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345582600) (lf 102264245534736) (lf 945870276460675120) (lf 10330428900450345582600)) (node (lf 9224227824150620029082) (lf 138551351017536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 1099000916034355242) (lf 778327) (lf 778327)) (node (lf 141304224522429) (lf 8117414143935113560072) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778273) (lf 8855301930079440338968) (lf 8707854095871248138296) (lf 778273)) (node (lf 126458200178887) (lf 138553498501216) (lf 126458200178887) (lf 126458200178887)) (node (lf 136355549880550) (lf 1004406083345154104) (lf 136355549880550) (lf 136355549880550)) (node (lf 3318163) (lf 1098955282677530636) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 7305676346494193844244) (lf 1138823)) (node (lf 1826959) (lf 9150512885654113337368) (lf 9003056046445689634876) (lf 1826959)) (node (lf 1695823) (lf 9298140915524447191126) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 1062950674377728056) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206980094371930122) (lf 3293515) (lf 9003001981259928535060) (lf 1206980094371930122)) (node (lf 1941693) (lf 8855446047466539712540) (lf 1941693) (lf 1941693)) (node (lf 1089988771796639890) (lf 1004406080392364044) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7852679251) (lf 1004423676739420234) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 3277173) (lf 990885382684442666) (lf 1220629)) (node (lf 101717107957911) (lf 9298113876334496874550) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139035) (lf 860285396503117862) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283625) (lf 8117233999950018412552) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 131951059927056) (lf 7674692309255023198258) (lf 6107389979)) (node (lf 12953559197) (lf 2031736) (lf 12953559197) (lf 12953559197)) (node (lf 9445746397716005126304) (lf 115461539381296) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105591) (lf 666609713886167052) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 1062930883168043028) (lf 4764852231)) (node (lf 10805780625) (lf 6862972507520915324956) (lf 1062970465587003460) (lf 10805780625)) (node (lf 131405532717199) (lf 860268901815189512) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 1044940129527726140) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3359063) (lf 801731997700866086) (lf 11745239183)) (node (lf 1071961176664227982) (lf 105564793733166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916693) (lf 1062972117002059788) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867109) (lf 1062963868517261392) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 117108525703317) (lf 3359103) (lf 101159633616944) (lf 117108525703317)) (node (lf 4362543129) (lf 113262180548666) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605853) (lf 1044926379995160614) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 9002776794681489833992) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477269) (lf 9297861658262689251352) (lf 8560235103986494619698) (lf 33537319477269)) (node (lf 1564847) (lf 131956428636256) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1004403883919212594) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 828739301008605196) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1677860873) (lf 3391803) (lf 8560117993903508357140) (lf 1677860873)) (node (lf 126456052433063) (lf 9150422815860589019164) (lf 9003074072938827055186) (lf 126456052433063)) (node (lf 12396716473473078771728) (lf 105012487815176) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040911023) (lf 122609505796164) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429036952849072136) (lf 3375457) (lf 945847186716393510) (lf 82209907429036952849072136)) (node (lf 1378164161762451474) (lf 9298140893534214635566) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 16577650899) (lf 1004403881905946644) (lf 16577650899) (lf 16577650899)) (node (lf 16980549845) (lf 1099000919389798492) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 85771570872336) (lf 1098981670956531760) (lf 14429642887)) (node (lf 67624059232307) (lf 119859653066816) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709890928797) (lf 93464864260138) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329235005) (lf 8707664918298619166728) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506840682645) (lf 7084387477402337886232) (lf 1044936275599589432) (lf 121506840682645)) (node (lf 1459221260487139332) (lf 138552693194836) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040911015) (lf 990889780932476978) (lf 16040911015) (lf 16040911015)) (node (lf 17248952545) (lf 7674692288364302270476) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 5033517067) (lf 3178821) (lf 1098959680724041748) (lf 5033517067)) (node (lf 1342130966965370923) (lf 113260167282716) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12470512453668972429395) (lf 1098953083654234120) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 111225898279994892218925104) (lf 1004413780866187334) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1812111379) (lf 3178861) (lf 990885382684278826) (lf 1812111379)) (node (lf 2007219) (lf 1490998) (lf 2007219) (lf 2007219)) (node (lf 136354475983060) (lf 945860935041040404) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577650871) (lf 7453115184498247565320) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 105562780467216) (lf 1098992666072973360) (lf 10268893321)) (node (lf 35738222026781) (lf 8855392024062220468288) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 101161445556272) (lf 1827031) (lf 1827031)) (node (lf 139104127525053) (lf 909801896486141960) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 188431) (lf 116558433779736) (lf 9003074058645175894072) (lf 188431)) (node (lf 1035945575865442438) (lf 7896161339924160348238) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16644964585) (lf 891817741928415288) (lf 16644964585) (lf 16644964585)) (node (lf 3227913) (lf 9003001976861882023948) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 872488965) (lf 3490073) (lf 8117333085738890510356) (lf 872488965)) (node (lf 4362346525) (lf 9150539907251877609496) (lf 1062958370958917700) (lf 4362346525)) (node (lf 44535523106831) (lf 9298240000213807661152) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930661) (lf 103358656929852) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940491) (lf 3490127) (lf 9002776811174164250662) (lf 9731940491)) (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 122604942295052) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 1062960575552520266) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 9003056036550084984874) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 105565599039546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 860290894061338662) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114361) (lf 747672308155727880) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698127515) (lf 9298140877041540218896) (lf 8707709977384637136946) (lf 14698127515)) (node (lf 139101174472861) (lf 119860592590926) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 120952655151152) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 7305712375291212873748) (lf 10134560903)) (node (lf 15100813457) (lf 7822203199355556839452) (lf 1099008059235991620) (lf 15100813457)) (node (lf 8781650092566125297806) (lf 747672311309844488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 1062954528037240892) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3539287) (lf 6936804525309719674918) (lf 11745222791)) (node (lf 7583703087) (lf 9298023799943902789678) (lf 7583703087) (lf 7583703087)) (node (lf 16443482325) (lf 860278798225293332) (lf 16443482325) (lf 16443482325)) (node (lf 13724936103172250681428) (lf 1044950569250971730) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1237015) (lf 3506559) (lf 945857082320945200) (lf 1237015)) (node (lf 12953526455) (lf 131953878499386) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556701) (lf 1062972118746890278) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 74771354484744) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 9297942723055982067736) (lf 8707908135768241799218) (lf 51129237020685)) (node (lf 96718788228421268288176160) (lf 138555109113976) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7986815079) (lf 1004406082942500914) (lf 7986815079) (lf 7986815079)) (node (lf 8658034785) (lf 990868890009862156) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 83572548509830) (lf 3178813) (lf 7674692292762348781588) (lf 83572548509830)) (node (lf 3825606695) (lf 8265006121918684200988) (lf 3825606695) (lf 3825606695)) (node (lf 132505178595473) (lf 1004411577682149384) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946281) (lf 122610311200836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 3490145) (lf 8117504232420335550502) (lf 88520417976457)) (node (lf 16308953267) (lf 9298239972726016966702) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 1004406080929234964) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 1099005865245966440) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 95667175669776) (lf 120952453627952) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 138551351017536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 1004418177033715754) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067245805) (lf 7453313342881852227592) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730837) (lf 9150422813661565763608) (lf 7748569360841078079544) (lf 121508719730837)) (node (lf 1468220762757849094) (lf 136353804124246) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9076870068535266164902) (lf 1044957721042681906) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162371) (lf 9002857861673805905932) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624254603) (lf 3293509) (lf 7748542319452104507412) (lf 13624254603)) (node (lf 11745452171) (lf 123155772080156) (lf 11745452171) (lf 11745452171)) (node (lf 12470512453668972421138) (lf 666609717040283660) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 141303419347177) (lf 990900776048754758) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3422773267) (lf 3309933) (lf 8560090984400371990570) (lf 3422773267)) (node (lf 16443220153) (lf 123157516910646) (lf 16443220153) (lf 16443220153)) (node (lf 136354475983000) (lf 990873288258060308) (lf 136354475983000) (lf 136354475983000)) (node (lf 70926621122665) (lf 8559919828922833928200) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101715094446217) (lf 116557896908816) (lf 1098993765584617520) (lf 101715094446217)) (node (lf 1423172670715281436) (lf 8855446067257749012544) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 53332555735073) (lf 103360468844592) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513899808129212) (lf 1062924286098440200) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319063) (lf 136349643374616) (lf 945859281344299068) (lf 1319063)) (node (lf 1486246157188972619) (lf 9150548944137946316878) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7315742763) (lf 909828286174543928) (lf 7315742763) (lf 7315742763)) (node (lf 3195149) (lf 747678905225494548) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 4630618117) (lf 3440925) (lf 846758097833033748) (lf 4630618117)) (node (lf 6509830169) (lf 9150566928849641881624) (lf 990906273405468740) (lf 6509830169)) (node (lf 114912858300615) (lf 105013293342740) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441600868458) (lf 891816086688284732) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 3154255887) (lf 3293521) (lf 91264028901414) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 7084387489496965791790) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 945832893937762316) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 1099000918181838922) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046451145187332) (lf 3539321) (lf 97861098684464) (lf 10182981046451145187332)) (node (lf 9076653868811560468630) (lf 8855301948771138011194) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 891803992060379174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712016057) (lf 8560036922513145774088) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698111115) (lf 6862891440528599253016) (lf 1062947375842623538) (lf 14698111115)) (node (lf 16980091037) (lf 123159530176596) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 127550328922160) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 8559955859918876213260) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 8117369114535909539860) (lf 13355835527)) (node (lf 3691372583) (lf 7084369465202851627036) (lf 9003074068540780544074) (lf 3691372583)) (node (lf 62128917192783) (lf 122604673695752) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 1099000917242314812) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187857) (lf 3490139) (lf 8117396146029278461990) (lf 1187857)) (node (lf 4362477585) (lf 131953073193006) (lf 4362477585) (lf 4362477585)) (node (lf 1098999269653364884) (lf 1004396185324437524) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028083) (lf 1098993770618060882) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 6715299469142098378768) (lf 1098979471933243440) (lf 5838921751)) (node (lf 12953526425) (lf 9150566947541339553850) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 93464864096298) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732084845) (lf 1044909887320358920) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 100065759117336) (lf 7453331383668640809016) (lf 85837127663781805736280084)) (node (lf 1153027620231151800) (lf 123159127523406) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 891817741525762098) (lf 7449927719) (lf 7449927719)) (node (lf 8657838145) (lf 6936777489418304241676) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1138699) (lf 3350935) (lf 9002857866071852417044) (lf 1138699)) (node (lf 7046897703) (lf 1277980) (lf 7046897703) (lf 7046897703)) (node (lf 131955422773392) (lf 945830694914506760) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129722695729) (lf 129749620391999) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 3195235) (lf 8560280133385698639910) (lf 720655664502898824)) (node (lf 1089973376620322962) (lf 9150422830154240180278) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14430150809) (lf 891817739512496148) (lf 14430150809) (lf 14430150809)) (node (lf 16712130803) (lf 1099008066416705644) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330320810210796666888) (lf 100065222246416) (lf 936857579513495600) (lf 10330320810210796666888)) (node (lf 138001260109979) (lf 119859653066816) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232471708) (lf 1044957720505810986) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067049149) (lf 8707691939896383438856) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615939732) (lf 7600923333064909127704) (lf 8117513249515194957880) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 136354072559706) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161893) (lf 1062972119552196658) (lf 7584161893) (lf 7584161893)) (node (lf 3227907) (lf 945832893065232396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13624369291) (lf 3227975) (lf 8117504222524730900500) (lf 13624369291)) (node (lf 1053944579064422538) (lf 7896134290838605381660) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361361107) (lf 1004393985764278284) (lf 133605361361107) (lf 133605361361107)) (node (lf 9445818464107210014928) (lf 1062958370959122502) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013707411) (lf 3441009) (lf 9002839863767970807850) (lf 12013707411)) (node (lf 1548437) (lf 117659958689846) (lf 1548437) (lf 1548437)) (node (lf 67626206978123) (lf 1044957719029415956) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872496543863466164280) (lf 666607514862911496) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780617) (lf 131951059927056) (lf 1062977062656868400) (lf 10805780617)) (node (lf 12953559227) (lf 9298239982621621616704) (lf 12953559227) (lf 12953559227)) (node (lf 12987084341976450695200) (lf 14965833776) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 9002947931467330224136) (lf 1056879) (lf 1056879))) (node (node (lf 1269911) (lf 117657945423896) (lf 1098981670956597308) (lf 1269911)) (node (lf 12175328519692063694858) (lf 8043744303011894837332) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7181262891) (lf 1004418177973239864) (lf 7181262891) (lf 7181262891)) (node (lf 3326221) (lf 7748380189865518874644) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p39511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc9c753cb909222d646c88b4908f246c42353c9a27a1d3489f53c78c8e1a029e2c27506c54f0e0278f32a78308bc07353bf809e3cd29dec6b927770f349dcc87712214356078938e9fff3ffc86a53b784620f0a9dac80d12214ece01e80b304a14ec62e985cb0e414ebe0cf92a0854f1eac153821087df01142ea83ee816702dc0598014a75b0eb4372814506354d8e2b187bf0afd3ede8159149036a3eda867d0cf065e4d8a96bc72d0a961dd2867d2d713b53ffe9d68fff0952433a9d6c4a1093a3ff29d5c3af015e4a8a9d4c189037d48962509224a74f12a42509226a74b067c0558210904721b441153a3831e1c9c2348500a74308bc0c2539f8e5e0d922c1c5630b054e762b7856b09dd4e6e2e585eca733190c32085a4a72f0eb40a283169233246c48c49bb866a0cac19889baa727026c0f14f0f9ed23bdc0da8f109deb4e4c77a81b903763b8277acf0f036a3bd29cac5cb0bd14e4e7828eeb036e3d9a9c8c0e910dd48c68479231093e492a9c7c02102364e1e99b83cc95d71a9c9c349cb95d6272a9c6c1930132076a9c5c7c30c561dca86ad00521ba127c86a52079a123b0424f8e6aa0bf417c903849f23fd4e268ae9031093e45da9c3c10b091d4e164fb804f13010d9e1d58366a70707d40ff8184a70300e402a483790be20da575c32f06522baa9bfc1fd041606124e5c9cb064627a29bec10109214dee9b89374a6f3004402a53778ade15ac27953758072094a9b9c56d0ade122a9b8c5d30b9e1eaa9b7c22703094db6080848ea6d71cbc1b3536996ca29ec1b78b38a6cf17dc96152e18f864b829b2c7c707814d8e4de832313b54d8631485a4a6bf05e402d535d863a05140a6805aa6b717241f553598b96093a1b4c3ab06d14d5e1d5872f06d14d56114809b01c90abe1d782aea6a70ea411583bc84db018c136535185564d3e327864b0b494d360318272878b1f4c1e2534b8b560f329a4d3491e66031c7d753498192032c7744bdd97ba2fac2938be2a68f1ebc3a9527d8bfe49f49a05345803e4cfa9a1c3ab0d321a741b2534180de09ca99fc5af079d21de4668876901b2334406533d866a1ae299dc1b726734abc96e933790f2203e42f880ea66b167c2d0873aa4df175493753338b964bfa998c3a90fa608e41e0532f8fa608e41e1532d815e0392995c39726531f1c1e153278f660ed2992c5630f7611142c05323846a0f0a3bdc09b01321dec01e8014a64316bc1e5531f9f660a348a0531d80c64b2298dc5ad0e9a188298cc0e9100d4c5e97f87c10f554c562b8856f07dd4c4e11b92fc8e171c2c38d87aa907701bc13840e9924220ea071c0e903f2038a4a9c2b70582254a988c0b101c14c3e2d286bf0c594c360858492a617006c1e580510fdb1fb443852e587424b92984c01b07954c1e03b8406a60b065c0c98406a60715bc93a80150322084241cc93110714c06468881d9252207297fc72b0e52169297ec0af01cd4bee03b8408a5f3183420287310b494bde1d483c4a5eb1cb42a58776a5e718dc15b866c886f15c405d8436a5e301dc20552ef8e6211fc28e52ed8a964bae1cf8778a5d3158c11292e50b024b9e43488d791b2235a972c22507714b8e1d5873725c319043d552df8ada0eac39c87aa83cb02bc11a80de83c7078c0fa81e4a58716749618620a5bb12a496dc0f102394b6619792d786522b9296ac5c300660f6a969c19900291fb649187eca5a3191c34252cf8e5e1eaa966c7c30ee14b2e3a58620a593005c063808ca58f1f6443752c58b3a4b0e477892111b94b063a584a70d754afe2fa861ca57b17dc30e52bb87964ae631092b790e623ce48a88f2a5671d3435d482fa56620ba3f1c7e3121e1aea95ac6ef02a20c6a443c8872567248443752b1836e0242957c5b1004212a41e752ad8cee19c43d552ab894203cc08e4825843207cc2bf88251262233a405c68f01e611d2387c8fd10151c16382870f0f554aa609d86d7254f0594380891d902e236448e52a58c8a1a12951c647055d21161d281390db20c2c38088451262245a950c72d0a394a7e38486898e321eaa311c3110c3f010412945938c46164c30f46838d061e44344529d8bea188294dc6110102102294cd29920be0bec822529986020bcc828528fa51e3eca94bc73706c94a562d286530d321eaa949c00525154a4607e80fb04214a3e148915a886f194421b528d875e0ab292cc5710ca210ea3bdc1c3039a026410880fb24b11de63bc878d0ef5496604e80150386073492c528b8d220b3a944c14506720612943c571086d220e46688829f773eec417487b9242221a3ecc7d910f54a16490882ea50721f4444527f8bee49fa940c147042122a63f188a891d716e41ec47dd8fba23aa41fc7e3107d21f63ee887ca4ff23bc310527d87f61f9c41a527b8c4249e64438fbb924223ba447cfb1051e3eea154c3af05511f9e3f3888ea4ef20f4418c9151061200646a8903100149d60a5814f002949ce0a68149002949c60a1814100290f0e1d483c2a4df01141294925909a24c449243b787420eda936c6630cc247aa935c1f703fe0782934c193032e102a933c1f904020782932c4a3092e478a931c7950f1a06541b35261a4c2198432e914aa4c34534331920ca4bf471432e91c6a4bb2e345c5844512e9496e01e92598082084292bc2250769) (ReplayFast.packedGroup 6 0x4fa2a4fc08d293b1ffc43c549b85164b42a4cc79d0eed512e116944aa92f4d2c00a4055a69601529e2d3c50afd525610080e6a927205443283b8902718ac34241678426044c0b388130379524640e81c0a91f065c2a281e0a7fb08949fe548d81560392a45c1a106cd4a8625a92a0a913089c0f05487876e0704a42c82110d1505e3e29416a8ab1f0c31592d0a8a7515413a83c303ea07e4a2954838fa24c8aa40c5850eed20fe41f87e0a89b0624a26547f8322064c00a544d86e65132994c235265151f60cb81e0a8f706549ab54798f1e1e5c3bb5477812251d631094738ffe23e2a38c7c50e5e1ddaa37c6e70f55106e31e841a8d431a843d5546d845651ae3e883c2a8d318f414f54678d222372a32c791055d518e00f8090a8c300ec02b545f8e6e0da2a2ec72d0a861dda402c09f0c6e2012a2dc275285608049ab545986ea1ecc1db463b842a515c1b9863aa8af14d43d88580a8ab09d43c6879106d20804a155453a85651463cc8368a89f0624a26c72506b1512e3e7858ea50315bc94054498fa21a1aa23c90f10c551160908014a887225c47353d78b064f5c0b2544183822074468857ca87f20042c1543d840e06129f9c3b527e60592a1dd27306391076054841ca8731ce42905437812e0052a1ac5210a3e11e42af54338dba04fc265463b8e4a06241d185350f6208642b188cf11a2213440e890f06b20d5c0df81c10eaa1d4c4a980630bee1a44078861d11de4a1407488dd04e20b3c36d863b11c550c611780dea85f051418d53f98c6a4fe2a14c637057650a2a16c0af285709d49465429a80e241c3355427903a209aa12c755125b208c4965423831e140aa10c1450639507e01c8250a7bf4f7c2c0541d8b960942a0dc18300b9506609d8164a82f08b42a8858ea82b065c28f54138c6a106aa08c5d507d9503e10080e0a81b062c297940b8e46140aa04c227025e07729fad3f50cd520660d087390a3d1dfe08981be8cdf206446046698cde1dfc3345407842e5012a00d40111af21a446b8582a80b1ef41db4803900621a2a01c0af251950063df83b6a7ff02bc9f553fd8f7e0edc9fdd2e70b014fe6050841aa7ef2404336490790d6241a409c81d10254fd69f78582a7e7205c43453f1a69601629f7c8d712094fb6057827527d7191c94653e98ca24a329f3c63d05414f962e59374a7c717242f653e1915221d29efc755278b243c46843c587520f129d2c86911ae4d8a9d1c87710554d7641b882ca6a308ac97b534b806a00dc108533b8fca20aa993c23125ed4ba60f988e6900b03343358805120d4b863228438a5bb003c02a52cb8b624ef2960c6450cfd49f624e9020a4af214c3d8853511ae15fa4e5c647055526ee42a88da92a71d4c2d68754854f0ebc15348258ac6209249cc3ad26b924de1d79350926b16b496049338b5a4b2a1d0c3a125d12116196884492630eac9e2492f8ada4e92494c5652745249e00d934a92471cac970492180de49f248dc9bb13952456161895292070e8499348d980424cea41dc5ff107523363e88684917f008496e43b987420ee214fc3a7053d16062b1858086170e9418542a1874e0a821aac3a306a90a761d3829c90db0e8492b43b587420ed2281c5650a05106e2b4841a905321b4414486b90da21aa42ac86d10a9212e436884a903321b440c480590da20120f9c8d903e5208646c8820912f236444b485f91b222fa401c8d91005205e46c8816801b217c006485d90be21723ffc85f0ffd1fce42f87f29087217c42147e5919a1f92464c8cd1191227e466889e8ffb23343fe48ab919a22aa480c9031201225648188949167246c459490f9252249a45dc9291175213e494884e91c724c447148b9926222e2457c931115d224e4988892909b24c442648fd91fa243a463c8fd118d216e47e885a918b2454462489d922a2272445c9151115216648a88588ff324543fc463f924618fa44dc9231135237649088dc8faf24843eb48a39242228a3c5c9390f1523ee499878a91cf24dc3c548e5926a1e2a471c92f0f1518fe47d863e8b3b238c2ce48e191c2167246fc8df0b39237646e859c905b239c2ce482b91ca16720f9c82b03e520a641681f28fd320a40f9400d8fd200323f2c7e500191f863f0800c8fbf1f7c00647db8fb600323ebc7d700190d5e1d1835686b30e8c1ac45018aca1402262c567098913262b384c8898f159c26344cb8ace132a20ec569083915fe2b1857e8af7158c2bd457d8ac615f29d7c56d275d4d8e1129362a73f0eac9cf52a18ada4a829b2c3a926c90f1611c83c4a6d70eac9b5532584464c92972c7bf25c94d062ff9340a61b1a9c98652ef8ada4bba951c3af25454a5e1d5929685570ebc15542b1875e0ac221dc571087514662b68518886b15c421a44338ae210ca21cc57108710c661d68318863b0eb418e431f875a0c7a1b5c3ab06d50d961d5836486c70eac1b144d98ade136218bc3ad062d0c6e1d6831a877f0ea41df43c187520f021dec3a9077914862b685208a3b15b428e451b8ada146a28fc56d0a3d163e2b5858ea75b0cf49d6532b84564caa95ac3ad25694f763238686a7b703c4167931902394f66073803d04a14f5e469881592362052156c24d04a6173c15653d5855202dc0578054a7a714241084827904e07ca9e8c02107994f3e9c3811ca79b)) (q (ReplayFast.packedGroup 6 0x1ee413383a088db006caa983ab075e0eb4127859f049a003c13f85b30b4200440119559122a26e43ce82031b7e36b46a182f905f6331c6f084a9079a21bc3ec83d907b6103c26084091b8617fc03788dd0fae11b46e58c69891e124c255851e922b0b24a93826904ca30ea164c9b91cb224546ad9527041a07ec1648ed1051e0a446ce80df194e549c63480c51c5e0eac0fd820304c655647038dd305f20d2c67d81db036a252a164c9b91cb224546ad95531cf6549c634802b00360eb41d7824d049e5564007859f0b66374c1648e910812103c1ec87d910de0f2a48ad52718d2006c10681fb075e0ea4ab28e91050a3b442fa83cb10e623cc141861d1b3a037c48a49b9ab1239642d885af1dae3b4417d89b9050a356a4dcd5891cb216c476b95271c0e31a410483ab03f60eb41d482ef06020c0c6e98e2f19f606141a5815b139e0c8c4dc5589aa4e08241d581fb04060eb41d785a70b5616a47308e67189e093412783032ab20a44007859f05f60c0466c81851b72324c0ed827f1bd238640ad81b51a9a0d2c4cf558783720472ac2c59f0c59560e1cd862cab031b44abfc5a30c5955f60bc8056aaf724740b04b0d86462c32abcc60525f555de3b486d0aaeb1a4447e86b8aae71414245557189524352ab7c3b306f955b63fa8088aad3220cab48408aab30eac1d683af049a093c0089558aad7167c2d992fb2ad3103c1ec556780c60232165c58508c90b262fb83ab075a01bc1e5886f11ba1f5c16582c915b555961d583af2ac71844040827e9d2f16e43ec88dd11d617fc2fb840f08123a5aab0c5f711b9557e2ff83faaabb167c204555b875a0ebc9ac55598b420b7aaabc569015207caaaac87d0fb5554e1d683af2aa317540228254aa9f1814978554d80ae552e007809ca90b52140df43d58b720f52964c50525e134e62668d3380760fb268cc06f0bfe0ff268bc0652591344e2c284f09a1f1a6c3684d0d87560eb4685c10b0d4e0b7a65bc6050c5931ee2c284f8986b23cc30d4ad980060014139927705a1297622b80e6948b1e741d58795075e0ea4522828305220a346868d0b1a66345c52e8d1305f60b8c69c87731a1e1d341a58aab05662c8a52eca45051a345c1418d0b1a1a0a441d587a70f2a0ebc1d483b315b20bbc687834b153e0ad415b826312ca297458f4ad99a2e34341d98d330f3a1e9c3ca83af075234e43b9874d156e0ad415b826312e62dfc52ecc3501b21a12522cad9196e29146898a5d1a2e0ba4180828f1a1e34e469985ad18f6007468c95498d2203c4aa482cf108203a44068909267b4cf408d554986520cacaa2c11b276a1ae252ecd131a1a32dc63d81fb04060ea41b681b50766076c5294a459a1a2b6465b8c7b0f3a0eac0fd8203075e0ea417982fb05c6345c0ed8d391a1e06d4aa28a4514620d2c15b8d0b14b20a149c58a5d1a65551668b83ab075e55141428d0b0696551e1598a2eaa8b34e468b879d0f2a0ebc69987730e9a0acc51e4a5d8e9a297256ccd0d05fe345c1768d0f05f2344c18183ab075a0ea41d995452a8e0a14685834b15b20ca40bc89ceaa8f345c6898d390f3a1e541d683a91a661dcc3a68aed065205e44f5554584c630d2aa1c65f0c3955060318090aa7f16142af553d869654ee2fb934caa730d2c16855378b7254d601583daaa6713349b65531899a54be2e483ecaa5b1a5407c84729a3312a468c552b8d221ae29e5d3cb099554a634d937caa4f0eb41d7952580720932a64c6372991548e22b92e0aa4316841f5951f890e1362350c6a50d4154763928754aa37161422e54a7802a02cca5355198f9e08dc22c858eaa2f1f5c403811aaa2b1e3c3cf8680aa271b5c09d84caaa2308c41de550f83421ce428e550d815602b400a550b83260644a84c0530029200e40183b8aa0f06241abc72506ad52c611c94b0aa0b1bb418f439387260f0aa6fc6dd027e0c2aa6ec235015e537ca6e928caa0714d40e0550182761b5c26454f5846a53d2a7fc3410f9a4bda400c18906e62002a12c37328492006400944ea9fb0e34a4154fba4e6005416a831aa9bb1e44a6e54df8506537aa7cc4ad09b153ae19694eaa9ef0cb409c86d9061553d61c683bca9e712c429054f182a213624d7c527135d1c8e39193dea9df087c0b254ed8dae1bf2a75c13929b1537e0f294df015e1e441578039046a0e341de833f00b553a60c881daa9cf04240828210a9cb12042ad54e388f213daa70c43b08b5537e11a94dd871a0f0aa6dc00f00b553663db93d7843e4f5a994c3912651535e0ca838303b553561d581950421534e2a2858ea9a306541b454cf945a149c50f54ab8ca202ec21c547b86b2218e427886287170e2ca3d54238e4e508a400d4ab0381033640080cca99b02dc12282ae824b049400a543f844650fc06754b98ca252e2a65d3e908bd532615e866aa98f0594a62c8171091530ea5581bea9832f9429a8a7aa97f1e5c37486ef26da147244ac89511a952f60c8812903b9212e425878aa7bf1ec49ef54bb81660abaa5cc0bb055d52de0ca81dea96b52a40b254b383360842a58c7d30b1d52be28f94ad84024a1aa55c82110a550960c48725284a0702a54c8150fd1509ea1381be925b24b43a954a784ee4a32281c3590a06217c42954a58402147aa51c7dd11bd528643e87f6a8a70dfca2953e98176) (q (ReplayFast.packedGroup 6 0x1c8e99b811687272f54aef87a50f263ab4343856d0ade2f442b58bd30f2607f4102843d2bc218543158bd90a4e3b1c2aa855b025e026c0ed839306da2d741128722abc31e943c986809d5b15ac2b895e108ba3ab2af0c56f131215bc2b895e108822eeaaf0c56b0ade2f4a5eac56b0ade2f4c5ea856f0ae257842b585712bd157ae254849f1db2573c75c4bd58ade2f52af4c45b1d59579e1cf8776abcb1ef431a822108864fde9fb83b8abc74fbc33647df8ff21f7aaf0c43f17294fde9fb8866abbf15bc4ff55dd8202124aaedc56f0ada03ac07980f11942321c3538492abb31da42aa55d58ade15b4aeb55cdab9a32aaae7c69b26e55736ae68c8f0b56573caea8c8aabaf040424655d585f20bec1718c79196a321c01084a92a731a4407883cd10de21e443a80e9101e54e2ae9cca1261a321aae6d5cf2b9957460eb8558ab9f099464255cd85e6322aae5c56d0ae257263028404ab8f15ac2b6876f0aa9571601d83e8ab871ce40d08368ab830dd41b989cea52716c4484891101d221dc94983ccab7f17d46b1c5af1ac51a4e349872505a10d16118834525ed50460229410935f0e149b549a7934e26bc4d452cf8f864b3aaded31905a1503e0fa940eab771c7c2f64c4f80ca313aadcc2d124ee54eaadbc59b08e956d69629590ab63119c29195b0ab6706d495555b18a3213f45e355af8dd61692ad6c605081156ae2cf8250ab53184420555a78b0a116aad2c0c52305568e0638092ab430194046559f89f2565c3e487aaab3b06040b88210ab3715540cb855eab3315542af81970a41565e27c86e309e15656425830aab2717d4ac8c65d0c39563e2aa839d0aad562e032958aab1b16e401583d8ab1717d41fd4cf599ea06d4488880d255556264569569901e046aa78c6ef29e155660078408a4f701942fa927b07f509ee13d819d06c554e647e948785a222fc9a6c3730d754ace1da8e7b0df94a0e39f87451da3238c766c9170e013afe10b94869d3b246440f4e9781f21a5423a4e9180160b42741c7b90dfa0ee473dc86b123d396647e88f49c8f0b44421882c9c8303a442b4e3d8f720ee2016c067005a00326fec5a30da137be078802102364c641674dcb8b9234e26dfc7d7100d32c66df82ed1962343417482e31b9637bc6f48ccb1bfa38f46f24def9b960ba46df82ed196234346f78dc31af537be6f78dc3198137be6f782c91c7a095c6ba4e3d99ea38be4888e0190ee4aba6f7cdc31b1d372e17182ef1b96384a6e9c15b271d372e6e18da69b7f36fc1718e0d1b42370e12b82c89b7f0a446df82e3191136fe1648257190132c665885b10b5a324c1488e60996336fc2d782ef19620a4476d4dbf85de399a6d6c0130139358e1e792b70c39356e290855a9a8716140724d078bee18841b9934099eb128434792b299cb127435c4c698df21ae2337c66f02c924ce2fb8932989f13f41fe4ad986962b62617cc2f11ed310601c957c985f1ff4ab34b2da5060fea593c69b091d2916079811a93731a142f342c9948a0eb41d79359059124562d1827e91071c4c2f347ed8fda0f32236c6f30d710b265228915059226e4a939553075a0ebc126824f2ab2008c00780110b3e16842d9846d189e311462082f905f630bc638802101e212a46728155271d11b61d583af075a093c2cf824d001e09fc2d980232ab224544dc955308da39046f48db91a9a0be417d82f319b2399c70c80f10d220d2c65382d11c8e55a4420446d87560ebc1d6824f0b3e0934007827f0b66168400880232ab2245416489b92aa6006c2368b271a863394441859b0d2a33d46f78d471996384c6fe83011bca0d2c63488850fb220dc437934d26820f346448df5094a2cb49784cf587560ebc1d6824f0b3e0934007827f0b66168400880232aa60bec1798d071d06358c71e8ebf069631a444287d9106e21bc9a69341079a32c474e84a525e214147664c698f3a080c1ec83db081e13042048c6891070eac1d783ad049e167c126800f04fe16cc011955311060f3443787d901d2237467a82fb05e6341c6b18e3d01e254e267ac3ab075e09fc6f78d4707b217fc20784091be9220e1d583af075a093c2cf824d001e09fc2d985a10022008caa9849519ea37bc6a38ccb094a127c7008dfd091e124428284c11bea0f6c2ff8883105533d624a83ab075e0eb4127859f049a003c13f85b30b42004417d82f31a0e358c71e84a5093e0d2c7668ebf194e12442828e9c99cb350c1d583af04fe0eb41d486911ab60bcc1a386f3277a125425484a3093a334c67a8cef092214146728cbd0696329a6adc6ab07560ebc13f8def1a8e332c18284a9051e0f3474b886e9a870eac1d7827f05f20c0c17f8def1a8e384c6f286910696329c6fa84090816103c47588850fb2210c43782d1079a03e42518dfd165b14147004b27964e099c6b64b2782aa554c1d783ad049e0934008800f00460be417d82f306862c9c66f95711d052c9e00d83ab0b3e0ebc13f85b3164e32f46698d0706961a4459680f919de329c6728409081614142078cf511d6128c3a78cfb8fc62202653c5ff26ba4d02596c3ab075e09fc65e82d11082220c3f283d900de103c2048ce4964f05542d083ab0f4e08341d480f1271e1254252849f09523b3475f8d631c7a123c24885050696138c21d8e9d165a2c5c5958b270822) (ReplayFast.packedGroup 6 0x302c5fd813f2a02028c719c8b30fd132ae76c887511fa21e440785b119561cf4255856f0ada4c346eb856b2baa156467f81a5117d32ae76c856f0ada4c346eb8a858d221aea50cc4b926ed0bd676c85b1079e1a3c43a88fd022e05542b5856f1431045e5428e9505ea17d472e81171d8e38cc75c84fd092e3b546558ed90d1e11d4005800507fa4ed6443933e995738cc75c81171d8e2a1474a84fd1cba125c17a8ed51d2e375c65582f119fd3b562fa88a71152222c43a83fd00064cfa655ce5d022e3b1c7198eb9092e0bd401080f3195538ce08b8ec705ea39742b7856d261a375c5228cff004212940788cabaad24cfa522c4af2ba9045e6558879101e39747198cff0042045c24a8a449c6712e408b4cab822e125417a8e5d267e008425c8cfe872712a424e95e519fd045e17a8e5d0c2a0e4c3cd87930ad615b42aa8557034a38cc65581d503b233fc3b980212bd6573c99f8bc71d7221e4235880f022d38ce2b6856b0aae155417a8e5d0b5e2a1474a85f50c2a019400f947694cb05ec390939c8ff715bc2b895c485eb397417a87fb092a2a1474a84ad097612dc75c8cff1d8e03cc01084fd14ca0f3c2ca958908e929963fd82f5095a3ae425d8cff004203cc24a956885eb1fec17a8ec7097229923f1c7e310e9299617a8ec70ff612ac67f8eb901e639740108ed90ff61254ab492ae85eb148c3fd82f50262397476c84950ade15b467f84bf00424abc98688791bae203c078811a8ff715bc2b687fb1d724c34aea848d26e6573c6eb8cff01d61a2c76c8a651d8e129c72e8a8d8b624e3a532c56b0ada38cc2aa85571cba1cf40d285b10d764ed445f47fb8ff632ac2b5856d14ca3b643478a8d1d8e15542ab8e5d0e7a06940ea85b1093a33fc0108a27023d2a365328ed9150a57f2532ced5151a29947634a8d8ad615b4aec4a65950a3a5427e8a65092e3972532c56d178d1fee76a8a851d2a15b43fd8a8d1d8e397453295cf1d7257ee27e8497178d299653284ad1d71299654684bb1d8e2a1474a84fd05ea021410294090ada33fc0db8a64951b1da425b95f493ab1da42b5856d097a15523fdced51db21fec76389d5151a575475c868f05ea15ac2b68e5d003e16c424e83cf10ea23f435d873d025a1562546c4b913ab57ec67f8a8d13a957ee04295c78ad607f4102856d0aae571c0ed4e3389523972522c4ab148a3ae2546c56b0ada06940da855b0ede38ca3fdced9150a3a5403295ff151a33fc0db80910ff61c3cafd4a8dabfe2a1474a8ed900ca39742d884a3079e21e43ff809103762a32affc01f1cb957f624c8e950f3656c2afdc01d036e129c08f4a85950a3ae4afbc56f0ada15c42038405002657be2d18492aad355a443c4a858ada15c4542930719552a1617a95ef19fe04b45424d5f85762b3a542c2f52bde33fcae58ed51abe3b1cafb8131072615b45428a8d85fe38ca542c75103762a142348a8cabef57bc67f95cb1abe1e6c3c9946985fe1dda6afd5ef19fe572c2b5856d1abe075cafb85570e7a1254a3455f78ad615b42ad4d5f9daa57cc6af85f71c6657dcafa8495097a397476c93452bf34adc98d55f78f361e4c1818772a8ef1cf476a81a528ed57d62b5856d0aa957ce2b685710102184420655efabde57c6ae58ed4abdf57bc72e8723803a03cc24f8723268957be2b5856d034a06dc0da8ec71c6657bc76c876d0ab557be0db8ec7034a1284af69469a8d23972af6c56b0ada57a639e855aabcb575475c49d5892a12e425584b719fe397475c8ed900424abc079872285eb15b417a856b13aa1cf42ad81a50aaa12542b784b9095612dc67f8e5d1d723b6401085b101e61a3c08b880d1222286623684f693ab579450c82f50f361e4c50489d5096e1dca4eac2f52bca28243b684b913aa33faaf2ca1905ea0e4c3cd87930ad615b42ab8555140227f42348eb926e61a6c510c39d0ee5029e21f8a048147028c05387d6943f24643804a1994320bd42b68a1f14421da476c84b91cba5754509849d1d71287e50c82f509720e4caea89fd08d23ae250cca0919fe0bd43b48ed913aa397425489fc93ab125476c8e5d0ade15b401085b1255e21e443a880f11fa046c35d80eb01e61a2c2498eb8934f0b14af242f585ea3b1c2b5856d143e269c4ea81fd040a286417e81de94330bd417b89d485eb57a467f8ed91d8e15ac2b68a1f134e275409982f52baa38cc75c874f09322862af4cec70ad615b450f89a713aa07f4102810f05e6077aaf1c56b0ade1bcc27b55e18ade15b498655df8ad615bc27b4a1f93aa1e6c3c982f3143e1dd2a67c11b144f4ed435d4a1d8266077a4eacec70f26275450e879b0eea0e74513856d140214a44d24a278ad6280a50ecec70ad628745018527141128762b68a0093ab3b1c2b5856d13aa287c4d3c9a7144e287429a8a20944f14a42978a26943f15ac2b786cf299d27567058ec70f36082c3c9856b0ade07f410287a1143e38cc1e081df02660bc418d836713aa533e36584f293ab15b4a6789e313aa0dc45104a1f841615ac3d0856d073a0bac1c7831b299e28744e289e314420c9c2988a1f0d9a284aa67c56b0ada533c51389e5138e14ac1938a150d9a2892a67c5270a4a27ac4e68a19064e1b34a6754698ada15c498384052b9632ac2f88ed50b5e4ae49a24ead815251a25ead5e30b01)))) (q (q (ReplayFast.packedGroup 6 0xf3a0bbc1170b5605dc43c87ff0bf92a061818ede897b04f4018811715022e9c24a84bd1d3e36ac735865f2b7d2e9e6028ba7060636aa5d3c5f500ca169c2b5856d2a8623dc3fe8ba6980b0c0c74f4a81822e169c018813d09fe2a046028e8b18b63624347865f1c9612741e7886f10e6237447985f70b26354c3a682811c45301608b85a70ad615b42fa8c050ffe23e4310931b2a861cf4ae88d78980b01942b5856d174f02440d2855691cf15ac2b6887910e61ffc47348c1918221c2540c031097204f2473c8f3012218840d2873d0ab122de347874d26cd17f62b5856d0ae2155c23081a5017e024a2fcc5ab079515e674083ef1a6d13fe25995d482ef1e4c2b5856f0f4205dc1e78495273911ae11287bf274a0ee21f9d49d079504f60188ce9027a11ac1f944c585d20c0466494671a1111ae66e801f022e16ac1e5887311e621e43ff8065010a15ac2b6857108d6155c2aa95c7034a1cf4682808b0bea513c30c446b99ba007c08b85ab079621c43ee887511fa21e43ff806505ea15ac2b68571092a12dc2558d0919e61a3c23585e30d66195439e84610ab602fc0d2808a88d7337400f85ab079621bc3ec806505ea15b437986f9199e1064619802b2b1a0f6c2358b88883315ac2b7818309ed0fce67683d3882215c45c141b383b6156a0b1c65f198904f608b85710ade04f2018c1170ade15c4540816319d200c409ecce307de1fec65d8261186500c66848cf919ba128c2d4801f079e21bc43d8065010a07f410281dd00620ff42fe85f90b360fe42b7856d083206cc5d384a30b52007c1e7886f07a604f43eb41b39a1233e466e84a30ada119c25f8bc6827b04f425185a9003e0f3c43a88c711fa30742b785610ada33cc9868cc901ee06cc36b86b88367132445b88b3105223940d985790a7500c617a84a30b52007c1e7887511fa21bc3ec8c1d0ade15842b684fd09fe33cc9868cc90d2254ac37a86f711ba17e41f988e7116a301426284c900620f62602c56b0ade15c45fa852914fd0bd62b785710b7616e465d83ef19c505de98a84f082c70bd45408117148a30142d5801f02c605dc7458e9f092e1a3c1e7886f11ba316e2b785710b7616e469283ef1cdd05de08b85ab148a316c0bb94a984ce364a62dc01f092e313c44383ce82ef045c5228c6102ee34a412d8d9282c70bd45408c05003e045c2d58a4518b63a2c760806509460f3c437887511fa52a463087fb1cea058c01981771a51058e52287fb1cea1f6474580651d82166c2cb87d707b623ac09e83f302c552a652294a9018a364aa54c4a3003e16ac1e788790ffe022c0dd82ff1c51316e08b95e92952316c13482f91bf152a654095e91d3e0bd460281170b365362235c46b07a61f5a0afd4a902bd05de0bc87930ad615bc3d084f702ee1c82a6cc01f0b56125c1e7887511fa578a408c2ed1bc5058e2b5856d009205e435c86f50df22f6c50094d902c6104440888af099550fe22080a1287d578e35c81792bc557a617a95e589fa15b45c4547785da0be46d74c05822e15ac2b78e4b1cd6301437986f928ee37b2aeec56f0ae216ec2dc95d99a3a0fbc7224c059cd62914729849909fa1e4c3d08c0505f21c82602c56b0ade15b460295b1826213da0bbc1772ad300e402d53ef8ade15c469d83ef1d0929962b7856d2bb90bd617a846d948a3ad217aca8105ea045c7678a651cae16a424a83cf10ea23f4347846d27dd51de0bd84f6a89f02fc32a8460a7df045c9f78c6704ce36629f7c56b0ade05e427b42f585ea299600f8e5685eb3b3caea8eb50d1e045c2d48e8f00ca395c24e856f0ada15c45e28bc717720f3c23583f305ea21ba1c9c7930f4229941c9531582f61c8272ec56f0ae216ec2dc8d2d07de39e2540ce5d06062a0217ac87b07f61f5c46e802307a60bd274ac56b0ada14b474a4ed98ad615bc763c17909e13ae69f7866a9503573c04281fd040a15b467c8ce903ba33cc27e8eb91502125c66e4eb999d233e4ae78cf309fa1e6cad8856b0ada3a562998bda9cbb12ec67c8ce91d2a228c24a82ef199239742568cf29d2b01943fa830119ae06ec048801f19b9397627e8e9691831f742f142f58b664c5473c411785ea230408b856b0ade055436684f69c1715b42b893069baf00cc2e183d899ff1a3c51392aa9957036422e42f585ea3972460c11702aa0e4e2b5856f09e10bd676c82f5092a0e4a17ac2f5004233fc46082f91c15230608b81550f2615ac2b787a10642140639084f685eb3b642d883cf10ea23f4280868f0d72045c76c850105ea043c23381550de64ddc25f856b0d1e16c41e7887511fa21e440788558ada4aac35d81a52bd10bd676c85010d1e0bd42d883cf10ea23f408b815519fe230437986bb10aa28647634c29805e1f5a460ced90a021a3c17a85b1079e21d447e86b310aa33fc39e8ec70ad615b425c855490ab13f43a595f11d29140617a8ed90b620f3c43a88fd10de03a443c8117185215bc2b0856d1d724c346eb802d148a33fa016c691101e16c445f80f10d761ae4109818b0d260b44167852f0a020dcc09c88bd1182211c42a882929ee00b4a2742f59db216c41e7887511fa21e4407886f01d2045c614856f0ada0bd475c930d1bae1a446558ec7148a33fc45f80f10d72084c0d582cf1daa14d435d4ed58ad615bc2b0856d0ae2) (q (ReplayFast.packedGroup 6 0x11ca5eec307061a370407882ce94cb34840c1956891cb140401085b90b760bd42db85b50b2216642d9856f0ae24ef437b88e507ce3482472c021079a21d447e86bb277a29142b785610ae20fbc53288e5108e2dd41718dc096eb00841e6886f01d203c416794f7271d29962b8856f07de1d041798e20948b15bc2b88c2507de308250ccc3510e524ce0ea8556905737041f78d1085eb16ec2dc878b0ad615bc41595e105ea208c280810f26fe239c0798a1891cf15bc2b88d2907de39d2280c5d902c50bd63c9856b0ade1e842ec82f50a020bd4408c56b0ade13dc36684f085eb20acaf085b90ff639d440882f51266239c07985bb0f16055408d880d1222291417793ee948b16442cc8c689267127caee481182f22042473c5d902c60084aee482b8b7616e44158d2104161e8418d85b326ea239c49982f50b7216ec3c5882b1b8203c42b5856f104628662788591092a374caee482b8b6620aa499c20b0f420c6c2dc85bb0b664dfc3fd93751a41239e2ec86b3821e1aca415c56f0ae20f9a411c56f0ae2315c1f78c38902315ac2b78811097613c2408c5d90f2615ac2b787a10a011e2e2b785711be60fbc68a4579853220ea1fecce92be632fa0b1c6b3022e0ff42bc81630522341466e85ab098a33cc17a856d0ae24c1c67485f506020bbc66b8cc90d2a03e4723834b050632fa0b1c6b30af2058c3a4c2911a09058e3598cdd0d6615c42bc856d1a124c1c67485f50e92045c2d482f51022058c3c548118d6615e46848749022e16a42b8856d260e33a42fa82f502c6528c2f1478b91c220ac47988770c321ac41e347498ade15b434786910e8733cc9868cc88dab07542b5856d0972155a359c3fd0af207542b5856d0aae12e41fe45fd8ee6156a2bcc031083513fe0bc8a188837573464b43fd8f361e4c20d84ff28d213fc20d83fd060615e476f8ecf0ea217f22bcc5790e961d3c17f8e3a8af33b2c3a682ff1c590ff627f841b0062045c3d2879b0f2607f4102868107fa1acc2bc8ca51d960a34141865f078638b46ac836916fe2d141d9834b28ed1ace3d2820f0f2607f42b68c130cbe32bc146828307864a346af8b748af30ff42b7856d0daa197c6578579051a0a0c7058e3b1ac23a6c359930d14ca377c732868b069616ac65346d58ad615b45ee43fd8ada15c46428da51b320a3414185a71af235041fe93071b110ff62fb929d00de23bc942887b26820ff41a584fd1ad657846c946b39d3613f475e44ff99f2106c682803118f2045c3d2879b0f2615ac2b6828d0eee3314340865f17b9106e018841b052231e220dc30305fe045c3cd879303fa08143d082ed05f20d9c1e087210522323c0f08cb519161be49b44177895a573a09ec0f90d2a391a018c0312b9600c4af9811718b6169c09e82f5197e17dc0bb841b092a12ac25b8cf31a121d0c66e441babe632fc2d38cdd003e106a0bbc13d006257cc65f8c5b19f205dc27f8d0882ef045c62d813d006257cc65f86b319f23374ae78cf30bee0bd42d3801f092e05da359c5f70b4e125466e934510e623ccaa18cc489ff24cc66e44c58962573a0bbd345257621bc3a884c519ad04f608b8c5b006205dc09e41d790461e2a0bbc4ff2be6075c0bb86d50d66355a36ad5f30d1e0c0c3598d6682ef13fc0bb8e5283af13fc2d395f30ad615b42b881d71aa2577472980630bee12e460295b50fea23bc7278ed90aaa155c629873d034a005c30d944f0111075eaf986b303ae12e4379937702f6352437c87488d67007c2d384b908370f2c2fb8063003e239a0ebc5a709721d2427f8d570ad615b424e934510ea23f4359873d0e9a15640eb8d4a827b045c2d395f3083604f46ac8d51148a355c24b934510ea23f4408868f0da92046af987498606359a36ac74b0d6504f608b85a72be6291436a8d370e92394c60288ef027a35fa3a4c117148a1b5469b85a71cde1d241818ec10d2a204269bc1170b7616e418193ee8e93007c2fb88e111ba4b0c3fc886f2a8214dc9a246d58bee169c36a89331cba3ad424e87438d1e4e8c9a246d58bee169c72995dd0daa395a20dc1170b4e57cc52283030836354472995dd1cae39ac2fb86d58e961a3c961441babe60fc420d8d670df20be46a4441b9c7e39bc2fb8063003e169c2b585610ada15c495d8d3707961d243a186d510de21e443992850ffe23cca9d82712a82559cac8861d074614bc29a809f0cae2feca21841a9cdf0c0c7674e3f803e29144998eb50d1e34da499c4a312664adc9a24d378bee169c1e5886f10e6237447985db0c39316e08b8c5b0b56399262dc11700623414afb8ebd0af215b42b884050be2399400f8c5b10de0f3424e8a808af315bc2b885bb0b7215e262dc8dd0d2a1a3c6ef82f11dbd307643c87ff2acd30162fb88dd02ef1a543478dbd05e239aa09ece651aa217dcaa14031806204f40bb801f002e314c1c9c4b91db105de018813d02ee1aac25c83928edf1dbc2ad4ba781f20b424eac4111bad05de09e8031022e1e943c981770d02275474f8e6b00ca16ac315856b0ada15542ad8495034a12f61e7949d012105de25e813d00622a040bb89d51b5505de018813d097a2a040bb89d51d3d17f617f8e3e82ef05dc4ea8e6a82ef019408b85ab13aa05dc75883cb0192527a0bbc1170b5601942b5857102ee118424a80bf293e) (ReplayFast.packedGroup 6 0x4bdaaa0d4e7092554ee25b84f881271b64380408f8126000c047553385ca076aa94d3a3255d548e01d935aa1c306541b34f87a1c209647c348ff884a116a332c6650e02246447f55218a9e118aa8fc0af0551541e38f85eeaa070a943294dbf9b7e0472a6cc1f50402037aa69c22903b552ce21092faa9470084254949d8d224b2aa47c03b07d551de34880f105a151a608e800b0121519e11480dea8b303c494554578322043267fc4a119fd201615e8804a57716bc95d4c698b5231a2265c49b0995239601088e499eb16b467a544f802e568aa21c2192a0550a63de9428a6f7549c9bd40cd844603329e8c5ab27a14b3e1d592cea7df0074ad953cb803e0f3a9d2c5af25394dce2d39592874f0e9caab53678f6e211298ac7d125ed4b6e373951ea5630dcca835207895e54ca76cc22d29a53b5610b94589d0308b4a474e798432515a436c7bf10d912d625a95289a6302c4a914823904634c2737c1f50402039272ec5ab261138fe0318e3b8bee09c2710c505081537ce01d935e9bcf1c4c9cd4dd38b8a171c3d54d678a92359a6c2c545289535c603a80712519359e23c8d5e9ac3004c06d81d30139357e0cb851c9aa31e7c3cc86a92731352e02183e89a8307fc0fb81dc9a6f00440a595209a4b18042d24d218b9a0faa68ec03f0421345611480ad042132be25184a9211932ae19d824e994f15c40588210990b08740b04c57842e088410e893a914f23144534c4f8c2202042a5840a988f19242d240cd857a027c22280cd26490e863df83a0987f1a743684c3980fe14342054c258f221e643b84c21845e24bca84856d29650d163e68344980b08dc22c80e4948b1cbc169838506ce07fc18b48e7a6c60b0446d886b25c9215674f95f31acd20ae07980f11b991ea62b58571195505de3d4817710460c0c4158e528f531ea442a8a45060216ac2ec81630362008407983cd10de21e4074880f180a0bbc6db88e7190d30160798695271e0ca41674a458f52291417d8c8a948b21542d585d9006200740d880f3079a21e440782fb0602379c473c1b5023921563d4817719421764018801d0b5606c41e68879101e007418082ef1c5237340da92da8f530bec41187a904d2099447347a990461ea4107820b0f4235c41338855188d239e3d4820f04161e8461f885580720bbc1418c20904717640b18a451a52208c34a8d11180a0bbc69d4823980a34ec42a81b11a3a176441185ab079a21e4407886f1146291469488e70ad615b423a938f023a05540d28c2526ee34b43658558984b21540d8856b0a522f22602c855036234742ec88230b560f3443a88fd148a34a4473868f271e1ae40aa8c8490ab06c468e85d9104616ac1e6887511fa21e44078a451a52301469684b71a761a3c2b58854980b06c468e85d9104616ac1e688790ffe2914694856d0ae257946928407260e017c9588c7e94cb13f4adb8c4e948b06c42ec8d1d0b56208c68e856f0ada4c3468888e70ad629142568d3b0d224e3c62d93bc948b34742b7856b09de573c9b986f31a761a2c9de48e78ade15b407980f11a524c3468848238042058a280c56b0ade1c5c0c184f2836317644738823092a043c2b5856f0ada06c452284a9240e140469d4a45892a15ac2b7856d1a3a394c280c48d26e600442d0850083631254087820b0ade1e842b68a451a3a06c47294a45892a043c105856f0f4215b425492071a7606c6986937303620c6c2d093749047239c24a810f0f4a082c10287a12b9e34a417d8a450072208a522cdff04d23182473c10f093e128468e8e6b105720ac17d8c5304d237b2415c4670f4a082c10287a100720bec411c2ef06360434a53824c8f17076c3b9855883631e4c2b5856f0f424dfc39084f2835706ac2d58c568357329c0d888e7095a06c447385710ade1e2c1f78c57194e12545328823124e21d447e887910de17640b18019035612ac69641b198ae329c24a8a65104617640b18c2503611e2e62b8ca7092a2994411892710ea23f443c886f0bb2058c6128019195e06ac73c84ab11ce06c60d8882b271e299441185d902c6056c171878a8363249c43788a301d2374c9c78157187106ae9f7880f01d2315c24a8c25021e29142b785610ada148c25f8467261a301441588bf277a4e3c35d82cf035606c401685351da932be62b8ca7092a299441185d902c632bc0ad82fb0f1532be612938e994f17640b18ca727de29940878caf26ee0bec9bf4caf94ca208c38b82690f15329e35587930f4217649ce87210ad615bc647c34309e13216379937698b71bcc0aa84f698af15bc2b895d898731a54167847329be1b749e54c2581e603c461288e70d4e20aa612c56f0ada03ac079849311cd29963fd8a64980b15bc2b6868f0d22239c986882a94cb3014532878a98430c6c1564c0584ca36125eec4a10d71239624f83ce9093060c02d482b8ade15c4415450184a60ce419d84f2899706e43a78cfe85eb57742dc85bb0a020bd424a84a9093e4fbcae788e685eb14042dc85bb05ea0c842db85910b3215bc2b888e527de1c5c42483ef0ff6208c26582e71a21212628080210b220bd42dc85bb11ca4fbc38b83cd10de03a419085b70b3216cc6908bdd26ea208c26582e71b81132e01083cd10de228c074856b0ade03c49c782cf02aa055c18584f3109212b445a88e70996))) (q (ReplayFast.packedGroup 6 0x1e443b996f78d8a311ab6dc529178d038611780e12db6596275fc1891d7d5bd63d392810a12589ab23d64703095bce0898a00a4db49b450256f196ca2d6c52989dd16c62b943da968d8226084c196964ead035a34b4053d38f4e1e940a893d329e11bfe3dc86ff07715bbe3d387a52ddb539c246562182265882b75c2252dd308744f956e78f4e1e94af256e5843a085c4d15087a10e127483456e38f321e4417982fb0ee9597e3cc879f2cbd5b863de83b8a7eb10fc5c1466b8f7a19aa93ed27d2051235e46b92e49d731eec9fa457d9d7215f2a00c2250f7e5002333c7bd0ccd5b7e3c8879f2dbb1b2c39056db83ee081c07049a9ad1a087410b89a894975b6c1b8837514955b6e5a1836f15255b6627c847d09ed5b5e0ca838706d15b561cd827505b64e7ab69c1010d515a461cd87990f221dcc97ac6c5269d26ee73c89bb28992a660cd9690949f2a641b88375149d2a6654c836f168d11fe23f855e9f970e7c97a4f619ec203147e556d1929a25cab67c1ff040e020c93856cd8c12108420256cb8f4e1e94305827f2d3e01e410846ff9cf61bfab64cfc7018a3d624b2c13303c51dfe29b877e929b5b144a6837312c92496492944ca82b1514a0a4b7b8f722deab63c61528495b161b88375129553b673d94ecad87136427a56c1a48e161492956bf8f321e442a69204ad7b0874109894cad77180431656b987020da2b5bc7990f220a441468772ad071e64b419398ad6b1984a1256b382161242b58c5430ee15abe096936eaccf0b4cb338366abfb00ccafe56ad83ea163a4bfc3e1008d0ae6b5682b892ab25b44bf82bb12a95ab616282bd15590ae655f82b916a52e9e3488ba6acc3598427a56ab8732049c0ed56278f321e7cb134b7b8f5a2deab54c10b29e15a9e1b78aa0a4db2d8c53c8b3716020dbc93653c58a6a4f12b52c38105a609eaa99c1952a660d9aaf3c7990f22579ab51c2370162115407256a18f7a0ed2b4fc07d2d155a763dc83b4963b295c58e837316f55a6eb4d8a4714f95a6eb05969986de2ceaa60d4c117d95a5e0808134a40b1b3c3ba4a4786e2291a901d2050cbe480ab48d6910a415a560588434ad271edc3dc8b768e071c0ca8056918a3e12042af568f815a011ab46c2250432087c4d0568b8c1609fab44cca708b55a1e114809b01bd5a162e683e6ab2707dcac94b1f815a05340234a5996fe29641b98b1eacff59fc528568387361b149c5564b83ee592ab40c9e50426295ab3acb512cea2ebab3fca69057628cab3ec29506ce09fa59fcb5316a210fc5ac418b8316062459f567b8f321e44ad38774acd71e9c3cc87a50f2259aab3cc609081159de058845aaceb0aec55e56738f321e449c584b70eed59c63d387a52cdf01cc0388210acdb00fc1f5566ba6e20952b1dd2712c760052b34c48309b152560fa9494accf07fc18d5665802604d2b31c4b709563542b30c54f2a3159260fb9648a8870cccb284925924a54722bfc5350afe510a45ac8b510d155eeabd8700a1c30b6c870565f8d8a1aa2b2ec3410789596e2e285eaacb30614091950cacaf0cfc1e2563b824606123bec3390ef9240e10b8375120639ecb1d56558b42168c3295653871e4cba0b0c21302c20ed2b10c21d0f721e643c881392c9e32143559620aca3044c10e83750a6e240c0b0c86510d220544108160ac9f04e436c961c9c8339041bd548b85b6522ab26c31b06320534128564b840e039ab24c20701c9591e0a384eeac8b1e7ca7d564382265872aabc19507060b4c1b341bf8d9e555a0b0c1bf02c128863cc8791144159061748772a9874ac41b98189298558fe2e285e6988f1934623563d85b60d9ab1dc7ad0d621bf2af3c5512bcd5886b108772ac7306544d7563785f61dcab1ac47f0a3158ce16b8318ac631a9c2d24ecd867250ba3bec2d7285d1c0e4578ecc8dff1c0c3be86feac5f065c0ee562dac361a0ab15c0bd042158a611f8ffeac4f14840ff84d8a78b4f14a8e562589561482b11c4f709f211e4a7853d9a83e4f62b10c81506da21941da561f8a965052b0ed57b0df9586e322845cac33004c00880bcac2f0b4c95a561582a20c7ab09c5210956157aa36c38f28d9584619f92f6ac1f0cfc99344c9827e1322a75c04f29d515fe980857e90970e9436e884b29bd58361148ca6ac1714d41ba9362ac130b4c4d781ff063d4fee28f85190336123a436c7bf27f621b2332c7b50cc9581e2a1851eac0b211c18556038db20cb43805601820e0842953c6d902724a9aaffc7510e9a47a2a71d4e309f157f62e183dcabef06840cc849082cb059448e86fc902f205c0b255f182a20c72af5c4bf09dd57a610b8375120556de06f95b701c55796a73849083af158c0eb9442837f07a40df55e3abaa01143288d20abbb27b45a48333171d4fce27c84f709561362936c7b902724fca8eed26d23ba197c8ed4f5d866a279a78cd0c11eba096c78c50c184ce096486053f3843a4fcaaecc03709b157560228250aaaf1e643c89556ab9b010c26a83eca107573484155d1a0d632bc84955cd8cc619848485083a106197c84055b7846e116a962d2c50c3556d636c813925d156ce01c8037063d160e3db821f0b054f5e09c93d6ab4708ec1084a1f943e2192ac8c2252b21564e10380dea6c74d8c973886cab231efc46b886caaaf15343b85543846a) (q (ReplayFast.packedGroup 6 0x49b49cfc7990f221714b9896810ee549b61cd857d01c21e643c896df2e1e5d042c287770afa5b7c1cd80e12e825c3c22a8585072201243cf862b2cf61b1417782850606016cad9939f269e4e4c48d8abf227644b49369368ae831e643c8879f23ba13e427b877509565d02b87c57d2dbe0384b67839b0f321e443cf970f0ee61ddc36286cf23ba150c27a84912e83016caecc03b2bb15c3eb8780e10522016c05680e4ae1f0384a6d839b0f321e443cf81f7046e47743b987750c024fcc2e6803b2e1d578eba0832b06622b8a2e7c5cf2bc55d0657d832316a95cfe2128d20ae6319c4b2d572d8b9a1692b80c6192df34adc1e348f1913623c2b73d13d226a44ec897901d0cba00842c992b726415b8e11b858e983b007c60e83caa4db1784936563781b21a0a2bec57d2c6d5b3e008805a8afb18ac2be4d158f4e1e94a698d1526bd15f62be9636ad7f041c0d156979692297c1b78b24ad2b5b549a74d438076348251dd37d0a965a5a2bec29101c2060c19082e32dc60bcc02d8285015a350c0708039015a1e641b2951f0a464ca430a862f14764d5421e857d157f5a5455f82b316a55a5615b82c1155928ee2919329037e59d451d8b53056e2ab26a1c2371a8559ce2e6842b291d591e01c971eac8b0f3ca4ec539118b2314439540f80fe144c0d14aa589423f7a51bcaa515620dbc51b53bba49a127c84953afa65a5c7a9c4c5b1004212a49dd86bca6bb007ca4e527dadf249f49c4525fa4be40c42519020a4bf129c252915c959b0acc1608acc837f2d242358b8a81c306fc070925f037e0384860935d2dbe34943cc839b176a59ccb23535d837e03846929636a4bf116407150c18cea038a692c67301c52ed61cd938a94831ffc47c85928fef226c3fb48ff86622892070c1bf11fe08dca4096692caa5c041cd96bf0f321e4452084e301c21614b3d8777176a5b3418182852d9e4e825dad3fb2b5a004c24793ae94835c040df88ff046e5204b34965b2dbe59541cd96bf0f3e13d452095e70aa2505c740926b24ce1804b73973109b12906b8081bf11fe08dca4096692cb65b7c994879f2caa29041cd96bf09ea57c448d87990f22297c69287730eee59043558585281e5a544d78bb5164a497c1b796f09a4b297cb8081bf11fe08dca4096692cb6595452096df26521e7c1cd96bf09ea57c448d972d1a4a1614b3d830321823bd2692d701037e23fc11b94812cd2596c300972d050a5cc49ae4a418b9e3494b224665948229ac53486d90bc21992b80c8ff2e5a1614b71569185c60c7ab34c23708aa4c4247fc1bf11fe08bc3d3973694770acc160936314760dbc5545481815e037a47fc39b0f321e4447f9480ac8b1e643c8839b0ee65a44b8f973d00825cea2bed6452e0215f45a896eb0cd515f610f857c91ff596c1cd81bf0f321e443cf91dd0eea59a4b6f80e32b2623fc9f956698f321e441cd91dd0eea5cb4b3d864d2cd212ac69282e32cbd59a61cd91dd2e5a59ec32680b111fe1e643c88775037e1e7cac996872cd23492b9ec5cf049d5cee3cf82ef06355ce613a96b8a6bb18048728f33226244ec89782610b7216ac84d85cf04a6194c007934f052e56b434591330bfe4d7441d457d8f7615f2b9bc0e329b2564cb44466b8cd65b82b9ac2d3273d5cce16b85a4aa07173ca8150fd9e6644ec130909a9def17d42fb90fc9dc73bdc12f8ee282c3044c0b056418f321e441779640ac6f1e643c882f32c6d131e09d84c6ae6317342128652a80b19aca0253f589460f3a483d3f5171919ae483866aaabf01bcaaf572fa75e56b2b96c1bf01c50e4611a839126c95cae019933aae5349c49d053cd8b624f32b93c0f30b6212749c75725803656fa825d04720a21274825572381e6127c9c7572191fa20cab8fc5cf04a15c768c184a9205d5c6e00d92caae3312bcb4b51e3ae3212a424f91e2ae33474425091caae2f1a3c3488f4aae2b00ac9854f0dae2a3c1c786849d1e295c56b8a84a9093e3e02b8acf7909423dcab89c65d1e815c4626c84f2ae1b12ccb4b56f9adf24e22b85d02520564084afd9028adf312842549154ace31a3c35d41bf837e59c42e2879907364e2cb40c6cb0bd959c6b2d81beac8b27cc1d089da837f06fc148839b2e0506fe14881bf0f321e441cd87772df2569a0dfc7990f220a441cd87730d9e06fc365970ca9031dcc8eec6cf2e1506feb25948105224ca43cc8791046e06fcaf380e72ce202b41cd87730d960bec18193a12c8a433c8ee8bb4a9030a44b4087990f220e6c3b986c52902311c22d548185225a043cc879129011bfe2f086feae1f16941f6801505ba121cb2f56818f321e44148839b0ee61b2c367809701365a04b86c2fb2c8f0c0cb2356818f321e441cd87730d961b3cb259329046e039c05682fb06064e84b229681219e44f489a865d17695be61cd96f8a9030e6ca40544184325102b85c6cb09f15c2626c84f0ae0f13e4277814709b15c161988b48ae071e643c887730d8a4e6275fc36f1d7d2f563dd8bd4ae032d4c1d08baeadff2d2419789ecad2b476c85e82611eb1588632492f12d292ed65a98a69174227d45da962115f158a65778b852c522ae2b7ec02109524b2ab23c4f9045e591ab59c6a72d6551d62fb806328ea0232b34c4f12cd2155ab7dc65d17195a06aee913a935326a4b4056f98f32) (ReplayFast.packedGroup 6 0x22645085a90aca159c0448d392f52007c3fb97c907963a6475d886f2aa21f6476483d50a0a39fc2668bd0af53022469c88a10b525ea424e8c07115221d41e357a9995a3aecaa88ec909562e142548d032d7a05ec0bc8e0f04d231b2aa8c5a909465f3c1e35207817e015a69cc8a10b5215a42b18d390036007c01082911906198c223889911361f6443883d5078e12741ff4d39914216a42b485632f920f2c43788710fb2226c1ea84470cc6159c6c18d91099a2e1a3fbc01f07f2113e44383ca87ff327c9038c99185a168469c42cd99363a347448c592f7e339a136c5690aca01bc2ff83fe8113398c0448291192902261368cdb003a15a42b18285051e35f46a78e1b0cc6032403181b5089e1fdc044426d914215a42b182ff1c360a146be8d4f0cc603242278899250a1f6407483d51c865f6434897a906960b3468d826d060e0a5caa857d985da36ea453c03b0b660fb469c8e51114e016a734c3f71cd25f0abebc5690ac60fdc223888991362222beac03b00b55f4e0088134ace72e2c5c696730b0e19fabe7c86f10e21f6444d83d52fa23aecbe78e7eafa315a42b1865d088d5f3e26697cd8ace2e1a1fcc5690aca0fe2903cc9f18ee481c64c57cb89664df2be1c5650ac65f0abe4c49d2f8f0f349f08c078aca159c347846e914f158c0bc818309ca137c2718cdb1bd6128437c8c068a7315942b3868f093214e4453846e8a7315942b1874b093214e2be2c07700295ef62b28567093a1a3cbde933eaf871d2c29c57c1894612a473b8ce12f7f05e4b5e57bda7c211babddc07100ee4a1a1fbc5690aca17d41fb43d58ad2159c1ea57b98b6617aa1fcc06507f15ede9f097aeaf6b139402d57b3836e5ebc453853aaf6306dc29d57af8aca159c07984709dbb0fe4734c87b118522864508e689acb1f64a9b4cb386665872478c02b07ad22864508cb31b5215a42b182830522359476e85f70cc216bc30e88f1088d22866d480c9003e15a42b184491142226c3ff887126423b7414295671ac90636942806b04e606343eb57ad8d2a0b3abd5c7c7077d5ea61a5829904d95e9e3dd8580af4b1d342d6861a90db089443657a380720162220c975171611045c157a1aac64a1abcfc54329615e761d686e50f5553ae31385a4888b1114a7555a9810256a2bcdc457015e4a8cbc9c0452f255e662f285a4af2f1b8c39057958f9e19142c781f90871496e92d8254af2717541f549f99306013c4fc57918b3e17b2bc7c04f13455e3602789d08d3f1a8c34f87aaaf171b9c3d586a309b15e262e58252af0f084c10a8944af0b27b40278974af071c7c9f1578188a25dfe44e8872aefb1a6434b87aaa9db08843dc94ed07715dee09380b2aebf1f2496853e781524f9aa4dd3ff0f9e1164a4d975eaef318ac34146df8dc21b7c2d240cf8442033abbbc2370fa64bdabbac3430bdd0cf619e94209007081c21c40cf9006033abb9c4530c8a5dc63e78686aedf1f34aa1576d85822cdabb5c341077d5da6201843aaecf1e1c336576586664b92bb1c4890a415d862d888bf0d22289abafc0af18095d761f396852eb717443d549559ba6179a15cc2b912a95d6689c913d0e9644fababd411055e1944b42524d892e128c926575582420ebc059821103265112ba9c015016600e41575751acda4e9cae8574f84420edaba6c399025a078aba5c14503095d2634d848aae8f454c8b484a5204d5d162d085e6acdb4eec91a525f8b4259b25d0d25f22ae45f4254902a972712948aa49a797262e8c4bb8ba1169a17844d3574380b200d401d8438ae830fb401f9286ae7700ec02c570fa2e6456424f902c943f287c1dc570da2ae45c424f902aadeb07e4100809b2d565432b73c60d08095b7e3cc878d0d015a069309144acf71b2cb20c39b0ef1235e11288d6abcb1e643c68684a943179497f417782ee045a08fc7c90d0d046608f8005023149b62e485ea9107171444150cbab36534c2af4b1d836e06ec80f4b1b871a4cba52aca5516360dcc5b54a9786e22a5a525ca4b163919965d98b5106ea299a2bec25704ca432a070d26d01c205bca5087910f320e6c33287730d8a1b3c3bb857d273e5b7c029822f0f4e1e943cf82952c82182cb3d80d52e7e161410884ef2e0e30e4b7a95e4acf7039473780af015659f2a50c0e101b20e6c9cf86652c6e1e443cc87730d8a15f4b6f926d07221cf40bc816f2942578c3c8879907365cec3b954a1adce4d3c55f4d15845e04b4a8581da8ccb03849368d1501b210f431586150afa0e6c9cf96df07221e7c0bc967b2c8e5084a5085852bc6078c3178abf225a40747d781b50cc952862be879f24da0384b3d964728420e6c9cf96df0722578c68a862b08b6103c2be926d01c259ecb23817907360364029973f072202fc55f912d203a3ebc84d9131036a375ca50808eacf734541cd862b0ca24bd4b3d4d15a4da0384315857d07364e7cb6f8053045e0e443cc879f02de0a141488e6f275e34541b4831d045e039405795e32d01436612b826521b133d600e8cf4aa07182ca8156bd83aa5c325bdc7b716f5086e10d96bcad271ed4b4956078e5a581aa45c6712c7d438639990e08c7b1ce4a45441d8c7a107269bc6e71a6d1df6374877cac3f1cb4b0f55f18dde57c2aeac5d52ba952ce30494b2a5b7052c96d5681957e5a5c896526d8736))))) (q (q (q (ReplayFast.packedGroup 6 0x39ec6014165896e05925cec565173939eebe684db02cb05945c24a1b8aca159c5b98333143527fe193890293e30cdc998497b96ba2f64a2189fe888f1b4434c869b1abd10c60d0873906cd05960b297cc88570dd449642eb8b9234ca0b2c5650862059422384e117bd059621884470856138c21880b101121aac3c4856503ce07c43c089f112f60bac02781648df739ec37d4431886210f42158b4f27a610cc20086eb041a1584044977d0b494f4e3cb84d726212d3e10682070ac210f43d58b4f1db30f7c60f4b4f89b2144421949b991de4af2218c79f0856081c21884d901121a6c623442bafa20224a5684e3137210f476c86ab0f0a07b40f38781085610d42668c2327a510ae04494ad169e26e4271843d1db21aac3c281ed03ce1e042158439294a4f4a496c53712594f4e5c88a5f13da2c9429b8373125b24b43bf442b81121aac3c481e703e21e0421e842b1722297c4f68113288658745a4832d296208e49e98aeea95b2d3c04489b909c2138c21e8ed90d561e240f381f10f025e7caee8a5f2c8627b2659c11319655296269842b25bd2d3e2708b8e95eb311c21c42eb86422bd41998b4f04720bac1e054398c9a0f7c21c4af586420cb495a8af4a62308042168520889b08a498840898ac611340448c278aca2f6a5e8c20709b12ef61008520889b2f442268089184e50e45de8c02a873159c2b1843d086613345e94c2797a20224226843d1806530c5e8844d0112300c21e8c2707c21e642908c2b833e066c00a4c25886610d43cc94a48a33146428d87992959308e0d0943897a315a42b18089177d2ef62418c4681130224be648ed85fe386a450c7c517a10226270844d114210f461587c5011223b45de8bd18a865ab4b034bbd8ad215942b08bbd08664a1c26983df041a4bfc3d54089984630ac04488a10aca2f442a18b8891db15a42b2963f2916191461288ed1779530e2199287099a0f7c1008eb7983e1482615cc2309c222845c786b11721309eb1384329847136c5c24c1f8e621cd42d24a018c8a4a1a226c44d2f9a5f4426d84e309c230ac4508b85184e307c2b28a01140e1ac450487c50e5a0e6c3ba4c1f887a52c40448569183e308c5e04c1fabba307a615c08911422f445c24bbb8ad2159c5dd4c278952129c72a4c238bde17b42e49794983f1e240f381f10f0255ea60dc0b108712f4676284a31cb52cce2d897c8889b11342b2856718062ccc5e84c038ace158c5e94b338a161414601844d0a46228421e85410b0e150c2a285690ac2159c5dd8bc517b229cc20086b117ae1b7c27689ff02262ccc6238439041a1eaa599c1e70ace1aa416382db29862cca601c44d0aca159c2b18bd317a214342858505089a022445085610b12161c601842d0856309cae68d330422308c60f801b1835309e2b085c90ba230ac3d54c038ac20f9cbae85c918552fee03f840a97e31e7c21584d8889b11344dcc5651711229e26a842d04211a262b485650ac62fec26d8bf0889b229c282850b0a1a26e4bed8403089a136c2c4858709c613842a28689011230ac2b09275042210b421784d92f1656ba344cc030d11307e2d897c9184d300eb399275026a136407f85c92fad1a264508689100712a45c246898ac2307cbe08954889b5f6c45088a71372143428585690ac2158c21e8689092a12e426f84dd0a92300c60388a51152226c43a88030caa3adcbbf8c1f089a59ccad1577f9372228434484951806301c4548875255d3ade4508689092a300c60388a910ea12e40448eb71371200e04488a1087a200c75bd2af19f9200e2f3963f2ce6200a601c6890a92137426f84b9092a5f6c45089b90b6214342858505114e022421e8eb719e20084b398c030bce58fc401c5c91005300eb398c270ac210f460195a3817e191440195a30f55300e32a85690ac60f3cbbf844c8d135f6c20188a10112229c4dc850b0a0a158460184a9093a33c475b8c272fba07542af86890f865f3abeec5632ce6309c2b0843d193e5f743228d910f5603243e1898d0abe02c49aa57dd984e158434457db91da2282bebc6a90b495f0632297c08d1359cc93a84d90b9210ac34485e6937326e4be8c5631715568e3e884d5085a568ab39c5c72ce5200e40193f2af9f19142b097c19ba61eacb39c6e70b49300e2b18bc89373142c04485610b0e138472d8c231ba617b2453c8a1114e1004476c5690ac62efc26d854309c22ee45e186b11781229e304860d0b3e229c32a8089114215942b088ed088e161c27085e71856396c3d584cf178e127475b48ed8aca158c26d8bda914f15942b18bdb114e1824302859f087a161c27089b8914f1824302860d011222842b28561087a30ac22384db0b0e19fc3d58c03099e3adc24e8e5a888f15942b18bda859b133425585051c42168c2454089ace6228404482cd0cba15a42b18447113e23b44538c5104ce35f2453c5a90076229c42485e30df237aabdfc59b0d7559ce4508089059a19742b485631c860f5443f889d088d0b3632e86150b52176421e97d12fae226444d87d910e20f5495783c726424c24251849d003e0ffc16683c7093a128c98485632f7e5f04759967318bd5f0603b83c709464c2495784cd2f8233dc632810100760052be0c5650ace14145e857bf893a39ccbe08c54af53221c13655518172005269cc6050b49) (ReplayFast.packedGroup 6 0xacc5054b598f2e13625a7c6b123d12cf62d785ab0b624952594c3f3011d2c761988f5c962328a41978b7c9613167c2f34b05875e1f3c32387aa95ff0eb40a4960115d31b9418d4ae585aa0c5a54dd47f03b51bfe16086fe95174e643404a7388a6512a508c02902b6545a1d9ca8b196236e46498d7b14e628446a683b31cc20b243ce83ab0f2a0ebc12b8de9051a386417d834b1cce1dcc3a68aaa951729cc1d98d7b0592021414a825705e637a2543c41f2a4529fe062808c94e729cc1418c93076639846bd82c90f3a1e540fd8203075e095c6f4828105f2386466c81db05f606d473387730e9a28f2539cd7b05920eb41d482b314df08fc5724a61803a06d40484a5591f24c6a50dc37316310ece50d836d1af607ec10183af07520a141488d4d1422324c52a8db905da33640ed81b514620ecc1718de894ab324c1b682c9075607ec10183ad075e0d2c54d83091bd20be466c81db147306d45174a1b851e3862508c2c905323532507c7130bd9283619c942094170c8c11f909a940f17dc31049c1963a3e3c0dc8fb08ff329c45e78535179111b623687f9087a083c2b581fd0ae20394220446d93821fe46cc8e570b5e11b4330887311e60a0c95e8d5888db395c2d7846d078d27fe342925c93830a4476547f98ff23aa24bdc0630fad1fe672b89ff08da25ec74795f31c16356465280632b963b2c2d793450bee1fe44398cf911e60c0c17f86211d9e1d34716497b9cae11b44ff856b0ade281c65280650ff233e41818ecf0b6227049e5887511fa1ae437995b109dd1fe6236897b0ff23b3c2d889c1255e21bc43c887501d2203c47e811b023a1ae40da8e2d05d20bcc6e88e05065a4a2a3fcc97b060238b40da811d10121fe4048446d892a11b476783032b9e33e424f8eb4940f395c5058cf9140e283424a849f2b9e3ad2506ca0705f638146cc89ff141a098c6334a0d9cae15ac2b880d90522118c76586552b7d281e4ff828d140e395a505c9ff1cae0c0c17f8a079d9e38b42d8846d05223b2c2fa95f9079d27fe72b87a50f36083c3c981fd040a006c00f802118ce329467c80d906060bfc17c82ed1b324bdc14197a300ba3b3c71683671ab24a346968131025a11b414c8a3688db12a424e846d19f1278ea4f930893bf12749e593b92ce125ee07980f112f52706348868f12f73744af08eb4925b03cc25089038d1e11d245dc8bb2086127481e48bb8952127c8d948b1abaa02ecbc94789832e08b42a281de8f0b14ac4944753917622c2223c3af0c9e1eaa0b2d3990d0d02262b4808902ca15945cb442badea4d520f6c5c907cd02264bd808909b6240a044c42b0ea625ec044843d03da505c22341ed88561d4c21e897b2962059404486ab0f1215a40f381f10f0207b43e2858f046629bc4fd8bb916b232cc5e041ed885610f44bd94b102ca022435587850ad207b40f387811206138c4f1490382ca2eea3a9c97b02ca15a42b38752885725ec0b285690ace10ac3a9c4e1172910ae4bd856902ca1514530897b0a8215142a18a0709c602242b4878902ca283461f842b1416284450789df120627fc19092b5138110ae044897b0a8615043c081f103ce07b42b487850f121aac0b28545141a1b442918a1b08562d6c5e6837506661d4a215c42b125a0db431e8a5494372fcc5fe8cb316d5283658d897a940f02242b3878103ce07b42b4878502ca25ec2c4858714fe13d43688a072c222da2503cbf917de1aac29b842b06ea28342768bf70efa1d4c1938b0893c729bc5ac8bc313f610ac5dc49c58e264f8a4dfce2b1c36129466a497b8ad2158c0b28bbe914f307c69c851e885f1f24217416582ca5f42217c7c30da105960b284db2f9905960b287c50f9610bc36880888dfb08d41de442f82ca159421788a70f962f7c45380890d56059434e842f0f961f143e9897b09c6159437e8321256a26fc1998327138926fe4f1832d15d11bf60b288a70f8a1f2c04486ab0d3a10bc3e9897b09b62e743e7856516be15945d687890f021aac37e891f10d6079cb4e836d077215944818371137e43849a18a8b04ea0aec51c49bf8aca2ca24bdc78f0f1215940f387810ace303c5b98c0d12f64acc2b3856516e60c8450d8327285e2c424bdc5650ace0db41ba8371150e498c59e47538ea6511cb4e48a78ac6309c217d7d102ca1e34044869b085e543c6af88a70f961f3c3e287d312f6138c52f808912f61a744df92b506422e445398bcd140e59445b24a7381121aac3c481e70f021bf448f886b14e628144ee95c12d4129ce04486ab0f12079c0f887812c3a044c5c249bf81121aac0f387812de226fc5e78a0917da2c1408983332c9d26fe04486ab0f0a07b40f3878106ea26fc5398bcd125a281a539c78913fe2e124dfcafd1606510c4df497b8f12159c5e28bd917ae29cc5ae897b13fe1df457f48a78d8e0222217c089096e159c2b1842f17a6161c0b2456188664c44943442f82ca022434d87910f1a1e3c2b0843d0a324c44943850d0ec61e543888587085e157a28ccbd1087110be453822709f1059604481650ac610bc73d8c26885f4f4c21e842f0a321334612442fa7a62fc4100842f169e1e5c267851c97e310049e98089087a50e45f886990b492fc62b0808927a62fc421e9439080216925f8c69b0a3a07fc1018bf12ef952961cc81dea7a7)) (q (ReplayFast.packedGroup 6 0x89421f863527ed29760588a5cb0031c1c38887aaafff0754bfec07701395fee339867b2ef914be5d98a670a5e2eaabfcc4a5093e477a5b4c64716d15fde37085d6afeb1914bf9c7c90e3e1a1a39bc7330e6e5e62b8bd7171ea21a547c0572b8b865caabf8c5f72fdf006c95d4c118a5a14dc2998c109f6f27047db54479f9e48040db9056932b148428d872d0abd25c64ca82c312e146cea2391b2a7ef1ef49fb57ed8b620f32498c7c9278d235ea15820112611efe3df88d6afd70a0c9ff57e989da1192bf3c6e5142d5b76bcb84f0942f1f04b6e47cd8f9a285aa94c7990ee91abe372831c8d5b1abc3569528afcb44fc89b849d225d1e163cb87748dff0cc437f475381c21a12234c4690ea61e12bf1c62b0d0105863dc833302c111a623484c8a10b421424e9064afc3038473d57df8f8618acbeec0e10d014e8e2d593d10b724e8abedc6450d0133ee484967091d716a467d88eaafaf08a404d9480af9f04ec64257cd8662582abe4c7d126a152de1c194b6af831f3c22c8684a7530dcc9d457b58b5233fabd6c57309ed5e7e16083a0a6831a549a0577f88b61194058843aae9f0cfc9985485a90a5d3a431c8632561339610287aa922716c43488b6b1086244c67257718dca0c629a0c0f924ef0d2c168927726815dae2089353110e562abb3c19506c55d461c68bc2985320ec4dcd285137101a60348c2888ef159c2b28476ade31f34991457f8f6215fa5f7c2d306320c5c3cb8bee9acb359443756ad8b5e4c22b50c7970ee55a763678778ace706942ad457b8f6e15ea1cbc22b072e4d92b27c7cd071a5daab23c78d0785590e1b9951cac7b07fc0fb81deac6f191421d562f85221a02b15c6450865496605d9258ac4f089c09681deac3b0b4c57449df8b62277ab0ac5a10bca2a2a9d8c6e506324ec4b2656118322049c0ef56018d46122aafcc38d066e2f0aaf4d26f2971573e11394d4ab6322c494655ab930e0afc5ad53e1844e58ba23ad3e108e9348643195e8883b107401d973b015e56aca5c8d21055d56ae1d7803b00b65cec0579757045e4a04bc9926f27d21d7419c807d29f5545e3d585111a8553fe3b2875b0f55530e1b98924a1c30cec574441d8076107402c4e07883e56b2557d0e1155e0ad44b74d438d3e12425a5d3e30d0d107601d841d00b5224e169831e8ebb17443778d32883b10745668abe883b53fc3fd803b1a86530c06a84572b8a0fac2e8841d0b420ea43e893b70f56545c3ae8a8a883b00eca61845707d617442d095c508b2035421e8d432a8a08bca7f87fb07a22d445a58aad083a224c46795ab1c0e2a2aad5c7950f864a045ab947f1cf22942703c62b2a2e0b2412b8e06aa2f051c11787ab2502308499a951725a5530e11794ff0d06530c058829101c9530ea7f95452baa00ec1f585a12b8a350c34387c30f9e51249af84cd09be10bc3418291051e432ca618b5aab471164bb84e078592096c0c18e06aaf70a44b1b54ffa9fe4f8aaa2c2b3157153fe01d94ff00b54f7e29a821927bd53fea7f8345157d53fea7f845729c9545e94087ab033a4cd2a7fc03b29fe1f246a186870b925ed469954ff80762afc1a2805aa9df144425f54e580765ed4ae254c3aea2096c7ff4d438c8a350a300c6010c061eaaa56c139065a53baa4fd66f2c5542f685e83c2a9271b14ac04971858225c2a3dd34f0b4a181c946546f8732078a54bc78d0d51296630086072805293652c8a97149a0dd45a24a9786de2a5aa1cd4b92cf250e2a23c2c1057e263a8d9d1b312dd510e0fc8791251950e694d82aaa80f23cc2c953d38d3612429c3c6bf0b492dbe11b80e4932b265415f8b6ea4c30bcc14a5203a4c2480a9a9c01f07954d0e207929aa0975be42c94acd867e412a558cacd15620adc5b752b38f9205924acc959056a0acc4b8495995620afc4ac5263a9ca157a54cca990ab5482e00f80c92acd38b62d18e2ca3670b0c5b150e1857e0acc4ab50bd83f20aba825c38d2a21410e01083ca871f0e3c9a94f5d816202ac2044ecf84b642f2765c69b1a71285604c9664835306a4077811c93c328544f04eb58f1e1e7c3434e9186963a441394ea9804212949e74e8f8ed218b273dc0af055d399e9c381189cc31bbcb0a4e578a0a5aca1b5c27d0e6e0daa716c279126d386617d82ef256934b62588d2c9c0b12dc38384ee9bd3102c6cc95aa9ba31834285840a9b73107cbc94d99ab524fa42034d7b80f6108c2034d5984a64d6401e928c9a9b103cac64d2d8d3633e6282849099b3482c25491f8867b1b9419e4cb385a64eb2652c325057619aa649c6211f764d02633c18906e607024b9c2c1058625ca61fc2991c7d309e33c862c984b128c9e5424381d21a4407888dd0fae090c9454c0f8b461242606c56f28dd2ff62d085ec97f31a8416f4bf78d1e03ccaa24bf38336120428d4bf1a1ca446c1a5912c93f71ed4432886712322404bb3870090530e9409c8828814f280c05389fa97df07fc1b34bdf8dd22f5e16b831e97a30dbca03818928f5285e1c683be942b0e3450a8a170f9a5daa50ac38d17a24cbc50a4bd18de615cc27c4bc38fa20efa5e0c7332c792efe1ca97aa977708d4a7f4bb98fa2550a5d6d73d26b21a1a5cec50709152e568f1904a96fb5acca784b73843a524a5b5c0f92f592da63cf964706392d76302840a9417) (q (ReplayFast.packedGroup 6 0x31c98546d5819e1b5423647438ade15b43a14c339c5257846db48e59ad623946198e2326fe3854067846d0ad615bc25584b909ee37fc66786f30d1e5bf46f64c339c4612546b580cf08da314c25584b9186631841318dab0de635fc66e8cf30d1e4b2a6bfc2630de635fc13185b13072364a63acced1d623a8c9e68e4e98c34dfcaef4c53a6fe15ac2b784f71ad631d4067846d1c4612ac630868f18a616c425c8c33092a1bcc9de537f9c462394067846d09724dfa711c0cf08da15ac2b7856d2952388c27854a991ca082c2b5856f03fa06142785337819e11b42b5856d2bc2563c1824e23825a155a6b5cd6b30c2045a6b5c8e50bb21acc0fe820b030a204267fc0cf08da1e2c255986d1cd5239671188e51ad6058c08b82f90f361e4c17982fb1866399470e87731cd6169c3a680cf08da15ac2b6855b0aaa06942558cff1ca5388e6b5811702c6239417982fb0f261e6c3b98c4d019e11b42558e2301e652a46304e23822e16ac0b180210f261e6c17d82f30ee6313424a83cf10f2203c067846d0ad615b4b39811c989b033cafa846c8f17033c236879b0f2615ac0fe82050ada1e2a472cd6b02c6045c17c80cf08da15b42b895c905e60a44619841b2f6a61ac24a84b709562394c25892710de21e440787ff189a388c714806501e61f5a626c1b5023a002c53048e5989a31d463093ef266e2392c35c2f90522033cae3846caf6b07f410281db022e30cc20d8e1d036a033c236856b0ada571c2ad84b709561cf473597b51ca535ae17182f305f60be46b5829105061e4c3cd8773019e11b43d2820f041615ac0fe82050f4215b42b893070ab61554309938d09561aa40869864b0cf03c4c294d6b85e607f417c820503b61c7c17182fb041e1e4c1e180df2bbe05546b5986b30cd61b670e8cdd192e399467a8e529ad733146bf8dab1ad655c62d89570b0d7033c23687a50f36083c2b5856d050a4a3415c9869976a156ac33c0cf08da15b40fe820503b615ac3c9879b0bf95b164b696c513056196c1785a48e4706d43914d45abc23512af6c0cf2bda11b2280c0cf08da12dc2805863abc2378a472c5ab11c90ff62d8874d274a281c1fe476f819e11b42b5856d0edd6186067846d096e14926d7d5e11b5d617e01c939b09d6016a532c87b11462992c2ec28f060930cec2e8021003630cac2eccdd0032314ac2dd30d1ce961660db8ea8abdf57bc20658578b3e507ac2ac0211ccd614e010811d266e0f22c28c01b018e278ac27c1830ad615bc9cec71f09ed481634898369b8b15bc2b68dc5261a3a2a6efc56f0ada377c9868ebc9d2b1aec2cd931a9b93039492e4bc7853230a2523ca4714d92c361988b0c943b37146e484111b811496389939c819f033c1cd8399309d033e067852303fa08142928a1d309d14963cd87932409033e29182051d2a1494067852303fa08145e3984897cf333c38f816297c3003c02c45258ad615b42928bdb17ce14ac5e44bc78a461e6c3c9839d02661dd436593768a4b2f1c298852517c12f1e5e78527178d613e2b5856d0a5f14bcc26d84d14fa149c53a584d8a5214d45f044fd89fa126c5e34e958ada3a54b6dd84d0a665b6ac26ca750a4a29c2c25c029005606aac24c39d03bd36f634786911ca657846de4e958ad629dc2b58e9517911ca6248869b0e521dd2a77c50b29dd204e3e18812b08f150cb714a47948e2942c22d5c1133e0dc44d046dda69e52ea264c6dd0991610e1a08390b0831b042d2583f8f8618acb418684a54f08743dc92a6b07b0c845dc891ab0771a442d6874d0bee1aec484928501d23a42c1cc15b17ed11ce079849f08e560de2d884a30e961f8c99f527f9a3221ec93f4d1d80863472a87c1a10e72543c5758366aa9f553c205860d0eed60d6113938303b560ce13e85a4b02715240cb9812b063575421b979280030004004811ab05f172c2e48047002960b639b8c1f034560ae3968772b053609c3404e2f8b6238bc35c58278f3e1e4439049238b4a248c2f35825873e078abadc5cb0bd517362e6975ab0471a8c2838492b0431d2c2c9533d91fa1c3c99e49fb8bc227eac0fc0f10d22391ac0ec23f26cd5e563cc868699cb080c67253c584324f122bfc2190afd10fe198843eaed716bcbb5545b8712516ab0ec33b2c392e763518b9c984b16c461257638fa24b42582c56b16092b960a48ae4ae6b114cbca562183365d8a675c3852e6902260448cea9b1b02246c64e4d8112393262ec08918b93aae0448eaa9d4f02247534d278112349a6e3c0891b8d35560448d54993b022464e4eaf81123aba743c0891d0d3a860448ea09ce30224738402d8aca00b2adac3a52b694f163d893c4947712cc51d5533ac42306a3bfc2130efd0e0e1c195329097159c42556ab83225aaac0dc0b1250d60662299416a96b04eca5a58178466163aa2ec7c528b9605673084f683af1ec40eb4e2581123892c09c227025e077ac08c495092151f6115947cb01f08c49b256278bc219b2067c39d2c4d028605080ceb01b087419793f6b0170cc42f093f688d31b7423458098e5a1dd2b23c36303ea591c1b2548d845e60240299509286e5232c04c0e3278202b4a1b443f8582178421f5807873e4e4a92bc21324ae4ac2364c6c90aa64bac1ce829112c960162669410a5271a4494986b8b00700842d89548887f) (ReplayFast.packedGroup 6 0x1f6443d82f5036206cc6e642f58b36166420d4241819e11b43b483d300420f2424a8c4c836703c42b888e5022e548c73a80330fb203a44ea82cf1a5206ae18393e482ef033c2368205098a3a2a016c02d07a616c42b5856f0d1e5c8c62d96fc805b06ac1e985b1004212a41e6886f10f61f64355857111ca045ca91810f006615b40d8802d1bbe3704ae48dc50a4a27540bb8d110c0e172c2d2868b2dfa1bcc0d9402d87a616c401084a9079a21d447e8879101e21bc07481170bb22394024856b0ade15b4348957101e2600c94588bf05a25bf435d83a5269a084c3d6802d25524f1460541b190f61f642b888e5022e548c019856f0ada0b1c9868ddf1cea57246e2852513aa05dc694860727ca172cb9941ab87a616c401084a9079a21bc43d857111ca045ca91856f0ada06ac0d882f50bee09042928e0b2ba51496019843d0ade15b46e2955f143a1044c2d424187a616c401084a9079a21d447e886f01d2045c2ec86912ae203c494596fd0d7623743d6824110890bd60d583d30b62008425483cd10ea23f443c880f10de03a406782f50d2255c407888bf05a21aec109880085eb06c41e985b1004212a41e6887311e6045c0bb95f31b8a17d417a86192712195437985ee88370fec00383d885eb06c40d583d30952033c236874d186657b40d281d92bb6614a0d8c3d30b62008425483cd10ea23f443c880f10de228c08b85d911ca0124079868f255659c4b91933d08e65bf41098745255106ae0d58615006610f43d287930d0a2e320d5c085006610f4107856b03fa19546e441779a8a355a08bc3d30042045c2fc887311e606ac1f895f32b9605dc12f81b10952106a0d8c3d30b5600cc0d882f51dbe0bec70841b190aa0bec6a441778356572c1f8803307a6008408b85f910e623cc2d5817703623b7c42a82f58cba4af20d8c1170362106c1e98021022e17e443a88fd0df231a434782f4883706acae595f307a6008408b85f910e623cc472841b05ea14940aa81832ae236bc6ff42f58356572c01983d30042045c2fc88710fba16ac17a85e31c5e19743488dde8a4b0f4c2d580cf08da1bcc2f093770956355c95e8ebc883706ac1f883d30042045c2fc887511fa21e4407886f114616ac47280490cdd06ae01983d30042045c2fc88710fba21d447e8879101e21bc45185ab05ea239402480cf08da106c0d58e9b0cba178c379852502ee06c474f86f91bf2060c9bb84ab1d1619be079868f2556240cb38972308e6084ca06813b0cdd149608b85250357106c0d5803307a6008408b85f910e623cc9b98da4835700cc1e98021022e17e4438889b10f2203c43787d905ea2394331825b0356208c0d8841107b2112c00080bf02aa4e0220dc03307a6008408b85f910f21ffc3b7829108360a3c0328a61011a03246bc476f87a6008408b85f910f21ffc01983d305220a146c4841b2416354a292c25b1b1108162b685711dbe572474f41b38f3617a45da80cf08da15ac0fe82050ada0a4414781b2883312a40aa8a8c80672394067846d0ad615bc01984190a4a13bc27b8179092a12dc255815518e914961e980cf08da15ac2b7852509de13dc25b84ab02aa204440b876f19425c9c65a481787a637fcb938e148edf0f4c00f88110ad615bc27b84ef092a033c23684ab02aa1dbc08b85ab2e464e3c733882b036a0ba4714476f91ca15ac2b784ef041607f43d0876e902323942b5856f09ee05e4277820b03fa1e840b18ccf0edf17bcc2f831d262a578a20cc03308322392019c8e50ede060c3b781550de60f4c47280cf08da204427581790066119c40b9723093e16bc2d88c751dbe1494ae3481787a63424676849d11cd00ce472876f0f421e4c408817909d61c840aa86f30ae215bcae283d3041615b440b95e1091a122c18d80eb00261a2c2d193e5081a276c6848be719c633b43a18cbb19d21494184803318f24a2c00f883e93b715c42b788e52b8a0f4c01096fd1d0a3ac470a8de31a763a7c2928309006632d4167883f80ca20fa40bc3d3019e11b42b5856d1d8233cc2d89389004212a439e8c611ccd20463b7815507a6033c23684c50e26045c0bb85ab02c65c8c12f8dfe8edf204437983d3019e11b42b5856f0ede13c424a84b90956205c6768cf31a12239e292868f18f2007c965481787a62394105879303fa1e8447396fd0d1e205c6ff48e791ca082c3c981fd0f42385440bd2f7219e1feeab4831c8edf0c8437983d311ca01242b5856f09e21c7c24a811702c60bd42d58021079a21c43ee85e306820cec3b789f316a25bac3de82c1077221a45d4813b102d1dbe4728049019e239c3dd89db27ae2b8a35cc7d910de4f42280c03928390f4e28080cf08da1e6c2b5856d0ae20f4c292839308b61ae467f839930d11ae61e98525192e0e4c66e801d0a0239ac067846d2b8e12ac72986b9122220349f792ab1c3a06943b746b987a60e4c067846d0a4a571c24a856b11ca15c422d8679022e1fec2808e6b1b7a1ae463486f3083237b23fdc56b07a615c422d85011cd616a42d681170cf239921c9c8e5019e0e4c23643d39c9e23943fd8e4513fe0f4c7254985819226124ffce0b2b96393c3d2820f0f2615ac0fe80e513fd35ae2d085ea8f53170c46e45258f522392280c0cf08da12dc472852502ee14046f6825f022d31860d2855898a7)))) (q (q (ReplayFast.packedGroup 6 0x119270ac5a30de1384625484a7245d382e386871d02ed276e0fc820713b606126ffd2ff1aad37e636a83049bdb07ec10680e69bc757c427b4ddf844e076a6e9c7950f4e1a02513ca27023937361f284f69b931f24c208dc58dbe1c826e0c16b02ea058a6dec3bd077e07e4a324db78bae4bfa6d7d4d929a5364e6c98fce9b57355c3cb8a169b4b1b943904d93819203147b24d898f865c0c3404d7f894a614a18ac23d0592106c18a86010b4935e62ad855f183e58924cac9950aad355e3658d538f821dca6a4c25328fe49cc0b14d4580225d4a6a1c20103f2077a69dc7970f1a1c82694c1d30392058a68ec7d1276d34460a981629a13089c9404d058bce33fe36f820a99e71f1c85e4ced8ec215c2674c4d507d105f60be816d0bf9338e11a80e499bb08bc0724cd7a5ba333e0b7817f02c53326c209826998b51fc0b14cbf8e961d448a74cbba4ea136265ac1fb041a0392650c78f0f3e1a1264bc01d101a1ff4a344c938346058a57bc71f0bde546427b432796a20c9c57b48df8be2237a645cd510d09321e2f78345057131feab3897b0fe931e63e8960e98eb508419e8c698b8e17b2630c011001e1794c164c5b8a2a3392626c33d0bda171c5064c338bee324a605c13106092fe660f851e86c30d8413f4be78e5a068a5e3c4ed0bdd124e40c8492977b0eac39b817694cb03cc0db801d14ca201c08e4ba981ca39bc086950c95ff0b8c179967c9247067496941738c8a596a0b4c16902e617f4491809d03860bd2571c32506662c0a0a4c14902192a060fc943c943b0eb40a281628b07160c973976493ff570cb5949db824602ca4c2c22f015e058a4aacc1b2e8524ce2008735177a10ea0afc3a50272057a492c3392d5d248e2fe9445013924760bb802d2e7d239e020803d02c52396100930524d2192421c47558966575a017c5b1003e1a4407884a9255e55c499c886f10ea084c96581a701d223f4a2c82d10d7604e439287ad0eaa2494487897b005e209a45bc68f08e521562a19748907f4e5c415d5f115d5173e2e795b12ba9208e0e181629023204440b908b0946419a40bc497093241ba408d087211d1eae3db9603123a52b23d2c07d02c51a660d0836906ce4a6cb188c228d2f1b443d086970d3219d433e81768f435d14368402d805a347202ac02d00a9173601685cc8f3700b44914793805a5fea3c5c02d30011dee016949e8c0300b4300476f805a545a3a4c02d1a851d0e01695ce8e1700b4a7f4705805a4a7a37cc02d2b391b560168bf8888f00b422346b3805a2bfa350c02d2dd91a7e016978a8cdf00b44aa4607805a5d522fec02d2cdd17e6016869e8ae300b4bbe456f805a5d722b6c02d24b515ae01693f08a4b00b4bce44ff805a374a262c02d259d11b6016959e883700b435043fd805a53521e9c02d29cd0e4e016949685eb00b49a542a7805a0a9a167c02d26e10906016937a842300b43bd420f805a1c2a105c02d262d0816016870483fb00b495641b3805a4b8a0d8c02d252906ae016929082ef00b43d54163805a084208bc39f032e152ca4440cf805a1a7caa04033805a34741f5403180160014046402d8ae2239401681170062548c019839319c500ce016811702c60f4c00f932110e623cc019839319920ba41778cd707fa3422019c0cf07a6045c00f8163264221bc074802d006223945b5830727ca0e4c01681170062618401940cf805a033c23681b1072633cc255811702c61854042878b05e64cda019c3d3022e007c0b18033264221bcbb585af005a33a465d8d092be6170c3489561197d058e1c9857111ca00b408b80312a4600cc042843d041e07f42b68ce31a0a57240728ce9198a10444c24117805a23942b5856f022e12540b18ec718f1058e0b181771c1600b4674803307a60a4414181b31a0a32fc66281ab0b5e19845e34177819e11b42b6856b092a24ca0b1c02d02c5045e08b802d07a605dc2d785b10e920a445404177805a058c0bb81b391ca14043d2820f05064a320bbc57111ca548c01681ab02ee1b5467141ab805a1b5465d4177805a170c1488283051a06ac0d881771a12341465f8cd730761d0a0d8c02d019e11b4262830319e506ae14682831c1600b40d582ef060633246748cbf2682335a0d5c28d05060a4401681771a0a32fc68488b719ad05de067846d03aa1e6c3c9856b0ada0a4414685fc822f00b41e988e5019e11b410587a118f21acc17c8c8b06060bb465a831b190e16c49f28c7f06124a4c37984fe805b06ac1e9802102ee03cc24f8117079221e4407811b02aa1ffc4378e0b07e200b44728855196a25ec031808d0046481a08bc02d0ae2239408b9523006606ac74f8e8508222e0a0d5d861022d05de2b888e5022e548c1e980210066033c2368177264221bc3ec81b10356131473a8e8b13aa379c69441ab83620f4c0108177264221bc0168e9f1d8206acc3141b187a600840198177264221e43ff802d07e2382c0d88855196a482c6d541b19c1657cc1e98021006605dc99088790ffe033c23684c51aae32849058d9282ef00b4067846d036208140bb84c52b963af20d8c02d022e043c47281b11dbe3b04af0984f30b906ae0788033005a15c447281172a463a1420887d901d221ec4ea82f51a7606ac16741b18ae2239408b95230066033c23684c51cea3af4208824110de) (q (ReplayFast.packedGroup 6 0xc84179948305c654340868481309a489414296df06ce6002918d69b2c6948961b1984d2fe934de1cc8dde86d70c8469b86832dbe10f41b5809b29fa0a3414193ff05c60d943fc97f49d6348c4758922510215fd61d08b488ff315cc3fc448587a650da1b5cd370ae65d74277838302f605c4bfa8ec3070650c4055822f29025364341843d2dbe0c8463c8aff05c60daca86810d090a6134c00d6352ff75a6c5a457f5873250d269bc5732eba0e0c761829109de05ec0b8822f14ba481c692943129b2520484382e32a1a043469b84cd0dd653aabaec343070558d64368b48ac2756445ab857f14a13b0e0c18383870653f41a34383a9fa0e0a742d6130ab50e0e38f8ec3070618f4742843d0f920c849e396352ff62b2cbae8b66ac6b3b0c3e493c72c695f761e987489d875f7476147f9afea1fe2761ce85070618f421e832105e6520c142829105c653641b196351d865fee29a8a5eafeb14c42998a7cac6b0c84ab04ec3ac6a2d9a31ed6f52d0d0e0e38f94fd07063a14a6d80d90f920c8476186812dbe4f1c32082f315fe2a2c14a969f0c7a5a9ec2695609d870e0c74286732d4e1374bee85730abe1f24a6d86270dbe549402d927500765764bfb94eb0d3e120c164984d1b2a096c76156a7ad4e5f7614293fead4f3a1421e83830ce6115c31386df0f92571419095251692175cac881b32d3558d6b4d959087073a14a6d80d901ba1f241cc96350d025b7c9e382950c820e0c13f56358ae63a1406c83992c6a137417c9434ac6b3a14a36839901b215cc19084f112ca148c14293ff2ac35ed45a45435a1964e4a742ce8529fa2d22742ce850e3e5bb2742d7f506421c7c74243a1876221b41d08a4705665a9a742c42b29b61f242b993dd0d06423c34393992cf258d41488e6f286a55847425635a9b659e49cc908f085615cc27896352f6b551423556358a4658d4c26556186da2f04b4d54c5925e5582760c0e11d8152b6a7b94c529595e7616b9398af2b037406a8162af1708f416487c9175a423c75a92b3059e1c8434e964caefb0b5cbb84c0d981a05dabb2c7c92c2926be19c824c85cf1f0c1c2872f260a1ddc17386cf135e06842ab575d85661efabaac6472e795cdea508704ae6701fc203570183660b7ab7cc8e704a15bb634196eb8522038ab6ec5070aa95b6e38f909aad230dd4ac84d319a625f5452e567d842e0ee2b39d4a10e264c12b37c72f260959863968176ac4b1e643bb5621824e0052617cc2f25792ca600f8b28ac1f12a425091f6abeb224c39d55f387a61242af6ca1d00fe5422af0c3ab2b3d577e2d796f90c39576eb678134999319043218cc8aba708f412795cf85920b3aae3cd4b2b8d572e2e6908aab8f5754a8283e6ab63598427b55af9ec60984862541fa17209847aa419d8072507ca9295690b420b3c50e819d185600540cc873aab3f016c4918cceab3b143c99a435f9856146a041c1ff010649ca0cfc35f020e0b7a0cec19f033a1ceaac7c3ad24e600540b18107063d558600a95ad2c4155066158bfa95db0ca457655239fee427cb7e90aaaa2f06ac09a54ff85ea3442a73d6db17b62f242968a76a9ab14a45c554d38ae21b429dbd3b715711bae37585d6a953147c29084ab091d527e36f8bbca92f2ae45058aeea9130b540a45469a3f6483c8ca94a320b951967b68f631e0a528c7a2543dad220c72a06d78126a54fc69399271068d00be46c802ea7df168436848898822112c444955ea79b0cd41978a5aa78b01dc286840693ab17fc4ea4b2d8b5e128c3a5970093ab01bc2088b2d13a94ef60989728a76f08fc577538796925bfc191833d15dd431e0158029218d4dfeb828b8e93cb0eb42d28e2f0836593247fc8ff13c9337666e94daa6f70cec9bbc7c92c2a545434087210c8261029b9c00f049933a60168ce902c54dc63778151063a0b8c7305363b056157a9a6cb8b1722297c29a8b8b27fa2d229a5d14b1e6a098484e533d85d20bcc18d531586da4c5299bcaef17162e3c55c981d13d94c5e117963aa62b2e2ca008b48a617011ca3f53058f861dca981ce2124f91d4e3e18752a5ef1f0c0b252e78b56169c8ad52e396921efc5c552cf88365e62965ce2f06354ab6717942ea5534cd4a7184d8a53f38bc18f529989522a32745c5711d15135e26b817688ff11fc2ad5293a73654128ebc0ad23a702acb1d50498f6a1c027e3c23507525cda751c077087506ce1d5817703663a8a095c12b002938a63cb9292812b034406b950b012a38a2532d04923ae3f1c8e98a6523b14a5604a9302a527184c71752919a1612fa940c7c30d01496e2fc848ea45f1f24c14520b8f865f72903c1fb041a037a847c78d2f29422e01683eca10f239c126506f9f9e17f40d14feb845207723b3c2cf0ad91d7e3af87669f9f036c06981629f4738bc0bb4edf807a094a6a2c00f1a89308e2af855b0956308a763c6e50676285a760c7c10a493af625288109d63204425492309d471ccc2d24c0d981a56ba74fd6dd09f13a6eacb84bf099e13da745c5f9097d3a16c2693629ceb4e1cc134e6b8b3e3852733c49f09523faa732c3d3091d394e7ca8fa3093a3e6a3b3c76702ed392e7258e4f9c9e129425391d09c9f473425491e89c974a648238e45894641321f5c5cd07d538be37686e90b4938a693881629c4718340bb4e1d89d2) (ReplayFast.packedGroup 6 0x1cf40cd8655017e4f949d58c450cea037406a8cdd2f2231a42628df31bea333c69b8f5387360a526fad4db219209fc1cf82949be738341d98c89003e16bc2c9947511ee351c3fe95652b4237d266ed4a10e262ed2622c75306d12bb6bef836986d25fac576447d8b8e172427c84f724ea136423e982e987748c48964ac5820e058a501c4dd24ea5f7426c49c38592097412b8c3a934b0b246b6825918890e0e8968f5304b242da1b4c369070615ec1b493591386038c1c197910cf219f48609593240e066c2f685c90b8e13fcb478a0309f213dc84e89a509b22b1414a4a03845e474ca1849a59386481c1b480e30cfa0e0c2f685c92f224304ac9838121390e0e1b489c301c619f421e90c12b26481ca6c819b17721c245de838315da4ffcbeb898504d64b6450189d3141226ec4d24aed86d220669ac881887070da44e180e3218219f43848bbd087a066c5dc863d07052b267ad913904b242fa562c4af06ba12b41824a3fab4251cc95f49c386d24f949d5881983362ee468a43fd865e0c8c4e143a19eba3374204436983362ee41d083690136025cabd8a3f15da0ff4b6f82832b860d94562891b05da5ca21fec29106d3066c1b48a3f07fa5364b6f83a106ce0a549bb80e308ae4a6cac993ed177218f417693a1307a2b1440c852316925ed45c5436987fa564ca6c83a103362ee414782852b860da41b1863d05de0bb469d93a112362b162ad91c50dce613433246e79eb644e413391e487fb0e841d5819b17720ff4562868301aa4ddc373891a958b4fb4a9283ab03362ee41428ac91be6246c06a86e780a6567a1fec3a127da0eac0cd8bb90dce1a0ca8a80dd01aa28fc9bb959f0076014c01b82f527e613dc27c83fd0342136425796a7158943f63e487208dcf4fb4a9283ab050a37cc06a86731592567c02986e695930a146f980d5051e189c1d586df159200ecacf4df3a11e39bcb5c4a3f87020e86576819b1772578c1d0446d94b60cac51f43a188da43f43418df30136066c5dc828d05064ffc21e91c50742292a8e2d1c5225a099c7a950fd852211b26f9d57b08db2bb40cd8bb908da37cc6e4891a9be711b4ac9819b21fa37cc576846d09f213dc3419593087a54540cd8bb91e3249bc26c84ad1a1612bc182828127fe4c54918d545169111b6576819b1772578c2364a9996922a64297923088db2bb46f9846d0d0610f40cd8bb90705498e89c90bf04b647921c1c38317154326a6d96cf00b613dc17a95d929c6068a68ad497169111b6b6f95151ba60e6468a829529b655a402d93ab007600dcb45846d27e625926f9caed03362ee4313828527fe37cc69294d901c6481cac9867b21923c6448d90fd845e5964a1850c9a4de421c127822f213b13dc606879725513c6678c90fc9be70a149ff828f15da066c5dc8df32bc643222bec57d213a097c8a546e780b613dc27c803b0dd653ac373847b2bb14326a92819b17724322912c25f1b390e8652383a123af14d45c850c99d9e2aaebfd8a4a947b2aac51e4ecfa16e44b412d91c49d87476c76791349be754942158d150ce6016c01d80372b6213e4375896529d61b9c9f94dc9845e475ca184aed83364ddc1488ec30ce6189c3e4819b177237cc6e49593050a37149ff86cd06064e845c587f9219e55824f5caed13d53726761867308ae189c0cd82851b924ffca9294e52fed37ce31387c907321b7c6e28dc92dea1b34b43943526be37cc01c85d69d871f240cd8bc199921a1a3a9c62b0ea5066e0cd845917820a44be086830c8656ea555c2b306ea0dbc5554a3d856628bc1b88a3c9a430b641b14c6385b60d925e0c19b08b2038c0c18aff980a02b402d4ac594ee2d8456282b31f6d2bce5d989f3173e2d44b288a668337066c5c54ac98f922b2433997f703652b267378bc125652a665d98a6716a23484533944d165529be3bc982b0aad297660f86a8946b5a2c007966a8f6f61145044715948e0dd4b4c4383aff656445a442e7843e27720cdc19b26521edc04d8a352fbe0e0cc1f80d305cd15ee9cd93aa85cf1c54c1f843d0c5615cc17385d9010a1f0c19082fb30564c143bc85570f3a148c37c84df030e29742bd936894bb21b4a208a508e2b528438a938a8f6f1edc0cd862b0ae6481ca6c9593070650c44c280ab146a0a54bef82f90e3e36bcbc882e704fd28d61cd819a943703643a947b78336060c1c1473994de2ab21c1c62b26520d1c1b5c39b0d96482ca509304833715cc1c1822f2eba0dacbc88ec314ba1ce404d809725f649c450d86750cfa034c17185ed0b8e60bc3db8a3519ca06640cd9334946b05ec37c810d0592498c63182591b29286e1b5975d07061ce4761822f14ba5e4497d809b05e6520c2b98321278252546f6948d015e421c3db829105060b8caf283631532286c5c88b4906e2582caa3846a8f6f148cc268bf30ff11ce6761975d05e6520c1b59791070608bc19080e328625364a40867901565bd414a8aff04fe1ce4c268b4908d60acc51a8ac92f9a2b2a2bdc7b70af6234c48c80930e021b5c5794ac1958208fc57d4d3780fa09fa50dd1491ece0964864436b87060dac04d80851d860c84b7694fd05220a34141843d01a65b7c6e986f905c6061c1b297fb2c250e861d08a4714362d5a1b5c3831d865364a1880ab06d602b40928d37045e564ca4080e3087a))) (q (ReplayFast.packedGroup 6 0xf32652d43b18c71ba437694eb2a2931861c68346987707dc0ed4bbd8f922ef2614c333254d2c3610e8b0c8c0f089c3034c0580424ce24e1c4a93005269625497609267270c4d247338e66318a324c649126526161d78984924b05144924bf78f8a611a352c44327f1067e352819e97af08f4ae74ba98ba605da5b8c2152909284600c8a1093c7006c4f14b2989422fda586c63719492bfe06e95b6957716bc6144a998b562ca2538c4ad1a1d28de21b95d4941753ac9cc85d691270d2cc0f4849817a058a3a9c5f72bbd14867db8a7088b33ebc89a912f226244f4bb5913286cf2c34573832b16e10c3e3e8932685bb0c3c55d419b857e2d2206ec0dd08b21d4c0cd41e580b65b3c0d182f483370374a8c8459046e1f3c0f295a30d06423c3d3864503363494073964b013602b4a1b8165298a157416e96628337037422c81e50d060a440cd4287a4fa2e120cdc0dd08b208dc0f295a3180a00d49d796491d6a1f3c0b2828717ae066a143c0dd08b208dcad193af2c923ad4a4d83c5063a34520f2c0dd2a3211640f284e70bca1c241b382871bda038c0fe809b183e1572143c36705220a1a1b3c0dd03ca1c7c11b84ed1a621c4c2f284e72a321164be095e50c820d9c860949501364bec2ae85212c625af4146830486cf0374be087a708b208dc0f284ed0e3e0f14a4d85e527b21c4c38484e709c25464b6782870136034409a855d127253fc0d08509051a433c5ca8c3b146e0c3e57e8a0b16b50a1e06e81e509da2bfa0f2c0dd08b20794b7581e5050e0a442f685c701ba546422c8237180a32d4b24803503fa4d7c18784e309d22e745d4430f95fe0372143c1e50bda171c5fe80dd29361404a8c8237050e021404b80d1196207f4187819f05ea333c02d430f8bda171cac792731126567417a42878bda171c06e8459293614046029649006a0a1c0cd83c51a290a1e424831c83cb0374be085c50bd9037606e81e50dca0c3c1438097067634da143c1e501ba0a1c187959321c10a1e06e81e50dca0c3c9d68a9883cb03740f2830f050e189c7178ecc850f03740f2830f19ba0d9a0f2c1e505220a1a22bca3d08d50a1e0f280dd050e37cc22b830f1bea318272cc6750cfa3392630c3ad012e49cc7e7809b09ee13e46308e6103325e4ca1b94f1049611ec14192970b4937d606e8df30c8e5334bcd836b294d37ce06e81e5012e49cc1878a9f0d0537365b3853514a50a1e0f2828727fe026c18780dd19ba1a0c1c08c6181b60eb427b81511cc257541b58c609a6f49cc18d4cdd83ca025c18780dd24e62a7a630d62320dd2a66ad9805a8af751146ef41e58af6318406e81e50c4e564c1878339259515ee0f280dd0af60c3c1b3d5151d99079663080e308ae564ca6c830f01ba0eb40f2862b0c4e349433d828f050a38bc1b1831f02ee5e4c1d684f72c461a7c39d41e598c2564ca6c857b061e03741d695152dbe0c7c1b387d1046a0794167c2cf2df10d9e63080e308ae0374ac9830f0af6545418f979306360c84b6f843d29b2482c31e82f3052a0d9c1359623153131866308cdd0c4e037418781832559337663080dd0af60c3ca8a8183285d31862bd830f01ba536c02d956924e656cca8295150dd253aa622c86f079915ee18780dd0af6564c54fd2930bd915ee06e8a9f0af614046264a9f861e037454f850130292a7e54f80dd0cea533402d4a9fac920c3c06e857b0a0254142f6430f81ba0eb41878a9f0dca311466e809b012e034c06d927302c6041ca1b937b0f9219d4630817699bb311454f830f01ba1b941d6937b0f92585433a8177083616943078c6985d20a52622ca9f0f920c3c06e979d0d092de672c861a953f0c3c06e8a9f16f231a4a8a82d3045e311406c82ed251131161178c45286202b405582e32c7531160a283ad188a4cf414a4c69953e03749cd8c4c988b0354bca8c2100fa542cb5f4bb989363af49154b79953e523416a80dc953f03741718a9f2736378a54fc2e317720c3c06e8a9f24160b4c31e82e92bba2aac8e24aed801e094254fd56901ba0c3c171951529b650ea3fdcc2127810c3e54f830f01ba0eb43138ab70f921fec14593ff012e49cc717831d1b8a5e2c34e80db01a653ac359824b286d2ade3e48671259d2a7e06e8a9f0ff6037404b92730c4e38bc31583ad05aa0b5c169943729d64e641258ab70cee172484e4ab79b9a175a4f2c6710cee172c4f247fb81ba1fec54fc22f028a189c717862b075a1df419c82d505a653ac9cc9421291a092c33d81770e7624bca8493168ff703743138e2f061e2a7c3fd82ef21f92a7e3138e2f075a19c433b867908365924a7585cb06391fee18780dd0c4e38bc31583ad05ae0b4ca7593990ff619ec54f9593063a175484e4a9f81ba55a449c47fb81ba0c3c3138e2f2c921fec0714a31953e2adc1b98a3094370cc419789b491ff23fc197833516f120667b3914904ce4822187c0dd061a0c3c3138e2f28790dae27b96d929e10da6717831c81bb066c5dc80dd2bc60da4315836a88fb0e6c6ab40dd86d2066c57680dd012e206450d847d24e25ca43a980d30bda048cc17447d94362bb440c80dd012e3114069847d0bd920661b4862b01ba2bb42f2881894370da406e862b143520661468dfe81bb2bb406e857b10322bb206ec0dd15da4304903973706d1037657683690c56) (q (ReplayFast.packedGroup 6 0x35c02d82f5006e00ec06880d92ad20d1c5ef8291050650f43c7879f15ea163c9e28e2883cb00bc02d803b00ba03742f795dd013655a427b84f903ca130424a912f2276426c898901d0d724b529d5d0430cba5e020f2c4f7005e016c01d805d01ae55a4a6d83472c46398416981e4a743040c18253918cba40ba9c5ccc11b4e30146b450eda28a45bc89090ed307645b20e8c1d1038e058a9bdc79f1c514da65be84f2958b00849e7410382062b129afc65d22793ac61948b149773407c8a0914f180a4472408ceb11022129c5dc535d8eae2f5c987533d8f461e543905339988e10ea993ce2308094c8e810849720513d767ae951ea62b0ea41e286fd2a860e3c1bf878f2191324e711840a87770ea41dd837f192542ae304860d041e2c2284ed5d121564272973c7c72cc1388e3048e22a54f4a9c5d052a98c12183470552a78a0a49f28a1c5050919188e8a18021003e3e3a223d5c51a661934c0d42a7888e188c1535209a65218b2900c3ad0dca1802865c6cb0f8218a46e250c18a9e2592855d5d1195e129492850998f823712630c34718c24c8a7f4c41f2aba523a7d1c3ad1f453af69008fe9036a41fa6d5c32f06462732671c6df142d3376a1c8ce2982f57a4a554b6f8c5238bc57349e1a4023fa490f907f248627848d54b1da7225162573c0e10e1509f62a581e2805f09f401794f500b92b5656a9159230240b44e19126805f00bcb6794db1a622b9c01796cf29b6017458e827d1a6255a4a868b6f157d00be58e827d005e016cab48c16962333044e18d6893fb1424248491586b6245416f445996b60cbc4fe43a184f23af2017c05d2d9e536c58e827d005e34c489e8d6d1f5e44bc00f805b2ad2543401d80370d5e0e84bca912f1ada116438987190e12596c89f8177033e446c34898372272569c6e8843a88b32dbc68a43a1962211641e3965b12aa0e8264bc39b1b552f2e37294fa96df5d4c98a9292963b2c7459fcd3114052c7613e95dd1a6217bc9154b11a27a44d4b7d913a961b2c745884ad584be426484f8ff7138642aa1e3c59f0bd509f6698827d078e0d04501447b85822f2a1e3c27d06820c8401782e305f60bcc17c870d0e3e01741e397d52d9e55a4a8686f3092a2c3464b8ba115aa2dbc23d843d167e320466081b508ad325e07085d71bfd2dbe65a8b6f0abe03842eb820a95ab10ac21e858525c526665a987bf175d0f1e017827d05c60bec17982f90e3e0f1a2accfb9205a46048939159036a1d344d243c78de62c344cc8ad525ce0f1a23dc495174249f42c284f10ab21344284979484fb34c402e96cf04fa016cab4950d006e325c58d847a992f00bc179805d2d9e543414a82e304fa10746988cdd29ba4c8c64b8791217f116c21d8ce3ab5210c4ab14cdd80b600dc02e96cf2a1a55a413e8d3108f70d1c5ef9293157d09f601782f300ba5b3ca86956905f20a54171827d16362dbc1a3937109ea1614904427d80b600dc01d805d2ad234c42f790bf068e0ea411a93230f1e1e442eb84f709f24a9caec827d08f6169247cc85d11f1325ea868ce2878f0f1c48886bd2a561d3489443c790ee0f1c7d99021036a325a56acfbd206244ac66e915c93c306d46024907a29e407c25491408f9b241c5c5402f9a622b5402e802f13c21f348604ae7acb65d4c55f4a0396920b045c649e195aa0d04017805d1a624302364d5850bd50ff61fe8ae706522782332d13f203a12a4897402f805e55a456a805b006e1abc14293d50f9a3452017c2fb2ad20174b6794db15aa34c4142805b27aa00ec38f950d05c60be4147834106421b24386871d140600bc3328b3f8b0a2e84290402f96de00ba501c2290856078c0ed81970b0a080c27890cb01c2280a364c2f905c60d04190870d0e3a139c364802f0ccb10f497144578cca1efc528402f850a0a3c30a8cb51cde00bc4cd860106c6115c07097f719fd115e3328a47138232dc22b8435167d1b2621586c92d764aa258bc375162d4c563609826a5b31c1c38892cf8c0218b2851d0e12146097cb8750a39fee427c24f90a2a1c344bc80e849f226d305e01b86af219d2dde7d7913f225e4d7488d4a8f97c60b045b04a2396ee2a3c5119651182d430614290e0961b45048a7901f2946447257ec1fb03b52b0e5618bcb16b62bf458689fc95ab4304147805d26461e44698932916362b5406a805b00764aa665b94e0a54f13e49f9896521912b56860805d046a0ea473782f500b5266e7b39144933326648a5495d93360adc161895c93333ee481681b51331266e4cd82b515ad26668ac912723023014816495b93320adc161895a93332b5415a8998a5274d3c15751439f6600748104ac7856a0b0c563402f9b1a223c6b99143203e453c88e802f22813d9e7da9027036a3d9a860cd3100ba0a1486085ef2bba4384915d13b24172e3c2f08b8ca183017486096a3046e0be41a3828f050a34c487096cf2ad254349b880e509ea569c904c96523a73edc52f50e194b22afa860c2e3068e42fe02d84f70dde56ca52cca592806038431650b7a99a529a84ed235094e48b2837ca790bc229ea7b3d153224245bc602902693ab44d484d913121ca27548994f5daa4e00e4a9280af05593af612385a49beb38bca1d4df3a4e60c5a698c0dd00b902863d980a09a4b106c5054cdd836a619a460c5ab1182) (ReplayFast.packedGroup 6 0x8b453994b7126617b42e384ff16aa078c0ee839d032e4cd25aad2fb05064ebc48d8b5482a71abc3d58b770b0a054caee8495208e0a044e58ef6a08f5a74527838282a71abc5bb85ed0b8e24cc2c684532f22136c24a87ab01ba19546d6954b25f60a0c00a85fd02a60c6417695dd16ab3d545aa8f5e96ef1abc5fe87cf27321a123d5c3c50d5f1eac3e486af208e189c6e287c901ba3324c2086cd16ee1a1a823c6af0f563c0e3e480dd2c5a1a025bbd7f716ee11726f1c42302c52dde1ef84f08ba357fc8f7874f23cd0d761ae85d08d7310c42aa46af8f561ae43578207075a17940fb81ff2be2422c3e486e52ee2037416b9799273248047118f030d091ae64998de3219e1eac2f28b770cea19e43828c1f0e12082c3898de30d720e641749047050203744e58aaea08f44f48978f33227e446c00d8691306e156c89c46b98d721eac2f28b770cea19e4382870904162ef43898de30f92195414a860f2f3217e49fc9047024e3f24ab190c9291f44bc89f9137093a3912823caab07051ae66f190cf0d7125fe8a7914d0e96452235cc28d0f562ddc38480dd0bca19d46f1820b0e260a0c4e59047060a25fc35c54839c464bc24bfc099024e04cc22e801509e2053e0a7897e8d73272c3d5867501ba1c245de8aaf225a1ae4b6d50478f56037433a86790e122ef438987c90caa342c20d82ed2f322e54711904696ef378c3d585e50f921bcca4186710522189ca758ab7308217e48678b7721920a144e54b77a25e44fc5bb849d226d52162669684a9071eac06e975f1bc6433ca22caaf1f51378eb2787aa937326e461f47abaea21eac6f1891a9d4701c4751543fa04e4484c01916e879321bc1e44fa581ba25d2774cee904b23e9266ec08119b91eae3d58f189def037432a8aaf1ded411e5578e449c9f3ae44ba497f817225fa722d12f1e6644f4b9291328f57176427b95f101ba1eaa6b1ce4f208e39148284b5596aa358a77bd12f227a3ebca1f90e49ac73bdc6b15441803e358aa1fc01f287b17dc6b147abaf0a2bbc5c789ed0f562e2aa1cd2b7079550d620180148107081c04153ff80f6058a9fcc41b0ae20c129f6c55f0a394f562408d5e9277088c10c893a943316bc50c9320a79f1b0c2d253c58a9a5a729d7c09928754eae2fe809ca6bf4bfc5da53158bf2122a3a9d13d225e1d4c87251eb8c8e42da864c0dd155d430e0938210a1770114a1d50b98b5e28641e65069834a61527abd133217609647ab4fc98c8e52ea7afcf5f2186096489e4f55a25e3d5412c90b89b574e6c63a41edae8207b26c0c0111b0127ae6d589ea9f535e1479945d18c1e1cea1e0d7930ba108c611887d10781081610298409eb7037422e4f0388761172771c4390172507275cd3492d9244d26acc4ff0b491746af883e71a96174418e42b18ca20ac257dc329066a2bea158c0bb05612cfe59f8ee304d209747d449f78b9635624dec9bd065627da714c1770b9a1bc26c0c00f0346239a61dce2f063130aeb269358982b006c0284b9f8b5616bc8f54b5580360084781460b836a6152102c60b0c1e081259fcfc91dd209847d24a3784020ac235ec10305bd0d6e1ad81a28d6f1af42ca86b687df28dc1f74b1391ce507257cc6371d712b767ad874b1ebd2b4e62384328e2b12dc2af46b98e2a1ce217aca4d0d72178417a4aa7adc20ee4b498c1485eb0bd459083731701296eb5292d306c511ae2358b9e82bf524c0af4a4f972227d65a4837514bd23ae0dc8f9e8fa72d542f08b5282cf059c1f6446b88d62d3211fc46b0fa60dc4589823f15a51f4e56e823f154d1ae652685e1149d057e9a786d10c52057a1ddc7b1287d0dfe6159732830f061c7f081b91f290bd65278a5a830f06ec0da906882cf4cd42e6415f8ec21d5c7d140d7ab5210da02dc1ff187500be02e80dd01ae0ea41d78abf01ae0eb41d4802f219e35b2017c0d7005e0a446d082831a7a17dc164805b007636042e182f905f60bcc6608da71aea0b8c2d688931ad1035e017805d01ae0374ab4816705fe0be41de87d3005e016c01b805d02ce0be4ab482ed062e035c17f83bd06060a4417a81c32bb6125408781870076008c06c80dd0092057c14193d506fd057e6c685ef123644c489a913f227644f4896911b0cba1d343488b5313ea2be447596e5082e057a0f2d35f2275059e0f2802f00ba035c02d82f5006e0374ab48b3f005e017406b805b05ea0eec0f2816700ba037401795691c525dbc35c4e2980ba00bc06e956905e64cbc3e9c2830fa5059e01782910ae6016c01b805d01b202fcab481672ede1abc867912f203a44d489d913d0b5e4eaa0b3c02f00ba035c06c87cb0b1e072429184e7030e0214024832114be27b40b38b84967f1c7c38986af051a596c182819f0e090eee1dd805d005e079406e9569051a0a0cb7887d3a7aa2afa1ddc02f2ad2017402d81e505064f5414696f1013600dc01d80d906fe0c845a492e301ba297c5c587cd2c16306c0708b9086ff1abc68a41e583ca00bc02e80d700b60bd401b803b01a20364b6794db06fe52c41e287d3265e07241dd437f83ca017401780d7262a01740f2802f0136035c27b8b3f219200bc1bf828305c6591a59fc78f0dde31821ddcc610776150428494f109e9079659f81e48d732afc141951e83cb017406e85ef2bba48ac0f2802f00ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126c5c94999850a2662630c1c52fa52666148899897f355fcac28d392d7610ea573c09900292ab63ab87610d8a3d5a52bc23d0592430a4ccc999051e3d9ca6c82e306c60be46d78feb240e18541908a5914ae2b9c5fc855a94af36bc4d480e318c22ab452b96751f6d2ab621e8abf1559318621e8aa90f7e3edc53349999fd63d9c17c828f14b22662573cb6f15ce1d943868c60933336bc071843d0c2a2afc1908998955359fc1b782c105662aa26bcc49d228d2fe6ac28cb71af22fe27f5d2d71ecd2af67f580b12b4d26664cc89a915794b5e071959329b2481c0c09688957b2ab455e52cda7d202bc57f4a4d886a10cc05c971e92e74db4aeb85a117f1212647383111091253652689730586253284fc261213d497e9f49793126e497c1544bb99f6e2ee2928d36125fe1aa27b3c2fb05c60be4501828f1ecd48b64c5888e9ecf1194916925d1ecd2c768a7901f2296450488e85a9163a0f32926d4e30a5d492615c91d2a45b119492e9144911f223c8a58f3521ce450403185ab13c5489e77f8f371e6230147a15201840207e40ed51e7ab0a094207fc2ab126e0aa43cf8799016603fcb69510381664a325abd50d28612c5eae1827b0815291e5238b57162e0d241b98a4695f301944f14aad93321efc57c8aaca1935754126973d007a10ea55ecb51157a50a4533475386c607fc3a9508d945a14d44d64cd98b623362041c083063d194e3298176a11302d4aa85047825e60927f6c7912a513f9e08186d48f0b1e3c3c24fb1aa0a0d1a7afd72f2b911bae1ef86ea9eaf2f5c9b04de39872378a6c9cb9d1b26572c28486a09eab157cacd817b1bbd07160e781c502c5194e5eb86529def1c2cb2f972c962b17bc9db978524163c7a56fc5c70e15135ebe5850709ae30a2521ca43162a0dcc56f4b6f875a2dba54cc0c715313ba64f48a2d06ea26b2733d2ff0ee936de3ba87991b6d394e39696009c9742340da8fec99b3018cc284c298bf24db245ac8b52a2530469269227093248d25abd69916ad3026928922d093a49225fdc7b7009e5b12598cbcf16b60dc45984b6d93de013c4bb4a8396da2a0c1ba8c0897cf4b5c3944a93ab865acc1b283630d4657da544ccd920b519ae10e86370cd519a62f0866894971784979452b9496570c6088a930a562a2251bc73306c64d3c51b4bbd8212503a5aac6c30eae17349b047a38f2e1e7c3d18c0c93ff18145fd47a5867200ba3bdc9ff1a151a66527934c8c0f09140a2860726dd187611e82c903a60724473861c8c83183497d461d83a607243bd4469a872187222cc24f17ae1cbc11e82c9049e09348438bd7001e00445f3438388b260d2187d66d274e422424e906a85bb332408f41539852054c18793871e320b7461487c902a60cf406e85e50cf219c431586270dbe527c72989331d7205dc27284eb08d10b7678c8e531852054c2f28a0f09ca13ac16e817502d6048c7e4864112660e0a320c2ff052a0bb43cc86410c8a5b2c6a8869909190e0e16e81531852048c72984e5061e03743578fc905fe0a542f28a0f26be1c2427587c90caa2ef492d95630706523a16ec1530d5e054c54087a525460db41878c2909da13ac2f28a0f067a0e6c16e855f1c951e9661487a502a62a0427584e50bca283c19e8b5525460b72729cf191852054c2f28a0f051a139427580dd067a0c3c14189cb0d5e0b745aa816b02ea24cc9d54b5596aa0c12722d2e1088136ae7298aa59cce2a947f34c63aef218ac3e180dd18c5364e100820d2b95349661c8a0098c75f6c22e4c2982a630a4631830f2bc63492631cc63284134966148f1888db11b41988323148534562fb85f522051e9618781528d5f1e943574c299a2a054c0918fc91b5630a268ac15318ea054c54092a318530c3c68a4a1181e228425e0c2332e952dde010801b1e092b2697f8772806700b40b18033016a005251ecd930192032c7754a318f865c0c342498b9f6245140638f348d5f0e6435747a5825a11621c1c383147a5b4415a8a308ea709ec1b18201305d1abe096983488b3026418cd27126dd059603c87a482a71abc3e7815308b21d4c31381651b8a1b7c18c84530ce60f1486783ad078215c4505431982a6059435787cf178105963a981530c4e116435787cf02ca114c33983c512360eb47178319078234920b2c15308b21abc3e783c51d6a0594b19891a93130fb4845800f0345261e1f383e90b3e55623d5c4e107d11d4e0a9937702a6545435783c508b21f3c48d831905ae2a2a22ccf1902a71abc1e2845915921abc3a98153078a11643138ab72ee2433a3a9c4590d5e0f14aee4469983e264c4c3896912be2624234898a88b3054c33c80dd1c9e0a440a9c6af0f9e1eac0a985e5141e138427387090ea62ddc33a8585219e0eb4bb8852508365e643078c6915d62b949d78135102211625bbc7530d5e054c3d587cf0d0a4e64bbe90ce95930eb4867475382a61abc27384e10bca283c3d587cf0caa2ddc22986750b0a1d4c4998f551ebe2b243828c1f2dce4c547ab948f24ca17d4a208ee88ea70a0c4e580dd0caa2abc7aa8ac9227e128c3a94b778f56054cbaf80dd28892d565758b9482a71eac0a985d901ba13d4af889ed2f0a2d245c78c2915dd1dbe267876e8ea7391494d875294e71b3c96641538d5e5e4424a87ab0f9e19540a981330a9e) (ReplayFast.packedGroup 6 0x542252dc363040207fc94b8a5b149a011a735c19324d239ac6494a77840e0434844462da29245f48bd9125307643ba156c62d055921268bf855922950c7e9398849063d087ebc3821f14ed4d06ae98515210d4cde7918f351e8660ec798530ba226018c7f24f1d803e3b824a3c94704ce096c78e46b18d6253b2979c5552b36566426694a898af128c24b91769343315c4d052d38936472a5fac5630ace15a45fa51ad8f3e4a32858c62b04912ea65eb825495e70d8c13d92d29567093cb9e93351751270615f82b51b9a2aca316c62d138129768588f4904c246b23fcc7f915e5175e0bb85d7183d11fe745855b08fe2972973c12104214b8677b914ea5b345c424e917ca5af1b7c87e4c118a922592067d5c306c60804067452b8ff214aa604cc1118114b3e03d8af4a4a34b64ac050478aa6411a48ac07d1229482606e920897970cec5e5524d959a00ba375c64d0dd549262a493d4a45b0ea497351e783065f52767c22f2bd918ce03b954e8afb15f476746318c6218cc46e4d799af245027e9c3bf28860ef2475cb95061e097c7ff462d9dea099c31688eb1fa5277e7d79137227e277c89751d1a8fe078275ec1290029269e4d38ebca2ab44d4a1f9152927749948e842b1845a2a6a06bc0d70561087e10f893aa28f1f142a1980893ff27fc9ff8b5ca1bf499c935930b03c143262d086e92c99430e0598ab5a69e4a32541d137225a439489993412235084611e82c904211e8e3c787a294374e54ba28936933f286c55a44b39296013c4cf445989661162295c52b15053f1e94384350c9a0fb27ccc2611fed235e13a8733269e0b8c46b4f83a4de49648644a4d8e66296c12585a4886f10dcaea8a4c9ecf422462392869e4345bc3a79168934f269ca234f0ba2e240ac250917c92e7575c0cb89729def44ac8bb90f32682459274dcfed2d7509265aa82489c975b2c21d42af85560abc14592009c5b422421c4db7893e454a6c0d159205a4604ab8912697734224be28434887f2e2c5c68b8f169210fc5c14b55830600ba58ac76116a929a69978fc694b350b413a9450947b06d4b3f4a379b020942519ce612b8d02debab80b701760fa24f0c0c51e15251e7c1825921bd12c62588d0e927b251c15b893c931728f44c54249aa0e09224d3c1b903763e624ccc0d329c1223e3ab87610cdd0a9e100843a84930a9c58d82a7071a092240cc4a922a518b60db81bb20b9180e05982a88af708ac54d452d84b6099c79042ad90323bd47db82671c950926153824905223f1a124c2a7067e0bec153834105f20924abf9585054e0cdc148828505c60ab4900947b049e2c52156c4f9196e18b492e8465055a1e3c29684bf249a2782296c4f909ee18b43018cb72afe561474284ab03fe080426c947b0b9e2c52156c60307520f0c30081f51d0a3a6a124c2a7075218a43e383c303ee092438b84f709f21e8c5aa94f884930a9c3e383c303f207dc31483a92c9e0cdc27b84f90f460be414282e304920ab49f98db6855b18a42668ef7097d092631484f70f4649bc15693f31cce0924905933686df297c5c2852d17110a9e17d828f05220a9a167c58510210a9e1538999059e08cc52880df01c6536405680ab0af62afc17c858523a50a9e1b782a7059e0d0c19c82b909af4edc90590a688b317e426b436f85220a9c4cc82cf047a0b241198339049e5cf4ac285d30f8a1c2cba68458854f0a441538e2d13320a1417c82e30c5a0aa41558a3724023fb42c2836e854f0b3c19c82a72b0a55fc129803d28f50a9e4cc82cf23660d0c19084e9050a0be49f489a708be0a9c5d042cf851e0bec14882cf1332185451980bf14a2536455f828505f218b46d7945f148e223a519ca3305720b3cabf8999050a0be4171862d252e296452381a5045a3a0486096ab244e124493e8b6c94b35e1479a4a33859e28cc716862c94670bec51982cf13322964148823701be02b48f34a59852228cc15c8a59034a0be41719785244d296651982b9047a0b2416789990c2a56141278313061a0a1431692970c02291c2c5922c94670bec11e82c9059e266451987cb0e1a4b3a519c9990522294417c82cf050a18541a3830d048a296c51981e3148e46cc5dc4a51846e5202519c5850b124c4c54d91b3148e48b24d1d15522ba12648ab466b942a0272167c39b13321f143359417059e268c51996e305220be49244a339332150c3b4854d157e2e1451986f309c20cec17c927d09161a2c9db952294670d1c9b884f49347505c989836f0ca75a54a2d436fa3661854148828513450b3e4cc866b282e1f143148aad14662afc16796e30eea1cbc5a49785164a297c1b78f34859f575411e82c9282e1f142c4875b08b20b3c7178201187210d43294a33847a0b24556866b13321f1498991b3054e163c73381f9048e092414282ac854f08f41648aad282e1f142a185890eb62f5c9b096d5054e360412942a797ae18a430a8e2f061a3e8c1539251054a04240d1807313475a5c916466b93321854190843d0b0a29647b38abf05220be40f18fb7134628cc528866b14d13d9ea5c97e108bd29662c68585087a1f1430a8aad1cce1dd42ea872d1ece139c19d8a59157e2b0c17c8ba094b33fac22f8a59051652027f5d3e92b5249627b3c5850f8a2ab47338347048e2afc14882f91eaf078c8e94b93ae1a)) (q (ReplayFast.packedGroup 6 0x354272807d078e1c2438c82eb2cb62fda03ec0dd02be13b422d81ab02de08bc653812501aa03640bc834509ca1bcc0aa8c210d42155ca7383c10e0e1c4430083010d820a54623807c8c031c443838601261e494432687570f150f064088ab10c46455c8bc917d205645c42d58b2886ff0b241d782571562332c2548e12867b35b45888da68357261449980dd02be13b422d822f01be06ac14193e8835703740af84ed08b602c4117898501be025cb9481ab02d60cf406e815f09da261421e8345045e037c04b972906060bfc1488d3b1aa62afc34c433d9ad60f1cc32415f930a049411780dd1b3a0eb40a283c100a605e406c80d5199e0cf4bbb84e308aa1614610837f0d42413c4d785ef24161df41ad8257163e2044767815f06020e8414a4b1f979a0cc45ad49af8bde482c55f835bae1e2e1219ec3c101aa36740a283ad130a049411784ef067a4ad46108b7d06b6173a1e0cd9d01ba10f44c28de52eee11541e089af045e520404b9317048a2c7a6f2c985045e3674ba5812509de0bb495a4d9d887a2614092822f01ba37940b7817901aa3674bbb84e308aa1614af189af075e3d74610929b0d42413a4d7cabf135d413e2f7920b23ca475482784fd23c136764c294f51bca014c0b780d501ba116c8e7824d024a17bc4c292211842482c55f8d9ca44317bc2ab94e72bc6498a8e7c3af27d252e461095a91f05379606e85ef130a049411789331bca5ddc27185852bc63c64373836f239e0a44146945d238a543c52351cfa902536484350d184d244ba6f2c98501ba10f4117845b01be0a0ca7a93e91bc937264c28dc89f3302b498b4de58bde578c55f938a8e4737943918c8895e310845784bf788762bc603f91cf19c926be5c78ab924162d245c68a5f0c6e0cc49b0446b88d62bc41918b4c930b0d0c4c24361a05a3e6477f407d80fa33943078360930b0bec06e824902e24f544c280dd0bde05ec0c18125045e434414682832442138c997934d01ce37b4a4680ad157e2fdc4d78d2127ff291c9a54bf797ee5adc3e29315050d4d36910812501ba05eca075221867e4344146812502e24f544c280dd0bde05ec190822f269a329c7e787cd27fe48829a6c7950f3a1dcc55f934ca44345ac8409245244212a455850d182f6060c092822f01ba037cb3480e32b4e43429ffcabf27fd4f5606e817b03060494a4a93d5281f161486853fb97422e129eac33f0306436ca6c8283292a037422d93e9087a0a340bd832127aa503c17193faa81f037455f53fb8bde4ffc8789181224e45648bf902d095260ea9eacabf0bde4ffc8a553bd8bee2ef286dc0dd049143462f7920b213a2e12800d70d08d53b3e80090db093e43422e9c22f0ba602bca8688b12a4a5aa4a2845d3aa4e014c6108ecf04a649bc2d085d3277a1362767d527024a08bc95a8b7d02063b3cc1853bd824a08bc61095f2a7174ffc89d4b7d96fa4ad299bc0dd0bdd38a63ab87611c514bf63b1875919c9202eac4880aa09b4734bfc904ca56f01fc20452ad847a0b24ba593830ad947b638985eea39f145c205433dabe20cf427751ad8e5a4fea51ec7a309b104960928a3d00a608bc097809b16df0e6454d40b7816e3faa51ec12501365102497d38b0765135e18d91ad28a1090655f84d6824b090451e805316de025c09291cf24e213ac27484df286e1bf404291ed040632c449751ed81b20344029822f01ba058c61084472a6610fa8e7c183147945ce99b8f40a1db2cf485fd0bf246a16b491950bf8b4e16a491b4a3d8482025c9de824105062dbc06e8249147a08bc27480e701621f3497e82fb067e125455f82e321d928f6120828309d2037422d843d02f613ac0aa93e905f60cfc1908abf05c628f260ad29727a9302e3ca9498977b16b431092b7255d111e69984470b3e55023f6cc1500361fb24cccbbd13312dbe1468240947b17bc9ff8d808fab0b54a284241848251148f684eb016213a43ea492f981612b408647d58dfa037421f4241a3da511411780dd09be13a4a18817902de0904072892f075a308451e87d5288e0c1251ecb6f0ab524be11780e5048250c427484df01ba24bc3eac6cf08b656146998bf88e4735b451e8cca848350c40b791ed288a08bc14a8241075a30841ad92ad04f2503a120d1ed052a08bc072944529ea037427594310bde014caf0816f02f213a40aa892f095a1b1c36782ef0faa09042be929305ea5b2c391841d217d0906a9395250482308413c873a925f47b4a2294f501ba13aca18816f02f2137c0aa8305125e473a391d02d22b23ee48bf91730e46452a948d2910609473e2f7920b2bc6473a8f6c4e923d9514618b831b0ba64f628f6d44529ea51048f6822f28a205bc1d68ca701ba13ac21f5451a88a53d4a2091ed02de2614029824d01ba13ac55f85ef09ad47b62748e6f03fe0374a6c84eb0bde080c1008c2108b649341cd82810a5e156c9f4920b157e45e28e7d1cf23da4784b93904ea88f24bc25f544583065102424d20b1091510e2d887e2a87f0424a1f544189d208bc06fc0dd01be038aa1fc07f0a2657baa07d39730ae4b2a1adc3ad143a040c1ad42e18e860b840ef819106720b7a1adc07d06b54ffe5d887bf0fa5037eb3b80dea7ab1ccc2d24bb1976217845d75361842e4fda9a6c3ab1aea0bd46ce492f9a1a4c341178481125e) (q (ReplayFast.packedGroup 6 0x108c6f189ff0df22fdc28987a32bd508fe17982f90b0a51bc1568a5e819f020c19f82f9049218ac21e8321019e1174a5c82f3050a0b8c11f946f055a0abc4a389c112a10abe22b934a847f1174a5c817103020554313862b1bc63d5424a84ab047e0694557862326960d8477b81190e1e21d49138d812fda427a11fd4b918462abc9ff40cf81060cfc17c82490ce613a42c2946f05e60a1415584d912b21482041c2f9049219ec3398627010608fc31582af06761c3470580cf08ba3e0c57882f3050a0b8c9f48b17210e2acc11d850b28dd033e17c82490ce60abc19d86f3010619ec313823f0c5616342c284e709c251bc179828505c6474c06788d7055a298c84e8267148e5192067c959061a033c167430d956625649a082ce855f0be41248083061a19ec3398627047e18ac1a38fa306220abc27b962306d61a7ca75873b04965a9400a430d850a173a157c08305f2092433d86730c4e08fc1a3830d0b0a51bc179828507422abc8e9423f866e0e341a0946b163649bc27c84f703f2117421d8c0d29de3fac9b9840a81070be412486270ce619ec3158321088e020c1cc82af28de016c29185852a36120419d8e0b050a0b8c11f84f108fe155211fd7670de6304439d868b2ece2abc9a59523047e1ce2240c347090e3e8c7178bdf2be9020e17c84470492189c339867b0c561954190848901060cec3868e0b05e60a1417182ab0bae117411d848109e21fe437594eb0bf220444ac90008903189c339867b0c5612fc74584dd019e53ac505873b084e0f8c24085151a21175e33982ab09ce0ab453184d9955e1342041c6270ce619ec1a3828505c64dc404184f689130c842c2951b0abe156ca5c8495090e1bcc3868e0b25be307c2d982f3155e188c555914b11824502243c34709ee3e8c23fc6eb183d111e12486270ce619ec315834128da2c6c27c845d09ee0b8c3d186eb08fe53aa1d0d1eb048e4faca7582010741020e1558b1b08a60d1c3918e2f0bae4c9c04143c3a4de3e0c3b784d8874317e40a440ab8156026c1cc8dae862742fc91b921b20da467c88985ff112502ae17980dd062629a418982f301560b8c06e8abf10910c4e17980dd01b6025c1898b1b0786116c3c7878d0f220b8c1418365088e49d47e783a1083e0f7c1f086130b4a50dc08486c8874303744cc84d88627025c06d80d305e602ac02980dd068e4fc47e782e305060c4c73085cf29e2296c1e981a308f214243ca431380a613dc141830708aa1c8c52d805301ba13d424a86b9157e291c58e91410042407a055c053015e53741a380ab05c64b34a6c8aff297219441d090b70292121c24480b6815702bc06d82832a3e500c189879901551e5655f93fa8e47575451940ab81564d3a364c78f152d1ae62a68778835708a40f0812703551ace3e28ac88d534dac218855a8ba7454c8b1916f204e45b42fa8bbc8a5708dc058845501cd135e26d96b289a316145d04485a65e13e2223c05309ed10fe2688e6488371d3c65f9182878345ec3a6917c86bb106c1ae8176845f161403ed3630aad014e03e812d00a6080c03e822f0136377a117c39900f9057e251907e812b17bc1e397310d921b7c385405380fa057c04a815f02f2057c029822f16de01f20afc15f00fa026c071415f82be026c03e41c5ac721ae20d5d50d0389057e0af81aa84831e443cc8772835701f406e946729b22af20afc07d024201f404d8b56828f0804b4f97a0824b480cb4041038e5e03963e2877281a317341f640ad8582294a055c30d048a1214354407d824a03744c2807d01560ea41018795041a1e9c3ce8209015a014c0bc8cb5010a025c6588291051a0a0ca46810d01a2139427680e50f9a3f1c4aa82cd083a36543bb852b1ae903961648dfb04ae362a068c3af0752034455f8d6c81a30eb41d495e2815b08349e040ab80fa26141178103015602bc99680e7291a1acc1418f5c8157040c27684e500fa0374056805302de02ac0688ccf088e03943e687fb2a65039605680ab01a2025c0bc8053020601f44c2822f07821c4c14693a1291902ae0818345015a05e40b7805309da01f44c2822f02aa037473780e5194e02ac3e683c10e2652340758abf22a6409c94c916e815b01f44c2822f01c6039c04b80ac820701f44c2822f028e02bc99680e7291a05bc0818283015e039c26b8f5c828f037403e8985045e051c0af816f01a210fcbbb81ab0bde5494120443f828e057c068817902de014c4c2807d01ba17bc092822f09de174c146948d2bc23084a88857d07a6155ca738b49170a2aa4b8640ad815a58ea0d5d451020652320afc147012e01f44c2822f1f32039a0a3c07d130a04941178dc902de05e40a385732eee52340af843f0355057e06e87d502bd10fe11787d4828f037403e8985024a08bc27781471cde329ca7a843e87830dfc5e5952486ff3b0c86c916b04be42820d5c0dd0bde038c05f9525170a2afcaf1912f227640747d7909b0b56503483787d3095206b437f8ac082bf17bca9295e31d8503568b38db7170901f64c2812502aa03740af86f309ca0d140d5817901b201f41d980d50e260dfc6b68da71982188c2d889c3165235a45758d8e81ab0b241d7933d06021c8c12b922480fb03740af84ed08b606ac06a816f09ca01f461080b680fb03740af84ed08b606ac0b7822f194e) (ReplayFast.packedGroup 6 0x3f140b682fd060a0a0489590fb234216bc95e88ef2f464a1461f90b490b7216c0b691892256014c017886290b705b48c4912b10b6231612b90b490b70a340b6918922560c146f0886302d24e0207fc85b01fd2306131912a81ff0a140b6828f22560c14460924d005e014c15c97a301fd2306895816d10c64622449c6df1235216e142816d23120374ba8912b10b6218e1318f5090b70a9cbd18603155d212628295a882db2d547a8816d237244ac38f939b04b242d2234c5af08d105b68958b5504ce3d4202ac1d31a5205b402a417d82fa4b72419c7a5049920ae92286550cbe092492347fb80fe335a296c52d1f0d1fe647397888fab1c941b993de8f4f1c4c25b845d0da10deea9e834b1066216c1bd46dd87964c2478e46019926004c3a445d38196263a2bdc5af0cba412a2a8c065274a51cca31431da75e49ac18e41cf839e154c2a841cf873e09f4b4e8059039d154602c827d039f325c0e7427d852218ac124827d304a0c0c17681330aa1121e3e0935d213109f60d8862b00b2092431485531d1e1d9474f42098f8619fa0e7c1b109f104862e49706812b0484a2b4059812a0a4402c91ed039d07ee3c796a0839f02541cf8241013601640e781fb26560ae4bad82aa83f702541cf877903aa4bb404d805903621cf41e3846524ba4bc42e941cf8506025604a839f0aa6259204ac059073e073c0f1820303f60b9c04a8209048217bc3e0975b1aae1e5c397805d054e5dd45068df883f70e7c0e7805b240201640fd822726de4e34a74871f305e17a20fdc05924da07ea101c20315f907ee1cf81cf00b609f402c81b1090e5acc0fd85e90b8e5c420fdc39f04fa121cb59805b2402078c02c81b12eb6011c54d81fb012a355c3cb9708890f01641cf8487272a172c3658dff21620c12243c39f03c6016c9008059008e15ec54d81fb04120c142438fb10bd1121e38f830484131d8c3ac86cb0cdd073e02c839f03621cf418182f9024e0bb409683970aa2073c10482412eb617ac6b585ef078e30ec2e48a3b09e2121ca6d80df219e52ec15c89de841304b402c81b10bd635ac2f7926d012a1b8451d82092e1115461cb839f03624bac933926b1fda18543148285251a4b2c017946708ca0ae492e91691586454c251916e88bb1d8c3ac85711ab102ee2e3970680b303740d8805908ba18ac1cf8a3080b31544a3680dd0362180429186dd040207e410680bb01722c4c02c815306422abc0df47299eee096486946dd873e154432286010d7e18ac3e18fcb0bda5e442e4843b189e4bc414a46bf8c5659ca319c6f109165222300c6450c561f0c7e5839f0eee609497f86330b92350c21d4551860618ac1cf930529420be409684fd81ba4e6c25ac05d02a50bf60bc802e83631f1417e8601036212d438986bf151506c617e855125d6505c30086dd30320bf40d8858d0f8a15447e5839f28da1d74b1e81df032251e406e82fb2d3a0bbc18d87292bc62abc89991372e1613f489c46dd8c02505c17e81b10b1a1f142a8839f278e077c3bc8a0f17fa172c0c886dc8c0306c42a89825282e180417e81b10b1a1f142a88fcb073e579c0ef87770c660804a3f843b07c64bfa25ac2fd09691806a0b845f0aa206c4c03436981b215aa17ec39d282e15440d882fd272618ac22f42fd8f4e06c4a0b858d0f8a1544c0c839d2c7a077c1008203216218a4a3f82fd06d22c54361933886d318041b496f708750da6022842507c20da42b88e2885fb3a6c17e47a78362505c2c685510c0a49a4c2441b1a82e06c43ea860524d216342a8839f052207823d1c8c5079d12d62a892ea87cb268c62b92d885fb399c1f1843a83631e9c1cf961f282e16342a8812d2c2204cc25a82fd24d647443ea862907ca06c455680450f0a5b0a1f2c03b147a13d20d8c6290c560e7c2a894170b1a078410191d10f8a437c27a814f0f460f9422f8e672fae06c23eac55106064baa17ec39f282e16342a89611026604b43d382fd0136070c04c8a57002a0a44605839302a613d40a7845e8f4f0bf41cf94170b1a1f142a884ed0f4e1b2cb3d8a170eea399c99985c9005e0a4486f42fd8aa20bf485892ea8f4f1c1c3c240fb81f63f3a3cacd3b0ee112d63e28551095e12d45f3476780ca0fca3aed3072e66077239cc7d1278d1c8e7a78f450e9a3d42375d0890dd650ea38dd3f11f9d1bae3cf875d087518963e187570c4a19c46768d588d930b9cb9d44758cba11a2001c68f0016000c24e8475079d1ae68df91c1238657ec8de469f80a65fa234bc4532549188e38f939a88b73d6c22d46138d2203c451345ff85820cbc1dc45d788a64b02290c21d0dae0ccc7414515805e038a26cc053005e039a139c5f704e50fce00f83f328c512264318ed485cf014c0174225844a5ba45b04225844a0b9a243c6e3197512063c89624872b0e54679445781ba586a223c00f088700bc029805887431c6c1b5c67d0bdd0d862c28f5b2b4d0c463898696861b20ac3bd42af971a25d42218b8281070a4404182f905f60bcc17182ad198232046ba81b5125d0ab61d783a9155d020e041867904910a9e0088058817b00d405e4083a8360bec041423f962e0a9c1b140838522020a0c0d259087608040fc820716b21d9a067c4bf2e0d020e17c82490cf619cc313808306720d0c0c08171019e49bc11f845d1f06)))) (q (q (ReplayFast.packedGroup 6 0x18ac5c682c104462d241628a5f042e18ac5c687bd0c2a0edc4338901072e121c333863505122e0a243c39b0bb2088c3158629225a482c2439386851310f43158b8d0c5218bc31b865915720ebc4e393e91a0a0a248a54397842e5014a1487830c5e18d455c945b17062c949f4826b17a10b161118b490c562e340d881cf073e014c4ba846524ba0b148a242398446194cb4b4223939a0e34111862b178651ac3e88b9103f208e41cb843d0882191421c97830d0d0e5ea35823917161ec468e8bc306422e2c4f695f915de5e149eb4223939a25d41c68615171a09249988b8b24ba119411187bb142a0e5c042828b100a3f4c55c43978a464cc45c589d9144a297c1cb947d0a4f2e442938b88944b148c9988b8b0a6614d4a6a8b8517222e243e393650e5a07d49508774942b4cc45c587bb04465e9c46888d5121e2404a648ab928a60e3cbd58b2514be590c5c849d983c6269e4d38a5e939b0e3406e82490df9272679f80c722d5145602985148f6727243de87b317d527265b187af16cd271ea5c85d5295526d696485050b4635ec2488d6107a5174e33085d29363107c1b049ad8b5e30ba4b1d03112c63c5412c826704c64014849862320a1267603b97fd127a49c4694497f9a8a110a4b1c02f159a40c40178053155e00bc02997a3054e258a4b5caaf12c73f248d9495b85ce1a7c02e494d883e55e24a4c6050a0a3884b6680130e921d9433d8cb6927f00acaaa95368f6f19e43db447f88fe30322f3d48b0bce2b7cac2493d80ae553401a80371a51010611e82c92a9600f40208d28927708049348fc68f6f03748b4893b0e3e1eda49dc0dd22d224ec3dbd39b0f6e435a49dcea50c4e5e6449d828f0ce219dc9fc828505fa27dc0a9493b8ce23a9433b86272f3217e49208ab723561c4c92186f3060e244c90f47b784ae09648ec941b1ef919ae14782851fa518b634d843e888b081c18d8ede883749d451e43c192fe106c1e042f585ea24ec8f442f585ea477c24e91cc85eb499424c91ca82d305a4141828d05f20bb4222866b23660bd4146828305f20bb4222893f127a296c335802f225a3ccc4a48bfa85eb0a3414182f905da111449f893d14b619ac017830302d20a4417a91b30c5a25243db8bfb065e3cc4791834b1645252614682910606296c17c82ed088a24f4b2081fb1a6e12e4b32462d927a18b40178a15026a5f4c5728bcb272a28ea316d14f229a16b488e869121ce125435d890d11e6281a17ac28d05060be41768445127e24f452d866b060605a414882f50dca34dcb32862d057235c4b2d98268c5b1cf425c862c85eb1cf4146828305f20bb4222893f127a296c335802f02d22c344a4895b129a0bd45fd8f3e92b705a417c82ed088a2524146828314b619ac0178291024a28eca6582b892934e545848c3a927f4a5c5268bee927b026452b8df28cd729a41de859f03ee4b2a222c2ed05f2296c017830302d20a0c148828d010a19ac1c7932f2c9e2efcb238fd3077a0efc0fa878d127a11144ad8949066a0cac4ce89c9127e271c4b589b09293258c4da8949145226b4512896b8a6a03324b1c32912c6290c9df495b92b63ac4516495b866a0cac4e64445a25a44fc89e8bf10e9a27645a2896b15c22d0c2228b46927b257449e85032ffe5af46ad493d92b60cd449e832b05862722335c169236619aa4f5d1970e96464a335c29106060a341418a5b05f20bb453789eb2c8212e433549eb805e298c4f5912d1e6644fc872913d223660ec24a813501fa34845fd4a63805e298c5798c1506ca00443a98d3b12364f2451d4a638c5a5ffcb5e92e114c62a0c25c83fc94c7298c3a68d788c5b18b424a866a8c5b00bc8b9862d197e2fec8a64a6f85da0be452d830302d20a0c148828d03aa5d9c97591b314de433c2814a6f93d62fc459d4a69877e3f4c176878f2c99298e8ba849d22b5296e519812d125d28ee79a912d0dcf09a48a5416985f21b9c519816902a64b9c49746e78dce0be40178a5702a51b9e17c82ed05060a4418186e726ee5ff43e4802f2e3235440a989f7147635c49d846e7805e0a3417c82ed05060a4404e8dad2ffa552c038807302a64fac5e1824d283a5c7c4d792b52dbe362434087cf2bba00bc74294a90a5e1b9a529ca3302d128ee9bd8d3694670be417e89328ba301dc7f445038ba247248e1874b238d063e0c78502897b007c25e488f83723aa2312c625111d28c60bc937900ae13e409a8037006a08b44114a27895631ea50fd63f0d364e620d5cdaf29b2564c0d54a17815e13624ffc7cf27b90e1e1138387271a49c24efd229246e128483649d78b621aea4e7c063003a03c40da897b2ad9248e4919356938327041978335164127064eb8331139d26be16b90c88c1f1d341bd420b8c1e57341058c1f06ba4b2a4d1d1c504ca098c7b449998d1e2f724c2c7b906620afc50f49658d961f0453749518f821b2c3159683176a528434046df92ea293c4c541fd8cee07f427f86df0bd9251e21c8440925f014c0ba816b2755239e124829491af172c6559394918b12bc9b648c18bde218e9cd81528f4b1e949ba485b82f25c620b6c039088503fe0b680ff1ea223048c440ff805e05e407f816d23120c1442d91b905ce0a041c6912b005e0ae450d93ad27ca231242dc16d2312099489540ff81ba195407f91bb10b6) (q (ReplayFast.packedGroup 6 0xbec05d82f900060b8c30a877912c61d342d68283018603dc0848ba10e29042615b82c105862b2c5b394dd132503de8049039203617dc0378a07056e3eec13840c392c61d3430a877917d603744c980c3206a402481c901b056a2aea061c9630e9a164c47a88fd0b5a1a4435d8495041d02ee17d82f912c6000c3a6861505e601dc07b82830176030c3bc818f174204243308beb01ba02746a193eb02bf0374a368aae8213057c83240c381ee02ec084850509b2030c179828305f60be44b180030e9a16b430a80770a0a366496485a309220044ab99275260e167c2f88dd112c61a44128809b0af610b4308900720423fdc811834b0b861672308c6110aaa08344ae4611a60a4cac15c457b9a520ab466044d9a60e01dc04e8557016208dc26c410985c60bcc14180771ba20d9405d80c301ee0bec17c896300061d3408485f730760d2c93e86150af641f43308b3b260a2cda2bdc9630b5a42145d38661186a20f2084c9630e9a18548069013202a12745e7857b260a355c3b986112032286c3e38ab081770bec17c896301861a44179828301ee0fc4001874d0b5a0c841078523017660ec35d8cbd121203a445189b5202a2e9c5b58e972a5a13eca11930725e222f420f85f1108e403c46e85c329bd02ee17c82fb05e6000c07b82830186083c4b18813093a02ec65e89b5202902ee17d82f912c6204c24e807705e6000c07b82830186083c6e894b30d221d342d685f7069602ec96485050b464c1c6bd95730922167420f92751ac204240b182c90b86337a05dc2fb05f2258c001874d0b5a40a41678cef1362382c83980bb061e16e432f92c4817702ecadd481385f20bec179800301ee0a0c061820f12c616b41d9900d0bee0d2c4d889b520c2419c09e85b30b7256ec187420f92c61d3430a8779031e20445498813041e4032409c4a3202e083e1a58b3a831f1d345e740c381ee0bec17c896300061d3430a82f305c640d40c7881301861de45e740c385f20bec17180f7206a0bcc4b180030e9a063c409901b29660a0c80485f7198e01dc6e880c3136a40f2061c2e305f2331c17d896300061d342d6868f2ce2030c48486550cbe237482085b32156083cba285a49027331c4b188bb094626d481f418f8506402481a807712c616b450388ef11ea1f6447e818f1176128c81f92c90a0a0b342cf8609260e40dc716840f295600446eb82511ff1063e4b18615031e2f3c35b904104821bcc40985ee831f40d42bd903a81ef125400182fb05f2258c1718283031e18444d6983b01ee32f480c86550cc242ac46b9012935b0be417182fb12c6000c24a8283031e18443a69009208217dc4d697a511de23d43ec88fd0d6e1bcc17c82e32f062d5481b85ed1e0200acab549ad998e195433090ab2076235e97894b329de083c2f7418f85c60a0c24a800305f60be44b1818f0c231c5480d418f85c60a0c24a82fb05f2258c001865f01ee40242fb97a511ee21dc5aa8f01124e40d207bc4950e9a16b4060c6910d76501c486400385f20bcc5aa800301824172061c5ad16f21aea060cf0504ce407a001c00305e60be4060905516aa0bec4b182e320661a44141901f201617dc8298b77306e416c07a80c320ad03d63308468818701dc6e88cd32966083c2f683a109fd030617c82f320a60bcc17c8b5516ee000c78280c10506402c037901f0bea5ab4234886f0caa4a1413882970532235c7fd40c1a03e00c6133905c80072d5417c82f320a60bcc17c8f930006402c2fb8f05002e0bec4b182e320661a442d6901f018a099cab389ad01824172001c2f305f23e4c78290530062407c00b82fb05f2258c17982e320661a442d680c504ce417400190550bea568451f80c18fea1954bdc88dc800703143488017306e416c13585ad07e21844040818f1c42416400189e280630bcc17c8f931e0a005c17d896305c640cc3488cd119aa16b4c1b86dd10de21e407487ff05a2002c07a803101ee518c06080c3284d276635d93b9124d16762ce8e4711fa03acc0889d6854318dc15049058f6a589a3d7cf33225e44c489d8d651cb91c56c1d900683b316140ec87148cdb0044221402780c616bcc2885f7035a069c00b92bb08d24c244f187af10de03049428e3f0c6e19b448281f301da009c4bd49cd80f64224204413587ba166449a40fb81f604d24e3c0f10d22533a4a0c5530a965aca3b6c0f10d2249da38dc585095608bc2ab855f0f8e1c74284871a8e2b1db438a40fd81fa157c2ab84f92b2e1f043af982a81fb12dc38a87630eb2565c0bb40fb81fa03ec6d6491580a6321a393ca1727b1063e393818e800716c400148338b5e4afa2ffc21d0bfd18a63e286288d2f1f3c34b409582820252411c03910650a961528a34900b02d4bb4419983323482083c1071229094e12985a1156a09323b7c1cd1466208a0ced5270339199e9728aa68cb31dbc92d465384524a5231ac05315ed10ce94b8b1683db17240f6420d88a619143e7843308725cd410680b50bf2324c25584cf2ae518a639696b08357026c0d544d787365172243c645080b037422043b788164b3c202439789ae4c32162c213042a085c4a04289abba3b1c86742398c56088c5a490b105120b1402c975b2d2e08e45229496858b18a43158223169242c46718b8d05822e3c90585ef066244ea144c2231692) (ReplayFast.packedGroup 6 0x1846133911c8c1f06dc0dc85c51f9a3f5c7ea92051f7d1806079880a8bbb1a449ed45c5803a00640108eec88d713e419f83392b5611aa2cecdab036a08aeb07905e83b708ac0ed45939052247cb0145598b5a16c48fe4513a42e44243078fd8890f3f740da91f4883b25c47e4895888231d342d68e9486cb06442898c0f24d10ac6084859b17790aae0da801d01e21a441a595bd023908fe2d880f10d22521a05dcaaf254646ca041c0bb21b6020a05dc2910a2a0a1405d800305e60b8c17d82f9047e0aac0d2941b1e923dc47bf8f651e560d2c45f931928ed0aae17c82fb05c60bcc05d8291050a08fc124800305561e64323836516aa14547a48f391eca3bc4795834b036a252c15a8a2e85570be417d82e305e602ec1488285047e42c4124800305620aac847836516aa291c7b242abafe617b49cd8b55061e3c6c1558f491e723d947788f2b05320d2c51c42b184925fcc17c82fb05c60bcc05d8291050a08fc313800307520cfc92687d128d64cbca2481fd1e923dc47bf8ef1169607dc3cb88d927e63df211fd0b104921454158841d2fe608fc3e8946b265e2d2c0fc8946847f0924bf986272162121c11f87cf16aa1a1c2f6939b061e0aac208423f88825d0ca55823f0821121eb9d925f16961e341b28410883b1e64243864706ca4cbc5aa8411948e48c479a42b1849214540d2920128da4fac5aa8aaf244d02ee17982e305f60be402480bb05220a1412490b10c4e48040f1805b1b5e51b404182b10b9e4a7c208841d2fe62d2c1a387cf1bbe3494220441d9aa21914a424411a4024fac20842b1809236bc041976728da48049f582b1082348c44cd42b1809236bc0419201056223940ed822d1c890ac60248daf0106016c10192011402110474082b10f9e011c55983392f090c3e0cc87528177092406e808305e60a14148804905c642c418780bb13163e92187d6470dbd02ee523833f01ee02ec1b989f8841f510cbf640f7af1e253a05dd78d12cd015628296cd0c01005e2d480ba80070be4001801700aa42445aa8f1304ce40ba05dc74f0946276202ad0db05222d5400b82fb05f2258c0418249050a01547cf906b2032420466c8f1080ab16a405d80551dfa099c80340bb9dc2099c7c7405580c602ec8108eff30a2409a00bc71f00060be400b80550bde19e48364055aa0e0be40018b55002e41b41488f950176408200bc2f900060bec4b185b1002e5e0c38f8b550bda17bc9cd85c500aa021436e8871113621bc3ec86550176409c8118eff1fee00ac06392d518a6114426081552f5902ee7d280c913c1015602a82911f1e3b8412c8f8a80ab3e84141902f1396233491840178e3e2d542f78679273640bc78982592005000e17d82f912c616b4001874d01ee015400f80172872164a00bc17d01ee0bec17c896300061d3405d80550212007c00b85ad25760f2c2f885f710ea23f435a820f0bc24062107c2fb05f20204107865f061e3884657420fa6062e820bec6552a0d04262d686bb27724d1202ac2f905c601547c882fb12c6000c084857b1f19042617c82e300aa3e4407b80bb002e0bec4b180030e9a0bccad48f8f021236ac25185051f39042627d89630b5a185435d8909121a228c4798e971f3614147ce87790212608207bc2f901ee41ac5aa8f0704ce408207bc2f916aa1c7c7839021273609647fe40c3a736337205dc2fb05f2258c1718691206a166c17d82f912c616b4001874d05c601543488f910176188200bc05505f60be44b180030e9a16b417180170b361a443108f91206a02ee47b801f10ee0f2a00bc2f900aa0bec4b180030e9a16b400b86bb1222243443b88f30c4217d47cb934520c5005e17c861500aa0bec4b180030e9a16b417980bb002e030c07b8f9720ea4d4c43988f30b26198481240f781860be417d896300061d3402a85ad274a23dc43b8b550db9030e17c82fb05e6258c30a80030e9a015405d80170b5a3e54831906524f64a7420888f720c21ff468b91e71e0d02ee29184a303c61de40c38a7c802f0be402a82fb12c616b400b8f9720c603dc24e9077017641ec5aa8f0904ce409205dcb550e3e5e0c8128a271e1241c40aa80c52e29005e17c805505f6258c001874d0b5a17d431088ef11ee1ff405d8f952042019400b92c31e0e16cc20e87a520c21ea47fe40bb85f60be44b185ad00061d3402a85f50c4223d447e86b50de623dc43b87fd11e60bcc17180bb00ca1544061817d0b3a42742ac830f002e289c0c18f0e82fb40fc82088bb1cba289c0c18f00818717b42d988e081770bec17c89630b5a000c3a685f50c4223d447e86b50de601541718f910b3a4b0c7cf85b30bd9005e00b8a7e80ab02ec17d82f912c6000c3a685ad05c6015414180c3207240d4804901b274a23bc47b928510ee20ec2bc82971ff2208c9848f0081871d342d686910af6404480685f5274a4b0c47a85b311fa1ad437985ec817b060c49e4055818602ec17d82f912c6000c3a685ad05c60a0c10785dd140e15ec47788f7198e40d4942887b10ee397478090391076557c173817d052e103c04e80bd039201520bec2e702f917768049011201a1676348874d0b5a17d49d292c311ea23f42ee86b48af71d342d685f7140e23bc0c7d28501d2063a107d04120f640641a58c32831f1a4474840f7a0c6128c83c40c385e6))) (q (ReplayFast.packedGroup 6 0x2d5400182fb05f21a442d6874d06b2242435d84a91e1a21241418f6f10463bb21acc377001a2d5400188a305060f647768cf506b23dca1ecc74d0d2212a44eb8109121a23cc9d28eef2b52212427d892d1de50dde0068b550106000c17982fb1f123dac7bb83d91e5a0ddc60243d985f6020c5aa8f8900063ddc00682f31ed60d2c1d2d4771c0221021bbc1b505063be21acc84910463dba158c0210952083a14cc50509b106a60068b5500063dd4253983b05063ca2088cc712086292443c81ab10ba3d0c4b482bf06ed019e07882d1107a20c4420880d0bee2b64139811b023a06a40338213296902462cb85e2803b00740da8612801b2d54171809105f6020c17987231e8a003407f80031e8e200c32b409181220ac4171871f273642bc12c911e8123000c17182fb01fe003415882f30642024408897831b6236d425480190b5a0f3443787d90bb2463401583d72a6a18e42cc85c12dfa4a0c107411180060b8c17d80ff0952006400685ad06b20f32048c2b12f060b8c17d80ff0006006400680910e9a0b8c17d80ff000612a4107859b27121bcc00682b10bde195485c4091812206942b384c105c60bec07f80030952006400685ad079a21d447e886f11461f6415885d901060bcc1908db1231a00ac088919101e6240cb388999098613ec39e89eb0e8a1cfc2ad8ed10b0a16f48c7841507b104460d282e305f603fc00184a916aa020c17981110c1e18fc8c9411185621c7c01582f305c636cc17d80ff000612a400c800d0b5a0f3443787d9050643d488e85f701ea463c2f783a10bda195406e84ff2ad62cb4adf8dad30464692048c0030032003415885d905c60bec07f832102220b8c17d80ff000612a400685ad158a002c00c83cd10de4a1415882f30e3e024414190f5223a17dc1388299273642b2048c0ff0b5a0f3443c87ff01223efa088c5ad095261541e68879101e4aac3a69389041e1b5ca80859b115e245c82490b8801b0ac42ec82e305f603fc5aa808300060bcc19091971e9e37646ee80192f06467c8d185b109520f34015886f0fb204441ed84c10019044625485990b8216f4b7e820f0f5a1d04768400d81060b8c190800305f603fc15885d905e6465c5aa8f4f0032467cbc191a3005610448da84a90b620f3443c886f0fb24a1438f82f908d6069438a828321f244a4265800d01d603cc08891b10fda12ac15a91430749132e02f806f013a469c06e956b0bd111ae25480190b620f3443c880f232e4aac5629855236203ac0aa84ab091a123c279843128ba5d142c4878901ba51ac5fd4411895216c41e6887910ba21bc3ec874f0372132c9c4820f30aa0df42cc868d0f721c0c1ed43a59076469a158c2e305f62d54041800305e60e9420882b1236e3d3c8cf80ff0b5212a4493886f114621e4407887511fa11ac8d887d90032161425588bb0c2203ac247868b2dfa083c379873d09e6157c0aa90688c232b149c781a502aa01f438e84f288d700640798903255659c427d81a50e7a16142ad42b185c60bec07f86110e9a000c235919d0952204c1588fc09027467407f874d05064ef487b446b85c60bec07f861116aa000c2358f470cae3d1c07f874d10070a0c9de8f248caf12a43a682b11dcd11ae171846b04ce447a235c00305c60bec07f86110e9a10441d293890de6099c32b858508d5195e1d28b5501060b8c17d82f91ad202aa235c61105c60bec07f8003095216b43a689d904ce4e24379868f0822148c89184ab08d518461718b5505e646543088f448c7f12ac5c2441185c60bec07f808305e61de420889eb17211046179808305f61de417180ff082246d43a68b9088230b8c17d80ff05e6020c3bc8656874b0bec17182f3000618fc041877901fe200c1d280ff2336195c8c543a58b5a10441d29194882312a401085ad079a21d447e8813231e27ac20848138b5a0e92401d197236a195e3a78b908c7f0b8c041863f233e0b8c17d80ff0c7e0bcc8c5874d2332467432e808304132e445c68241041118fe00182e305f603fc5aa92af10de228c2548083167a0084179863f01e61a3cb918ac52dfa083c32b8155034a1bcc39e9197116e130427b932f149d14ae98380770a56027232bc0ff0d1e12a4010820f0e461d3430891948c7f0b8c17d80ff000612a4010808305e618fc25591af236246448d4874d0cba083c2cd8a188c7f0b8c17d80ff1006000a208c65d10250b36255914300260b321d2c4a920860d6643a88fd10e623cc208429b980a55c410980e928ee0624a2c869101e212a4010829b06b217dc46e80250b2616d4ada4025804a019c3eb429b8db20e9409c80f100422144429884f108e24640f988fb16ea580c05185b50cae17cc14d863e917b0624a8e9425298624ac4bd802503e522ee26084cd2a6e468a44dce4128ed20a60749476904717d4032931b28e6298211fc34b00de09ca049d2af10ea23f443c880f10de03a425480f10d225164a3b823f2a564a644eb920d0f5a084c3a580931d3a319a409d7bf143108fe254823e81831d34060480b84ce45023d2c2f3010647f417d91ff05c6462c34885f524f61e9496147c7991e13ba3d2c5bb0b72103c862979323e11d4e8a88f371f6601942fa8a550097203c3ff8115001a012c0454715a32e06d47e14087810e012c00646df8e9629b236ec267229d) (q (ReplayFast.packedGroup 6 0x2d540068061004a020c2ac8067021206dc8fc81a50766006417d82f9138e12540eb837723f647d432e820883af0be417d82f30006009404280830ab2018400c8087001a271c2ce849500ce04240db91f9034a03c438f978323e200ac05191f5018e0144a3a87eb22021f5c424806523e5028e1b5822e810f0bcc001800d00c200940338109036e47e40d2808500321cf404381d7090e161405141d7804a018406382f3000600340338109031a47ec043873d036e47e40d2801901e2028cbc1857323e200ac02887eb0fde1f5c4bd889d00ca4404224934323e506361798003001a018403381091015028e2af855b092a12ac27d860123ed021e03387450e7a0bcc0018b55001a018401280830ab204240db91f9034e06941d98085003203c417d82f902ae044c05187f511322424a9586f3031a47ec0d68487015616142af855b095613ec8fb8e97115a021c4ba41ad9c2e031c32e931d08a2112c8808825081e104c94d91f2831b000c08982f30106156400680a3121254ac3798b5500c20094033810902aa0ecc17d82f9035206348fa41a982225e120c6c6f3018e4cdc4ba40a385e60b8c17d82f901460634a34871f171d0636001800d01d2516418387d900ce1cfc3a282f300c2020c2ac81090d220c8413090c524de47c4a9b85b911ba17cc42540a3800600340749459060e0bcc5aa8061004a020c2ac806702121cfc3a281a7035a386c348801901e206348fd80a3048647c2051c7d92b1a16e405188dd0be656d20c6c003001a03a4a2c86d905e60184041855900ce042439f87451c2e386c34883210bb25e0c4228ed123e217cc3d4410989520d42033c02500c20034041800305e647f460291fd11b238d471c8559035a12a4348801901e24abc94c886f10ea055c07488fd28ee54ac35d87ad11790096179808300ce3f5471a8e39001a1a440018061003203c48fe85590952042490689d9124e3014ab896fd0f5a21bc0ac81570dea03a414194770d26441c0c4802525d217ec2da86ac82130bcc041806723fa3f5471c8061001a000c2ec8283220e12a4348801901e23014ab892af2dfa083c0ac886f0f5a03a4012945928ee06242c9406785e6000c006869106160184033810902265e0c0d281d70e3e16b400c80f1031a4e6c2f785b3218e03740d441d7991a0a6c7e641a98506027402f80771a2a4cea0c6d5bb0615019e18580670212069400686910006018400c80f101060bcc17d82f903ae1c7c9f180e928b20c1c00c80f103524cdc0c641d7900e242408d8935092a2a241d0822e835355c47e6418d813a552c02f9789218e1f5a033c10900ce0634006800305e655c48fa418d85e63894030800d0006044c14d91f480cf0bcc712810900c2003400180670cc2063433081d680cf0bcc7128109000601840068067019606a40ebd571263d06a6065818d82260a6c98f406785e6000c0068061021238940338113053606a418540f5a7364312033c2f300060034030810906160bec041835901ea0c84bc181a50b5a1a4400c80f12ae2385c7e6806723e217dc0158889228201448f982590fd61fc43f78077218a03a40c688dd0e1e23cc04e85cb28b251dc36d85bd0236186c06e80530e4e0d4c0eb873d0b1208d451140f580323f441419149220a17dc07a91f886b316b400c8523094e1d2c3bc89c717d6013c06e89928617000c1ac84a906150dde11785850e3a157c05587c308c90d66006800300c20bcc185835186a2389414d430b85e60c2c03043518d220064c1b95712dfa0a6c0aa86f31c565ef45138e2686170c2c8fd429b8b5a1a4400c820f255e5bf43a2873f10de0a6c438430b84ce4c7a121d26f2b5d042608481a902120bcc8fd880b00c107ce0e081f3255202aa0f9c077083e027422d8789080d070620f92fa8353018417991410e3e4e6c12c90c4821316b40068003014b03c42548ac480cf3f34141910080c3000c0068b5501060bcc17d832106ee019c7b68c4b189215647b180a504d601841418eea80c312a4010869101e204249a29299158a1d1439f886f10ea084c0d380e911fa5164a3b952b0272513436c885110a6213c42381f311f60c2c03085f3048502965aa82f300ce3d8c1bb82fb1eda000c010800d0d2260dc25480830ab2312462580f106423c9c2fb92af25322b14437887510e6084c94280e911ba23f4479945928ee1aeca95813906a60d443a281a9038225ec95e8e3f014a18c4ada41a98db6207c40d884711c616fc185411181ba17bc055406796aa0bec19082f905e6000c006837703520d647bc80f11e5e0b8c033834b0b5e2b1424a8f0d15260442033c3591e5e0d2c7bc802101e20f6c0d280671ef608fc20888350e7a21dc3f3933f1a32125427d855c80cf06d477d8f2f0696069403b843300ce0274089805313a510462d78c3280cf03c41ed80670a0a14ac255855680cf3cbc1a58c6f18e603c4b8b8f8105a2210445580672a590d66348874d05621d3434880f11e5260ec1a5876d092a129c78695b911363dbc7ba85051dda0694295855683530ddc001800d01e22d5404182f305f60be41ac877907b61d3420889a503523dd40f186de88230a0c77a43db9ef23e141ecc5af111d0d661bb8003001a03c45aa82fb05f20d647bc85af05063bec0da8ac51e1a21247bd81b50b5e1d9a1acc377001a) (ReplayFast.packedGroup 6 0x14140438513012213048a1848b0026168c20540918b7224fca9b805f10fa237c2054087899a0b32026c02500961d3404182fb21da0184006800305f2013400e80872b52099c9534087809a0094025874d001a000c0da89a500c200640788b5504ce1d4a033c8ef2f490136012804b01060bec876800d0d22000c03082f90642013425384a91b563f844248fdb0bea019c47088f32f4a197c7d940678b7216ec7ec98051f4d01363a68691003203c430989c70d7627640c381571212243464a8c9101d223cca2c9477069e01347ef88491fb617d4bd288dd0cb618c42db85bb2b2901364518691120654b427d95a91fb617d4bd288dd0cb618c42dd884a809700940018061001a03c404182fb00ce0134043809124aa3fd40da923721da012c5629859092a127c929924f0a0a155c54c96c08123018404182fb00ce5e0c91c802b000600940268ff5036a006400680f105e60b8c8c180c501223fd491f80650fbe023a025d2371fea006491f8065009621e472e408780ce020c17d804d05e60be40f19237000600947fa81b500c20034078808724aa43b4562849f249e2a6492395a51fea030c4d888492472446401589ce818748dc7fa8af9247d021e033808305f6013417982f903c648dc9008003004a3fd40da80610032003407882e32f0648e40158087248e031c63f9853011e446424f87f5249e1f5c4248065247d021e38f85850bde116c9cd92610cea337421d404d80ce0094030800d01060bcc17182fb0196039c026828322325d9c1a59183010e030c4b340e780ce020c17d80e700c1032e17d808300ce0184065804d01cf460c38f80868197009400682fb00ce020c14191190696032c76d806105e60b8c04e807300e21be413d84b2809b013417d808300ce3b6c5aa82f90221032e033808305f6000c0068061009a48dc21e802503725b0492981a5050644641a580cb05e6157c4b2822f0f8617bc08440cb803203c424a84ab249e1a541688841101a22ac43b811b08e6249c0aa84c1273a4952026c2fb0106019c76d802500c2000c00680f116aa0bcc171813d247e48dc06581a5050644641a5806f009a0d8c0fa81ff0402039c9d5404d834a0064b4b833f13a6013408987d70791032e04182fb00ce48dc0128003001a03c4c2981490506032c1a591188293019c17d8083246e000c24f924f092a0bcc1418a928197292404182fb00ce491c03091830196026c4b4413d81060bec033802500060034078813d24a606e46bf9236827b020c17d806700c2460c17180771db60be409e97830e3e063404e81c903a6096487193950ff20104a0e91eb1bd214140a4418d81ba2c24b1f8c1b081104f604182fb00ce0184084d183010f099c92a406780ce0bec8ae8087004a000c0308019001a4c844379285021206940da8fbd05060274879805f069609ca084c003001a03c403382fb22ba018400c932110f2203c08a81552f0a021e17d806722ba0424141813d01060bec07a90ed00ce00940018061003200345aa82f305f2369c8c090f30bee021c8b281f308ea45ba084c08305f603d40338025000600340788b5505e60b8c17c90ed22ba223c084917c827b0bec07a8b55010643b4033802500c2000c00680f105e60b8c17c915d22c2369c8c0888f0b7245f4084828321e606ac04b834b0bee021c09e916522ee1c6c25582988213369c6d794d901c602ac2c283410d525a5a07ac0dd2a0d019e07a871f266e019c4ba40f581ea0a0c08480f505f60b8c179800d00c20094033818d01a62d5404182f92d0e099c76b9235222e02ac0438341247a10ccb4b418d84ce48d488b834b010e25a4219923c8213019c030808305f61a0c084898f0ba620aa084c02516aa0bcc17182fb1bda52541b1842b2d2e0cdca6e8235210e14b207ac067004a0184041800305f643b408481b5011e1ffc43c930904ce48d2033c06105f6031403380f50213099c7f940f580c20bec38f939b04b23eaa033c0670e3e0a0c03082fb01ea4e6c12c909681eb019c1418025001a0d2c061c71f16aa0bcc17185ef273617b44e5830f056a2a82033c0bf05060184065802500060034078808305f60be487680671dae491491a9117010e48f403b809d034a2b1424a909d136a4eea043d6ad105e08fa033c26700c1009601282f305f6019c90786dd00c1019e17982fb004a453c17982fb004a018438f825927364332012c2f3000600340308067021206348fd978305e6000c0068061004a020c2ac8067021247c4043818d23f61a4400c80f105c61c7c06191010bee018cb9580f4810f0bcc001800d00c20094041855900ce04240c691fb010e1a4400c80f123e617d4032804b105a16ccadd4091810a1c7c9cd8cdd0529021e179800316aa0034030802501061564033810907661a4400c80f105f60be404381d702aa044c35d8909122203a43fe945928ee0c1c1a4809123f65e0c38f81a923e247d4015931d0fae440403291f32ac6305c94d4091810e0bcc0418559001a1a4400181d702261aec48688f312161f74488889f0ffa2424030802500ce04240ab81b723f2069c10491f50cba06b430c86f7012108263ec82f300060034030802500ce042400c80f1041247cc4d891f1005656344bd840f25364402104c2f30006003403080250106156403381090f49075e04382f30006))))) (q (q (q (ReplayFast.packedGroup 6 0x2ecaf193b72135032e11180c7833625d205dc0c1005e014c2218035249a02ea062c02f00a60a9c4b540c396aa030606180c504ca0302062c0c501863c7c12b80c0818b030c13180c08187030c060826904ba429a061cf171e7e097c060c0031e3102ae0018304814735ac94982b881271914a558ee2806300c478280a301265e8a051c0311e0a2d547fd901f04ae4112018d01f0062407c12c8ffb04c6188c82240938126417480f82e70145024e80f82e71e0a037412c8092814b014cb7f40a384ce3c12049d75b1ff50246173846481175b34210854308b5021e32281ed2c55020e22b846480fb2dcc642407982b606dc08c406d858a086c4d0406180c201e4043828300d901e603080791a7a28cc6ba83ab07525a5c141820280c301e41d5807d1466020c6ba80611b41020e0418a3300fa000c0458dc31c19022e1d5806185220182041c07d00f238dc148806d80da0ab203eca33000601e403e8cc11aea35b40418d691a1a32c41778d8f19ea369a041cd7505920eac1d6834b06122b6a03ec2ad05ce24ca03cc3b305920bfc03c8003051a01b4147828100fa1954174808701160c0404185af1371022e0018dc31911021e0018dc31a8d020e6808e0d1db6270c6ed407d875e0ea415c407985fe0ba41d9830100060cf2036c2e7240d01a606e84b480cf03c408a405baab62c4a02ac585096e26c41b08425084e016c70284ef09e2504402a87130e221c5c34f81531a66333c2d0879d0d021da433692f280c30ea41b682032d2d016e1b084251362161425b84cd09a60f7c02a805b2a7601843c587591d6e1552030c4b70f3a4774acc405b896e16144d884cd06c210942698055132a109c02984651a121e74aa995990ed21b240a997831ba5015697e959a809b1e7c2c28361084a5c1a025c5cb185500a69cc864721925d52012c7bd2cf900760ad8a8c802f422421a400d81e636fa001c003003a005c5aa808322b61c7c394939b002d000e02580250006018400c800d095216c4a9c401d802e05f40258025001a00742fb818f00cd0076001800d009600943a686910562000c0068061009616b4012874d003201f400b85d90d2203c419080292f0601340da8cf51046007444d849507460d3c02d802b00aa055408a8807101220343ec80e910b223cc488945906fa186c35a87b90b2e17cc36c8ed10ace15a41ee405ba42a4844424921280ab000c025800d002e1c7c179805501d251641838485068d0156030802b0006012c012874d001a005c38f801901e20b8c42b837d07620d1c183928b10821f9402f93f1153d013600b82f905f6000c0068025009601842d6874d05065e0c1d9801900fa03c41908fe1192a32447ec80550056069430984951b5601347ed85f500b604540ac815700d223bc30d40698d2203c407487d700d223743d4945900da1fa42e0960480b716b461a880880ab005c1418025009616b4006800300c2020c17982e305f60be402a84950181015638f85ad014603041d9874d0942016c02a855d14fa10c40899697067e282202dc59d154a4874520944e80ab07ec12080550aae10c4916969680ab09042c485870a86039435997dd0e561cbc2e5807904fe42f4b4b404d802e1c7c17982e305f2016c90083650df2076c54f83468053018400b871f21d209649cd9094802f00340258025000600a402680170e9a16b4348834b0bee063c47789090c361ad42ed981e802f005c001804b00c20034348802500521d3402682b104ce43a200bc283002d013602a804c80fb1d342d684a70372184a02ac025009600a43a685ad002e0214006808300060bcc1908090809b00940258029002e0034001804d22b251dc41e88f310b220c43a685ad05060de488885f70c360aec137404d802e0094006834b05064442014c04b001a000c01483a5001a012c348802500060ac41b98c048053005c0419233010a0184133928e802f00340258691004a000c030801901e2020c17d90ed009a005c0da8093246600a4155811d2226201c3ec8055242e00ac2dc958d1b7e237420783f52536486a02ac003004a06d40308019001a012c2ee8307010649bc0614029810601340018b55001a0184012804b05f643b40498017036a006407882f305c60be470889df00fa029490b8087099a015491183ef018e434c04580290fbd02968768017012638444ef807d094248cc7318e5f036a0064078802b127e1f943ed87e10982210443e870f00aa5164a3b958d022a488c264813f069a105c0ac8e3280fb4c2c03288492435015624a89df1c221614052921724660ecc0da8019173a015405584f302aa3d5408a9305100e11843ec8d4c80ab48cc2c280a5242e16e41d9833b0e3a1c34705807d00aa071418982a50187098486940a5899a1f1a049c017036a029200bc691003203c47f88fe50952005c56283cd056206bc4378747284a20a2026c02500961d3404182fb21da003400182f305f20c840268093036a00741bd8823134a4e9c84e911110924862049c74d1fc6024604989a4809b0094025874d01060bec876800d0d22018400182f305f2013404882b11f5a030cc1d834b0bee063c7ed8495094e36ac44d88ef1fc20694bd285050aae19742c2848681871db47d640918e9a006407881b519ea00741bd89a5092a129c886910f0122208c88540918d22) (q (ReplayFast.packedGroup 6 0x46ca027c04f012e044408393e908b5025e0018107015e013c1c68fd2809f00bc001804f018e025c37985ef02f902be06391b30a2a02bc14180970de6031c8d9804f005e000c083951f272a268a057c0c723660a3428a404f805e000c063810706da042402791b3015e525452c404f820e0db40018fd30cd60a0c0274109805e04fa027c36d005e044400180c7020e0a5413b8275015e46cc1df8dbd0f1e08f40278109048a53ea057c36d020e02bc37e96872d2d04fe1b681110006031c083845b08ca02c49f486fd2d0e09d4b4b41118006031c1e28a02809f031c04b804f058617844a293671319013e4c78a0517c6013ca56410996020b0c4af40c78212031a065c5f508d1031e06e80c68193000c46040ad84664a2204bc09712ea066cb2780c8812f032406580970e3e5dba04bc2e7020e061c08881870a4603740d58097010a04fc0c782e7020e02bcb4380ad0f66014c0648225151e06640d081af280650ac13588012ed9061e06e81ab012e04fc0c782e7020e02bcb4380ad0f6603240d481ad151e06340d081af020e061c0d541af8ca21f320d0c21706ea014c73c886d119e236c867884d10d649cc0d041ad80c206a406582e7020e02bc06e968700a6032411b84e11ad61c4c2738e652a2e204423d41a980c2032c1738107015e0374b4380530192066411b84e11ad61c4c2738e6516b6545c408419981ba0b9c08380af2d0e02b402989dd04262d8c0d58085027e063c3d98297151e06340cc8b192d6a06a20ccc10704ea0e040cc8733218506ae09f80dd031e0b9c08380af2d0e02b43d9805301920a5c28a8a5129b2564c21e8225151e06342c088cf11b6213443581a116c627740d4942d0f325ce20d4c58111a2243c40e88cf109a5a5c58c872503121f544dd92b118ce254c9a3877f1c7e5c84a9541a180a603741ba83b50642433c574961d058e4ac4bb6418f831e2d9a0c6ca8f015a063429a818f85822faa0c6cdcd16c104fe09f80e100c204fc06580c9020e500c73d82790b9633fa09fc18d0192032c083813f2365063606480cb020e04fc0c6864f0bd5063609f975b072904fe03086472e6d0326064813f01ba264415f8b65027b000c5df40c981964cdc5f6810713220b0c15f8be916ca2c6c3e88c7928a651b45f294c1167229ec10f87b1027a10f406496c725a104f653d8b390c762fb2065c107027a032c5f6818d13220b0c15f8be916ca191ca2487391636514ca36843d0c2a2f9459c87d514f50636065810701ba2fa416094dd16c902b60568a788197032c06e8107171a0b04a6e8b48830f0a0ca0140cb831a041c0658930827b04f40c387c32fc5061e09e813f030e0636b2791b2830f041ca2d8053005e02bcb4393292d2e500c001817d8502268a09ec1070c8e04f409fcbe905820b0c5b29329132104f6083864b0c9e39d4858879908f904462c29312820f48c4083810980065d42083c10702122b1c4c74109820e0adc1618956820f041c91880030df9041e1c6923081cb0184a59841f0186116c3208ce909a6162c67240c3883e261a060c0c116aa030406180e5005e014c1538fc881cb030401780c32972014c22f80c301820dfc01794b900a60aba061c0c1005e05e406180e502120ba409e40e780c2014c0bf856a81cb01840618111018200bc08480e700a605fc2b580e5304e13b4ba1813e81cb03040179511018200bc02982a702f20dfc92e80e509d226bc0838b8482230184060802f018604240738053022205fc0bc813d054e15ac16d8107170a014c70e415980c2014c0bf816f0ad606549d5411180c2030401780532e760424073811105222f84153845f08ca49c4844823302c6055c0d1914717f1055e2c2974c82230184060802f00a65cec06195110afa042407380bb17c20a9c22f846524e2422411996970362044414a81691a5213441e084e917490446ab18e4a8213030401781090222052406180e7021204440ab80910181055e060802f00a60dfc92e814989da13a436841118212030c18180e70d9e030401780532e760a9c2218b85006a044459384e3027e119457a413f818200bc029846324ba0dfa088c0bb21450426061830301761a6c36390a31709039e060802f00a6039c0b480c3022204f409f81090d4e23aa09fc0610186039c1488111245e0304017805302d204f422180350d065ceca8a94212dbe0a0c63c8655027e0d9c174817f199e052435e92910b460d8461c963682935b5caa5413f80c203040178053054e02ec89d913f225e407489e90e5226217dc9d18b2d0d161a3c89c82df226e333c0d084ab2d650446060802f00a6039c14880c32a2a50840b480bb02aa0bbc9bb8111027e44bc80e911b173e435209fc0c1005e31e4af140e7818200bc63c80c30176039c9cb811105fa04f4180857d027e1b240a4937719925fdc36094ea82930d9c25b81e31f6e11b209fd13b225e3ebc80e911b0b5606d40788ac4827b02ec060802f02aa2b5489f912f203a55c488d4111818200bc061817901760444084869b2145044605d8ad50cc904260308495018200bc029973b054e110c01a8109020e333a084c42f151618aca758a0b0dc21b42083c495017623ac4fe8ba081cf01840608443006a00bc0618ccf01ce545449c810718d1039e060802f00a62f841778c790186189c96b8ca501cb) (ReplayFast.packedGroup 6 0x2fc0458d8704da22443ff8d7d003e0232045cd770c0a482406e8cb7050a34fc0318d8d00a609246be8d6f0b62022c6cb84a3033b06ec25e408b8c0a1d94045875b04323e8c449407f894612a467b407b9c0e107c03d807f0786116a0cac15324d9064e1fb92791065060600f932082af15a42b388f0828f01ec1bc4143809e36a20a0d79117fa1b449cf837681af53c40c040c780a600bc31e40b58a8e031a056c67905ce181465b845f08ca108c21087c506f20d8c5ae872d0359011e17e88c08073035c01c8053044e13a4271858b0282051c2c280b5025a13b40d88047015a026419c8bc1080a0b3c6fe83992c22102c6a19259033a1baa056c15701ad011e06b85852e9a594c06b803908a6014c11384e909c6162c0a081470b0a02d409684ed008e496415c970b17262e12023d2f10b3e4bc470a82f28073014c06b8039044e13a427684e3025a162c0a08046812f051404b404788be191c0a381b105360b3c5c24039825a035c2c2946f0286064c0c88053002a011c01c818301ae117c0568c75194902b60a18053008e060c06b845f28da071c0ca8585028204b4113875d09d2014c11384e301ae162c0a081470b0a04b427681b1015a578c02790e0815b0d9c59886b8808f050c0c98191002a035c0ca81ff03420504096858b016a06c402380ad068d050e0d080d70b0a0504096822700a6117c2c581b104e6085c50e816302a6050ca5b81c4834304b406b85850732350a0a3c209061210a422f86470395050609681a081af04b40d0814709d205042718053054e123409684e901ae13b4905804f06b5075e0278286828f035c5e3414180061aba06bc227028e27fc3e78687025a190c0a0800301ad072eb7796190919051e63c87cf1b0a04b427184ed09d206c411380530bb20634bc88bfd0916072c55792d1028e4e6c1458936839749f45d1897717362d3436b82211309050609684e309da13a4113805302de060c0a087cf1b0a512c0d882a707de0634bc88bfd091a051c96886850a022da4b14414783fa535c39d4141830605bc3e789ff211e1a1c5b495d30181035e9568152816b089c27180d7028206c42a2858702e2051c05a84e9005a059c19f812d002a0b6453b4147844e138c06b81410b0e06c42a2802d02ce04b41c3874281af050427185450362161c276819502ce00ec06b8925069d035e09681ff044e05042c384e3036215140ca8167007606142c2941102e2035c0a381c90396080450088e682e30f4c1f381d7032a4cd20a0c4e3044e05c40a08201084e0f4a0a0c4e302e2030c2c5812d09d206c411382e102c60a640168141084a0b0c28d94b702cd0b860b8858b09c606c40ca819705c20f9c99a81d685c305c42c584e30362065c212812d044e13a410484ed053610220b8c171025a138c11383f5007634ccae2859f127652920b8c12d09c613a4113817103c607749f082010412101417b881082e305c4113858f0f2204b427684e903620fb4016803f038e104494392690b4637f4170441189d20fb401f84e3044e00b40e38171025a13b40d883e70b424fbc170c2e101550fb627183e907da167c49d84ed09d206c427183ed27de16841f48171044e163c3c6812d02c610b4a0a848b08132044202c4e917090fd6113858f0f1a04b427184e9030a2a049c181432b9a35046a5859f0b423f1c1a9851d25e107160e2933517510fbe0e481ae87d71f3c34043df87324e321edc4270076025a1e9c02d07d10f261cc80aa8787163414c43b59e160ed440b9028876b3c2c24d84a722ed0ece216827280c301844da40bd80c202f207ec06101f90ebe03086bc875b0184316420b80c2082a1d5c06112910ea6030847e874b0184b0643a380c2335a1d0c06113390e560308a3087270184312438d80c224f21bec0610bcd0dee030892e86f301843fd437780c211721b4c06106d10dae03087a683fb01840fe436380c23412188c0610621034603080d086bb0184a8b435980c20f0a0c0c06103010d4e030843e86a301841ae434f80c239aa18fc061063d0d360309250868f0184559434180c228da19fc0611b250cf60308c28866f0184630431380c21162187c0611fcd0c2e03086588613018498a42f380c2520a166c06113110b260308d288067018401942c580c24fe20b3c06102cd0b0e030925a840b018410242bf80c2324a15dc0610ca50ac60308e6483a301840e842ad80c2388a155c061156d0a960308c0c85370184a69429980c233a214bc0610ebd09ee030908a84eb01846e0427380c2333a137c06107d50996030908684b30184676424380c2247211fc0611a9100b6030802c846b01842e6422f80c21e6a112c0610f25087e030878a843701843a4421980c21c2a10bc0610df1083e03086d484130184350420380c219ba0f9c0610bf907b603085f883b701842b841d780c215ba0e2c0610ad906be030856a835b018427f41ab80c20f4a0d4c061072505de030817682c701840b141a187321e220cdc713095a1e820ccc0610f861cb427f418f8e3e01a20c6cbfd0da1037e01780de830f14d410c8e792602319a0bec0612caa17e20b2c06102ca09fa09fd5dd141a578a088c00329ea0292084c0610e09041e20287cc81f7018407d40c79fd6116a057c215042e2774029896e812f01841138cc4809f031c0278053159a))) (q (ReplayFast.packedGroup 6 0x222c06d8cad07ee326c69685052ae6004c2aa84cf0ec60afa06dc5850d361da41a695772dba19cc10f408d817e4f42045c055004501fe64e85630535008e0118143038e036c045807f192a3954253816919b501fe04580db038e008c0a184a300fe05a4651408b81ca036c0e380f500360af40b481c701ea039400d8143026a068419f88a302b2301c0458143011a0a1c0278da2811b08240458ec91d6605d40468e8c834303d4072801b028616c462241598116050c73b82871cfd04d6045814319ee0a1c68140f581b6071c011808b028615942b18c951cc639543a58e691c9201dc07a88c3026903d60118c950286022c73181c71caa39a472480770e96036c2b2856301ea04d629e81a5013903d60118c9501b6232448881690286228c6038e510fb208240458e63038e39547348e4901ca336c07a808d1c8503d62b48567005604d2072c0db038e0824011808b028615942b180e5192a398c72a8c510e9603d47348e4900ee3fa4bfe8e43034a14f446187d9042e5e8c68d40f581ca31440e38e550046325406d8143094e126466d81591ca1039606d81c70286039407a84a3093a01fc6328eb302b355f442d8037806e00d43b740f581ca036c0e380f518ca05640b48cf682b3022c0e38ec901b608240a18565021e00840ba8e8d00ee5ff47f481a51cee0684762816d1a56085c4428881101e22a445f892d1b9e3acc141828d000600bc0ac830d189a4a4207ac0e50116050c07a8021050e31b4045814300420a1c06d81f11da605b469a810f03e639fc196821683e7082406d81c70aca158c5438dcb00760bac25f835f00ae138c60041f182860084143808b034239fc01d805702aa05bc0bf81f3002a03ac94c40f581b603940b4804f198503960a180db038e008c0458cad194630b425185392f860af446180210fb25e8c63e821707fd036e06d80e500460b9c61640e585c2082206dc0f5038e0824011808b0092039464a8e631caa336c06980db061607c4728430b82861d2c2d68c07114633ea0f8c0530615036e0e380f501ca08240118c9519b6034c06d804900a61254b43835c81cb012402982090046050c0f880e50946127403f8ca31d66034c18540e5803608240a182bd02ea036c06982871d1a039473b8157258e5fb2143c5b1050d07c60458d03011608240118cad01a6012402981f11d760c2eb43971883e3050c0458ec90946006c2d897c681eb071c04581430aca043c0f8801901ea056c189807f067e180418582631b450c4e0f88d7d0626099c72d431383e203d406e975b04ba346a07ac1f1038e0c4c6f58d7d04ce03d472d433f82ae0cb696392ae862700640a1810f00fe16c40458565079e21bc3ec88a302ae24b41858e7f1d76383c6d184cd300a34d431a825b1da50c2e0a185b1079e21d4463820902ea5f0c7598e8d05b239da0f8c10f038e08240a181f100fe008415e82e181b2013c61e42bd828616c4011808b195a328c143c7a32f8507c61048023192a036462841e783aa12e41bd80fa838f071c10441cb80360084618419d81b20e34bfe83a10072108c22d4175a76a0fda011c0230286022c75781751d4e1d2c0ce8e4c82eb008c0a1808b1d5e07c472681751d4212ac2d680850aca159c2b192af0952072c43788750a0a395c3ec80e911fa2ffc6008dc7099a138ca2c952b1ce2079c50941f18046050c0458eaf02ea3a8425585ad010a15a42b2808902020bfc712874d24f63a1c2828e572286371c266857b1aaa4a6c71694ab0c8a09045678d8d0a2a304c15e899682eb393400f97bc8047050c0118249003e5ef413d8143004605d4124801f0b5a0f3c43a88c72f8621bc3ec81f105b20a1c73b8157042e31940b68d2a83e3007c2d683cf10ea231cbe180d70ac60b8474641e7865a079c0f887810ace085c42294f72a6e531a170c4ab053716145e4427b809e364210bc5690ace57f20bac175042e071e2c297d082eb12540a184a30932129c728802302861d2c0ba808b0ace158c7218cdb099a575c5e9862917b105d63a585690aca158c66d81c70a7e230c3ec887b02ea562c7244175820205d417e8c50838f06ec4764175805615a42b3958d07ba396c2e18d1b2eb619d433e830a8047022c0118e6280cb01942b485651dba07fa011c1430b62022c0118e7f05363aec26682d91d32035c0e384950946340c9b68ec90eaa1684689850902ea09ea16cc4cd083e0fa45fa943f0b1a00b214dc08b004639fc0a185b1093a035c6038e99115226c443a8c251d910a660d685ec8047022c00f81430b6215a42b285670ac61fdc5998e991d760a1c7648c25094621bc43a87d9118e055c1eb853b18da008c0db82e72afa340a143c5650ac614142c28bda84db12e40f6833d2f96133c28381768493013c6be4217809e365a104c04f1b1907fe2b285632f61072e64e8e871c9a16c40e3c4a901ad0716749826d1ab906762b28563184a128ca4e40d787f2221c9e540c3854a0ea42858c1f0a0e175406b408b809e022a046c4cd0185022e148814301160a141478c831b1a34fc6bb8d7d011a125425184a9093a365c6618d910b0a0d8408083ab08ca020c844867b062610ea046c01f0b62018c6c6808d1b0e06746cb8585136211946c186791b3e0686bf680bfa58e0f52046d7a92795022e1488143051e320c1428d3f00c6) (q (ReplayFast.packedGroup 6 0x39f47558e311c1204d467e815b01163b1425281b9017a04647698807129a0a2c43d81c4817b1d4407240658002007c0328e7d1d5602f46354065803e000406c806518aa317461b9805026a317c6dc81cb1862127c62c8175052231b2032c0d900ca02fc0b68001003e347c6938d350ba2035c69140d984b602fa06bc65f032502fe000801f1b1a360c61e80bd81b201ee03d8056815b0bec011408d893e5edc493407f826a336a02bc0d928c249c404e803907b6116a026c0430022070c0e68032806f00dc02b40018002013413d40658522007a026c249004612b4104801f009a036403d809d00ca0164188407b80e201cc1d14065800a013601184ad009a01ec68783d10ad215942b18065141e17bc0cc8bab041a2e5a032c04d0046019417d8e0880f7008c38b87131c12019663582631b3d01361ea87d910de16ac01182fb060601340e58065079a01ec1348ccc80f70f5443f888b004612b4104801f04d21294701806101b637dc1fb8e0e80cb0f5443f888b004612b4104801f186202342528c6500c2036c62c83f718d901362ec800582da0302000c0050002013466d400180ca0014726801f0ad25ebc45688a5101e21f410b8d1b00fe000472d80d92b1a3142000c2171a3615a42b3807f1cb601ec2dc815500020f7203fcde7004501ee10b8d1b0ad2396cac6938118a1019600280651b760bbc0114065800a008c726801f009a336c24d8e5503b2386c079869500fe22b442182d106960a0c6a7404d800a393400f97d900fe229443e82171a3601340568c50809b008c2b48567005654dc1ee8e5b0b66283a002c005092e127c24a8467009a01fc452887d00f501361e88065009a02f41338cc2817b007c05e8022809b007c011804d017b02f40f380d6817b008c1788dce809b008c2b28563011233f467b83110e2616141b087590ec601346018bab0c920a92032c0bf07a2007c011856300f621fc3ec888b11d201942d585b905fa022467b80d90b0a076416580bd071a300c32a8ccd046253c419385e281af0bc46e340bf803e317461881e718c9019601180bf003e01940448cfd19ee01540ce8d0307ee339a032c02300ca0bc46ea4065803e008c38982e707290016002886f0fb2228cbd7807a800b15942b3806508e211bc0028595079902fe61882f118850196452887d00ca01ee1ea8217003e008c03d80bf0e26379c1738cb909760e5205fc01f19fa3aac69780ad81b2310203dc157026a30c2032c8a510fa085c0ab8023011a01946358de7186d019604688a510fa085c01180651a4e379c755406580420234452887d042e007c06c80652f4634ba032c21702da015499f8d3480ab07cc011401f84125f442c280d700ca082402a8249004615942b180ad003e02fc0db853b1186231c451887502b24d149e880f500f6050c73e40f580ca082473f82d91d7502fe1048065026a008c6708db9038e32e46188261138a33f200fc0550492019409a8209004602fc00f8cfd0e2603d46819345034221ba00fc0550492007c2b485650ace158c0db853b1186232c46387d9101e21d49e5859107ba002408e40ad81ae019409a82090492015467b81ad038e39dc0468ec503761f64056886f268a3b220e3c2092fa2162c0328023083e00ecb9f95c50f5609bc0ed84db0d121cb436841ad80460bec632813519ee035c03282090492380c0d68ec5011a097473b8db91a5506b6011819b8e26230206bc24901ae129424f8eb3033639dc0d680bf1d8906b612480d7094a127c759819b1cee008c104849500aa007c3898311072606b40dd87d910de4c820ddc023042e379c69540d7826a09240118cf7092e33c40cd8ce1017e33f406b88c303431f6410b8de71971066e03282d9041102fe12485ab00aa007c05f83ca81af008c09a8cf7092a08242b2856306221cf429f81bb073626fa032c1c7026a082402a8249004615942b180651d1a339c0db84a5034214ec463887527a24d147498e990e2619e41c9819a80cb071c09a820900aa092400f802307f2223446381f102ea019406b81f38e2619e42f740d78492015406b85ab026a3b140ff8cfc83e301541fc887b10de04d4124849503e607c467e85ab0fed07c6104802306221c4c1c981f083e712540e397d1041209240118565094a127c75982031d8a0c440f981b12e92138cb798a74840709242d5904283e71a6c2c583110e26581c39691ad0406133c72c41f1826a092402a8ce71a0616bc3fb41bb826a01540da81bb19ed06b609a82491a061294764406580ca340a0d0c5650ac63a3467397b31d11019676480651d31050e33c814282b3126cbd741438c0a32dc74787570ec206b47658d391ebe108412c41358606008a03fc69501f211da02ac02300aa0c0c63b405580aa1254011807f10de228cbd784ad193d01fe02a8495192a008499f8cad00aa125401184ad193e5ebc456880f01e601fc6518c9500420a3cac38c8c81eb18141c98c2680ff015425b802280ab32740118055194601fc65483110e261cf41c98cad192a03962b28563094a00842d7964480ff0154651807f19323254252808c80ff01546518567192a12949e8886f11465ebc64f84cd1789015664a807f193a008c24f8c9f0d36161402a8ca906221c4c3ac876309de06b4267822e80ab32742c280230d36015464c83d510fe) (ReplayFast.packedGroup 6 0x31602785eb0b92596c1e38003018a145460d811105064bec4ea40c5805e000cb2796ff1f51030e09c807c816f44d479c825d214102260279697229101ee685810b092501d627584e5091d012e027901c808b1754022823e807f0c84014804b26ee0c84014804b0f92189c6e282912f92005416e8cc907321b3410f803f28de49ac1788ae9219d012e19097c92bb900a619084fd018600bc19081530b96005403a80290096091403d8277011101ee3e485250dca172c9468445062a01ecaf2404b8dca02dc025402980ea0c84017815327320b5c01440c3805e0c840a9801503ee01d4574979d016f1b943e485cb0a4a0c5460f95e506a201ee0098399052901d63e48069064200bc0a985cb049e5d544fb827907320b142d24069805e0c840a9939b005e0c840a985cb0f924d440998127276601a412797552f12187c4fb83fd066e081413c85a503da013c1f24069805e0c840a986e5024e47ac176804a80b3524402c4065a9420422030c2852805016e8b582691e71015e00790ba807f16141b08d130aaa1cd4061401380060a449bb803f002619d475182912eca1f240848709183e02f47f5843b040207e41b4805b02a500fe06e800305224ddc33a89512eca5d4401f87c908b60424389858d06c213b42708737183e01a418480572a9636b4a53834080af0e6452b9611059e0a0c881895907822e9201fc00300261b3402b85e50cea4d7c01f84e708b500fe01f84eb00d100fe75185e50f92042438484dd0e6e307c05b8347007e507202bc003009b0a449bb404387020b6c055403f807a092c05e843a806f1c8469d86e52ba5004e06e87c9002600dc01f8043039a070c1218799009a054ca08979309aa0182026c2910f921c7c34040438026079c3e480dd007e034401b82912a960dec04e80fb2e3201d403984dd2cf6146ca08816702a60e041728af2807f1b84062804d2a95004e00982910f92037427384dd09d6020ca08818f0d01004e14880dd007e004c0088dad00ae5cfc3e48011018a05dca3f9765002a1a04ae6871f2a62307c0a9810d06a2173a01fc03f0f920374b9f80c502ee01ec02185e526b61c7ca9795cd02a60d6410585ce80871f2401f973f2c5d00fe14880dd008600fc01d80452a960b240e881530686011401d87c90e2e1de406c84e100c90366278858d08a61e240b840d7a7325c02068c2ad038103163cb86e301a102fe01a843a817b05dc60f82be81672dec380403794a600dcaa640ad8a921584988823b0a1a058a04ac3010e26379c04a84b70976283c05680b316aa13f411884e9095a17240b7817f0b8e190c06e9791092a0bbc22181af006a02f421892a302ca02fc0fe86790522145c4aa8441027e299205fc44301ba552c14a40bd8e26379c04a84b70976283c05680b316aa13f427485c90c8602f406e867912aa110429787b6817b379c1778713012a12dc25d8b5509fa08c425680bd018a44e4897913d223644dc80e912d0b5e03e444740bd9bce2d5438984fd046231d4af140b396aa13f4118817f18ea17242e380dd17c25e445fe81e3302652dc0ef8d43266a396457a840d05060aa4af1828302be2752056c6cf012b2d5406e8713141e13f45f082a7031a190c2e385c9033205fc26293d32e0e00e40d181ae811b1c4c4418b092e8a0daa045c5b127e901960a7845a804f2f5c12840018002009a02cc001104d005602780150006073a00ac23900b20e7c03281b10e7a069400a8117052a56a46c4846524ba022a00ac39f044e04b49c68239011a02b400a81c92d3a0e7c046812d044e4e34056801503920d9404b4015a4e2089c00a81df02c6152c2a9876325e20afc203859f0b4642241778095099e18ca056c39f00ca089c096938d015a077c00183ef063102b611c839f03925a740e480150322587c09693d3012f01fc5c2408d8d960052045c04f22c6454c8b685511f690226151823e802b0e7400a8003039e411c096974d015625040eb4015800601940b48015073a02ac14892eb14420a0c0e481d307160224187928d075e1f0c3e082652e8a0302044c29125d6074c0e48065039e06bc5404015873a0194044820103f2081c00a808b0156077c16a90890166016430e80c0811701c41ce81d52c421e1401e943a802b022403881f904020e74032801503aa049c172977b0f0a422418f401586760ce4044807103f208041ce81b10156077c16a854b0aa6005401f9368811302240458097039d022e19c827d01324bac93982c881130534164829125d5019604d806480ff2e4c991970c80cb08a402981b101bd0186213816280ab191c864973d02a5008e8eb8a5e803f12b45934001803e00044e280228003008c00f80011ce21c4c72180551cfe0c0409a8e1f19c202f473b84b70281007e05680611cb6007c01183011c36393403f80011c86022c72a81b91bd635f414182911a9e398c2fb85a70cbe1d4430d88f92add01860328001003e008c05f813501b212dc0308e711b1a02240468ea10d361334ab98e8701ae0a447574061804612dc000801f011633846c1808d1ce6018406d8e6d01ae39fa06cc065017e03641338d9681b3019405f85ab015a008c1808001026a03646708e1f1be2056c25281b930a9036600f80d90506497a06cc0c100461754a0880451c32095205fc065015a007c01183010002)))) (q (q (ReplayFast.packedGroup 6 0x102c06081fd0cee0254017867905fa1e5c3988dd10a22307ca779799302e0482012c0dd028e054a011c10d0116014c011872d01b24ca45a48025064a57747608aee804b022c06e85730a46043401680230162297c9948b49171a013c06c8107087a009443288b301c21b3c60d83d10172043c25f846708f2131c5c340b9821a15cc083843d0116008c291802d0162036406e8a5f26522d24070981b0806306c367804f171a009443288152f9e2e1c23c83e1025612fa011c0230163022c2b98107016210f49aa402d811604342b98107087a02e40cb81171836606c2018229005a014c27883a50162052c15d811a822f15cc291810d011602e40cb80530f32357c08b848309e1046e11481a90899045e114810701620d4c1d240b994be14cc5c2408b821a15cc0838523087a497405c8117170a14cc04541178e5a1914a57811708021b0c9e7819925ed045e3e1862b0ee102e62b9810724ba191408685750aee148c21e8b910a6a14c452f8b85022e2e1c08d80b907a204a44668321009e2d241dc8865102a22cca198aef06720472094c3d10642065c027822316920ee44328815116650cc577811d044e04bca048a1d005a050a08ec32113da5e14a0c40b9887a041c92e81970c8a10e440281f901723af40a6411b887a041c92e81170c8a04a408e811b087204d4716411d887a041c92e81170252065c3228139023905360ee8143826a2b9a09cc117032e50441f1815302722fcc1d993788273065c97794351ecd04a63228129211238b4500811b07c6100c75e411d8872047409ac1f91a8652f492482932bc90476322843903f202e45dc81dc823734cca088152822f191423c8d670f2e3b6428c410d8a4e2e24294808a821733ac37686e9306504164e48fb88203013c7ab40f9820e004207ac465002103c689e8f33225e44cc2fa97ee81cb1f2c6d240df92b6021e17387c90bca0a9c5f0805d05fa1c4c38480870cea04240d98c1f01be083c0b68c4c81bf0f240d180e6810f021c05ec04f0021021e2f282e700ba13943848be10f9210f406f8645017a021a06fc2e700ba13b422040d78c8e190c3228aed2cf103560278f32819705f424840bfac3206aa045c01514bd01e6aea973d087101a606b923080b7013c8a5403b8e221d8c5384035807602fa008c07922a6016c24a80e50022022c8b784a322d212a481380d5006a1c6438f84e504da44d4b8c80692cb500d603c915300b612540728011011645bc25191690952409c01a8f3900362ff42f7979126fa33e432a850722c607f4065916c81171c4c507818d27a606642f7401180b6035403c849501ca004408092db204e022cbc891532e8e12a48b78a1f06d5035601a805b00f2125406a81050202022c27784f50466000c0c2408b81ca1c4c04540d580f2125402d8aeb01ca00d424786a317fa35ac084871f00a900462e484cd2a620f9c008848f0d462ff40b981088117409c03c881922dd01e60728079204e00d479c91530036022c379871322de16c407c82ed10ea55d4890408b811601e40239026811701e417c902680f300d479c807902b6000c89a407981aa1c3c01a8f39003201e4177811b01e2448203cc05b006a03d48b580df006a3ce400c916f01f221bc3ec80f522d6454c02d915f2ae2448403c8aeb13de130427292d52736428203cc035021e03d48b5916f01aa1c3c47e8f390032016c2559169011603bc001913511821bcc27584e7023201e435b89f3037215fa06ac875006a3ce400c80d522de03e6bf6915281bf6014bc1819481ab0bec01a819b01c9016e01a805b22de03d48b587130191022e08d902680b7459c34786ab00b600d479c915301ea006c8b580df204e12e4355849505fe022c8a2405b80b645bc06a9027006a459c8a9849d05f244d479c801b0d1e5fb4b8d886f01d20cac5b580f8811745bc8a985b122d23c843f1808a80b7459c02d83031b6e409a02dc00322ce00d479c913500b6097418187132142409c8a9815b05de4e541819027226a448434a8def06020c1c5e1836681cb039401acb5505fa409c01a816d06fd03e6176912081eb1764072c00300b644d206fc03522de000c8a99167093e03cc79c801d226900d601a916700f645bc8a980f3083200ba01ac03500f71c4c04a85ee806b372c5aa913505ce043c8a9916f09525e8c221802f249a010c626803506ce2ff457a82730956137ca1f807b22a9036e24a8ba126fa0f9206cc05313d9035e0178053050a0a9c30140d1a09a5fe496940c582120a6205bc7190e1202f2051c981130625f44b697cd129d01263e785d680871c4c00180b7005e31d405180dd054e1f242f282fd0e1203140248173008503163e480d729d601d46454043816e00bc221803504e613ac17e84e509da028c06e82a70f92000c0248043091a2bac2848441009e5d1c8aa404980061a1414782c48087028c06e80b717c2168c1538fc905fa010c13f802f09d61b24276800318ea60fc92680492e6235445a482e9052a4bec062841d1ffe095c5ca40c5a4fa27541918b07161625841dd8b0e816f028c0018152814702dc17e80c509da014c92e83450146409c38980c5068a028c276805324ba454c01082a702aa35ac379916f0b622ca403a9166816f03141a280a309da000c029925d016d028e029965b00062454051897f13b5) (q (ReplayFast.packedGroup 6 0x1eec054843d00a626a46e6858111a6235448c8901009e10f40548b650bc202cc3c389048183022405a8095018e10f4029832129ea034c6e68053087a031c04a80b501120c84a7a80d3015226a43dd82e70b02235448080e1279a0cd44cf8b81056e03044e08381019503864d9811d13d1034e1608331065e3ba484693fc819718dc1a487bb087a16045ea88cf04be20e445c82a127ce0a740f5826b1242570ca058b5e818339e4468890f103a14d41b987d5030e1c940c4925727524d1c30b80850efe1714aa440b5806e034406e8095018e10f40298b0d016a03040699691152a59fc2c140c196fe306456b82b30b0502d602980dd135628acb4889e6812b034401b809501522d4204ac0c7012a0b0402980a911fe26a421e80dd016a2ec49fb40b580a602a44d488ff2dc21e0c3178637016a2b44a169403168209ac5e88a90816b014c05488ff087a27ea04ac0dd01522eba01bc03701130b9c31e8bbb0152018621e810c80ab000c02a40378006038405480dd011200dc06097e1047249b4084872f0e5a1c243e0967b052e5dfcab182f3052900de26e80e10d960374a08975b0f8202a401b8061016a0252044c7c101c21b2c1cd80cb02ee1cbc39698430152005407594e7011103ae00a80a900a608e407e40d381ba2d4a054c00301d6034c58d845505ce10f402980dd246227b455c8b8316922e34054821d01fe5bfc08d85d90bbe482c432886910c2138440a889710722e1ca0993e71d5a04ec11e826100de0e9ca0f8b3f02ba069c1f940ffa462014c06e89ed15722d245c68637301903ae069823705ce5202069c003009e034c58d845505ce014cb7f8f3301d60984bc9909a81d7014c1738b1b01d6034c2ec96ff225e03742c284e722721ebc4f68b49171a2e1409d87bd094a01f2069cb1b00a6013c06996ff2275034e02780eb01a608dc06e8d6b0b0a138403d84e7056203e61f28b8481d72c6c02780dd0bde014caee922a81cf12bcc1397970679034600194f481931a9444a932481775a5c01840a7854e06bc5f081a281470344025407b8e2601ec064408d8a4a27da03cca81251901d61c2966e80cb19d40324067871251c202ad0cb192d014621e8024807b4e6c9ac87c9135e4e64292402580061a0c016868300ce31e402a868702a6009475a807529d6175403c923100a200f421c8ecd05da2a0203cc5d50f9e52ac1238051020e578c8ed82671eb101d6341806718f2015434387cf004a18ac06e8291051e04a40518eb90efa578a02ac15327321df4baa40258d063ad427692b3023e43f434e802500a9019e75a802f0006019c959811f21fa1a7402a4067800600bc34180dd05220a3c5e195dd1c9d01463e780f8807b093401e8078807700ec407811909520084033805101fe0454075849f092a052c03d816d00ea46bc85982fb04be461203ac07b27a6039c05d91248077203c08c84a90042019c02880ff093e12540a5814d00763d2c03a8de7235e099c89140759e9642cc13091af011a1c4c0a982f7028100ee010880f00ce052c08c8495022a03ac02884a901fe05349e98507164e1a6c01d84cf05f605dc95a934f188e4e64b9e808d029e01d427080a706c229720a7ca710a96297a0a6cf4d05f6461c131912480a30bbc407811900a2043c027927c80a30534010880f022a00240058119095212543ff87f3106e5acc0a7829105060b8c0aa80511e863cbc2fb8271056e11a2028c4a9004201440ab90ff227e17dc15a827082af16bc27d84a90042043c13192a721e645942278d1882ab12a40878f892e3a098c8f7414f89520084a318efb00a23ef417182631ec10536010880f022a002c08c84a9092a052c3ff8837029a5acc0a794631fde039e28480e6829f12545758283051a1dec0b69370829b12a424f810f249600bc173817f02da06bc86e820128c62a9414183a124fa44542bc923a8297129408c409181220b9c5e3805c812305b40488149808617ba0a3c21d116a38f20a1d7131e7d04e627387cb069a1c8205fc5870b1205dc28380be815b13e4c0280ad097d032e11c81fa817f02fc065413586621784c0583b90f0e1bea097c39b228d04ae190803f025304b41c14121a96e0fbca6b411d8f6a292a073c0e7005d02be10980ae80d312b4034411b8f7a17fa08bc9e526b10436027869881b3013c97140b98b5611d2058c4fd0bdd025e1d88666812b1f043ca408b855a2bc2034c207075900d61698316805b00bc566802f00a6060c0168069006a13b42328627011500d601a802f00a605b45f080690306025433c8ca52bc502560b685ef0181022e04392d680d3013c017805302fe06bc5f0828f02f2060c016830502da0a141488035002201a43138df5033e07f496b95e280d300bc0bc818300a600b4080806924fa101492e406989560c3201ac02f02f2060c016804b05220a3c0b6815500d244fc8978faf225a16c4254860a805b01ec00240258c5600bc0c18095004a0b7431380dd17c20254012816d14e25cec20d8eb509de1b1c505402582da00bc221808b005a19cc0c1845b004a00d2016c08b044a00bc0b684e9005a0522045c2e7005e05b423284e9069a00b6173801517c20274a0d805d02f20a9c362876b0c56603c00a87610ed200b4232845f09c652e424782b9012d00b6c0b925d134d00960a98605004a) (ReplayFast.packedGroup 6 0x191c141811100f102ce04e8147007d01d61198145006a061201cc7bd16e100d60bd801789c608cc01c812309da05ac05985850b0e059400b811d0c12167c2d182ad02b21bc401a8117017900d62cf86091c5a1004a088034802f13b409884e30072005c63c8b49170a05a40678b87171e04543dc8074802f0594059858509da048c02783c5002e045c0084017809e138c8448017250e50443cf813f245502ce059816589da011a059c0b302ca13b409881690606482c0b3416998f24dfa0b3cc09170902ce27184ed02622bac09180b31d9a05941e295e282cb13b4091813109c600e452f8b8502ce123400f88c50b4605a40b2862917222e3c29b8b4e82d3138cba79147022a2d220b3c131170a0c0c17a40a381462e1206dc39b00ab0154365804f0d7e036c3bc939f0f821c240bb872d078e35ac93680230b0a00441db8ad3022d036e9cf87c10e1205dc39686bf1ad6013c365813b0432139c06d8b84806f00dc8e240e181c22eb2045c2ad0115059602895828243014409040b38f3e02ca0afc05106f90576028975e82b3014433f415780a21a020aac0510d2d01a60fb8068829f0144650414d80a25d8a0a5c0512bc90076254801c828f04b418c41418952615209dc051009e008a021d75b008503d684180f5205904d619086ae815357c441f80a909e904ae071941c82430be4090871905fa054c34287990c8e00f2090c2fd10c5047ea08809301fd047661c89cd04e903d69c880108047008c07a411580460452060c023018102b601180ac817f008c05f411b80462db2041c0230105045e01182ae81ef008c07b404180460102088c02302d1043601197fc8213008cbc2410780464e12075c0232f0d038e011954a81bf008ca9040dd804636b204ec0230139033e0118974814b008c4c8409b8046117a04bc02312d102564b780238006008a01bc05b04d20122011d4f5006e025c02780a51716008c0df403785ce00dc071829101360a0c088804f02124cc4173912d13ea0252029c0531709029ea79851e814301441f54005800a00ba032c4a517090016002817f030605e40b686c9189a019417381af00f617bc2f6808701d6190c2e380dd0cfa396405080cf0e5e029a06ec0eb05ce02f4ba181068143171c321807b0cfa3964067819f266a0e04055406582da037c021405d806e0b2a024c04f1e6900ae015801501ba552c001895100b900ae0128c6300560144024836080bb110c460402b80a20e6c3bc848100f64a02014c399045a065c2a2802903be04cca5f4029873207840ef961104220c72006d5f91692000c00686f30f7200a405e809700ba25d45c5845309c600aa02ec00d07621bcc9bf809700ba013c7d4400d812e25d4006806b010e0282006c00d005202f4032809700ba028602789ed00db0cbc9e14065a85e0b1c5c784ed14ce13b4027805119662cac2448bb300ca325a006c0970dca25d45c78029017a00342298b8a80d7051408d400d8dca1ee400686ef012e00ae1d8937f01fe045c2748114801b025c05e810d0dca0ec49bf86ef09ee114c05087b9172201743cb86d3009e0c1c028858509ea125403681a5023a250c4bc821d027614840a38e3d00fa1aac56e802b10ca2184aab80190a0622cc42689670bba0db4a80872506ae0d54035800c823b013c1108e830d560e6428140a1809e025c4c08bb7270a02845cc406d87624dfc27b80bd0b0a2e3c1d8809700da013c0288e8317221aacbac410d8dca1bbc27b879700a2161453984f48053013c3df8029076202f4190937f00ca5f9a014c10d0052051408e83210237021cb5740298762013c08d810d172215cc02787c90dca047419080290e421b34a0084f106e2585c19789d0823b013c3df410d8ae60ec4086411ba6fe1efa08bc03909d22e141d8937f171e2e1c03ac221009e0ee4434885f00a253b4355862900ea0dbc5928929171104560278b8517222e3c4ba86b1170d03d692e80f482130b9c01b828d01c503f6aee80e5219d018e57d89bc8003018c2d7800107e5021e0b680dd1a620a9c096822702420014626808700f62ff416f83c8819f05dc62d850f019d021e04380fc81ff041c22d80bc81fb03ac0288f0281d7037407584ed00b903ae07e80dd01d62ff4153805d02f2138c274807b0096123c8f18b8481d703ac01240fd81d60f143e7805101ba017427695e302de2da434240eb9a6205e4274804f170a13442c28d3109d205e42718b85009e03ac593807e81d7037415340e180a24b42069c051052903460288684806b00d416640cb86622e3a028c0030c4e01443388677018a00b43cb81531182045c2e582ab088a0a149f5405180a20a3c01680cb0256000c5e1862b009e004433c8a4f0dce3cd2065c291050a0a3c31580bd00062f0c33c804f225e44ec89690e51f5e16ac0318b9116920dd41f940c78f9a0042060c96d065e250a05ac22b006102ce3c784cf058502a6af88aeb2ee1025e01b80bc812b013c8978f33227a5fc4872408b81164ada044c01b079901862ab922d0abd014e4f6811314bd00de0018037015201841c8843d01b100de030803700a603742f783910511018604480a929ba031c0304089812a031c054843d00a6037405a87bb0112030406889a901660b0404b979f10ce24040658583026a19a408e874b136d032e05494c08167))) (q (ReplayFast.packedGroup 6 0x5dc0de8c4725ea02147a9826b00420a7cb048a9c8073297c089804f0071018e018854d170a013c0d88a5f01b60e6c29180250206018c4f68113265e00e65a4969702c2006c052818b0071018e1cd87c50ee6040c018854d170a06c4b2b84e32d2e394c01a80b480631f140d894b1302e0e6c0339641278a27b452f8b852d2e044c1818030804b135c3e285430b1e07e40fa88a1025e1dac0318403009e009400840638e5a1dd43bb86c5114e56b4326823508710066331801880c3056c0a0405f9dfe09a4816405d89da00fa013c02d004e010e027800302760f1414882850086017489d912f1f5e43942d58c1c80bb025406084ed0195010e1488011000604ec1e29349008613b4b7f40438022000c14893490276000c1e282910196010c0828094801b00345c64059801a04e2028c00d2eb5013600687b2809300348374043801a1f4a01ec00d2415008e0068d6a80430034a81401f801a17ba00ec00d0135006e0068be8803319740074015801a541a004c019051a007c3678283002a038c491804f00062efcb4b80088033013c02180090522003c00f84950506044400c89630e9a401c2fb9021003a006c0028efe8033010c02680090522003c00f849505060a3400c802321e645742fb8021287a00740068021092a4cfc43988f310de21ec94285af21e617dc01e916500de341c1fd8a5f081e153c06f80c6807b148c04283f100ee374408694d10a9e00f41b88003071e2d2200ec5af0039008e026829100860024024828d0506007c00c8023013201dc006800f0e9a43a42d680190a4602148a880510ab64cbc5b387b314be3afc6194051a1d24544007874d0b5a13ec93f4049851a0a0c00f804d0522010c0048019001e1d340248bbc8047003404e854f0045012600685f10bee17d48758077081615040114019801e00642cd85f721d243cc8778021306d00661e0800f092a00648ae85af0042007695c933e8033001400784950b5a2ef48ab8f370372188447b880d0232056c171912e80130a44007801f05060a340888031229e439c2fb801900b6450400483c1177900260068003225a439c0888031092a024429191411ae60214024815b0b5a022400e814110de002c00480ed01de4a1471d87ed013e085402c4019801a0a44007828d0506439c2fb8111006200140248019228202e4008805d001e0f0495d404d82220a340558043809a007c17782fb092a0a0c146829102220274071810d00be01c4039804f00864cbc92683bd077e07dc3c7878d0636029c129852f0ab640ac89291391e7a284485240438d9a010c00684e90045010e0078a71096e010a026c01f05f60a341488111013212dc002804f001e0e3c366814714e2010eaee912d009644e489b912f01e60f6200fc04f001a007c011403d966a025c06480cd165e4fa4551401f970a010c146803d022201fc02684e12e92007c3c480dc809b00f4146829114e2005424087c528ba037410d4043800a00342c2803d00860a349978283052204445c6807b0022003c09280f502861974b87915921e20bec54985af208617dc0f297ef10f2056cae0803a808700f4148800f0222003403d84ed0b0a138c0088b8d0cba5c3c42a84b08083013c01fc00d004500f6006804f004600f4027828d02221e245c2927d072e0f2201ecb85009e0a0c1468291022200f43bc824103f6241c93e8a9301ba0274881803f00c25a5a01fc00d24fa1344bdd80be807b04441468283009e00f45d0890724fa02ac685855f13e25a5a01eca932b8615741da402b8056000c023402b801a010a009c00d0025009e006975b029100960068116802f003402e401389ce008a007c003001a00147a0913d04d209748bf975b21510036001800502a6003400980ff1f0600f40074013800a003c1e285850b1a004c06a810909d2005c5c280a3030a01a46b14013adfe13b403a95e2801f0034002800f086e03fc1e2802b001a003c21b80ff0f9e001403a80e0801f00140a9400d800a000c0a98013001e107caea814d001a04849379411085a01ec00180050c8a4faca2a81550296057401395a8801f004c001800d0126108c2e580050c8a003c9f580810049003e00680130b96000c0028645283a003c012c0b711810036009864502ae00943e887c900265dcc21e800d2bc6036201ec43d001900ae0848b4913da0cbc06a401380064a6c009800502a6035c01582ff0b9627dc97c80ff0f9e2f0404680b080274a6c00980d28057055c3e780fe804f52ac12395cd300a02b4303938309be4fb2009c013088e02740098003010d004e001802700261f24068802b0f32191c01e815280570134013c0510caa009c24a803f01aa013c89e802b00ee44ccb92912e805700ac357809c807f00fc0a9802b004e137c274941101fe020c75180b2807f0094015802702a6137c274811e8057054c9cd804f004a10f40a9802b01420034baa402b89ee054c0138495098200ac14185ce8057009421e8051001a018c06a912f227a44ec89885af1aca0222013c03f004e00aca9f802700d600fc07d804f00825d44aee4041a25e012c0329138807f01ac01f810901a9009e0a9806b0296053c27c87cf160a009c007809d0082512a035c07914b64e0c0358153025601e452d8153270601ac012843d01c60034126406b80d6089c132815280f3) (q (ReplayFast.packedGroup 5 0x2c00f8036802306d4024400f80160e3c0104007800e0004027800b003e00140048003001e4564816805b230244ec7dc8f3f0b6206d4030400f801e0014006804f0052005c008400f80120004027800b28de3edc024400185fe013c147800b003e0db4007803d0001002e003800b00f6002c38b8005009e0064027800500161c5c00a87070d962e44b278301169200dc1ba801300b204ea00cc05f009500568ac90d11e6d004e00586cb17220034027800f0c2e593c5a48009000a410c43c87ff007601b4197808f1f5d002e0038003009e0174b27804f00162e14332927d219e02a402880e50081002e0278012800300240028d9b00b60a048ac8fb9205a3cfc00090f0800f013c005803d000d002e01f801509da00ba003c005000e00548bc800b0276006c17f8b9100b60c0c3a791808017005400391590222003c2d7801d10ea23f41769127001e16bc8bc82ff06060f048c084a31509001e00a803f0b0a000c005913b004e003c00882ed224e001c8ac400b807e1614008802700320032003c1111f72001479f85af30a20074003800b10de314c074832925160c0c8c0401d83024c247724015802a00cc01f401580f60054001813b005a0f1402386f309da13842738022802b00fc00a807b078a007401a802b00621384273802501f100c600295dd2eb203c2015c01b002a0f14002802b009a2d2401a89ed0b161634028810f0842108c06287970c1a022c0b1813700fa0bb40188c3b15c5007600e802a8067161401540318de6597427084e7000601ec01585850047008c9b683e502363d0c79b8f331e760ff4183891305da3cc2017c3030006139c3e5965d01ce03f4bf28b84805310f42ec8043003100964b9971880430084aee816d026900860148321004257c426f891a80430c8401280290732008427b40298642009401483990642246c27c84f5045a1e24af883df16fa22c40224029864204b40998127123613e427a822d00521bbcaf8815116fa015c2ea947f0065009600286ae80430024860401b80361614001839b04721de4181802509c60e6c998823928e200840d8802e804b0024012803507360402012c39b00aa0092017c0530175009627a80218d9e08e42a6964080371f1400d80db0042605c0af800500850086017801b01b6007c021401b8362036c52f80630d56006cb2b8b49015e2e3c37f800c803700c403187590a9a2e140d88a5f01b60e6c29180250f8a27b4075813d0072008400d810b0006599a00dcb4900361ef45c289ed0226013c48d80c3160500865a481130d8a1aac02783331c7a1ee4741886910c25a3403e86d30f0e208441c81ef03d2) (ReplayFast.packedGroup 2 0x2780070016007c000800d00b60014004830300063cfc7dc902d227606d400780f714d62b34b82400d801a0004003800b003e001400483030006004c2f08019002203547d78107036a04a40244011801609a400780111dc9004e00180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39511 : (runProg 6 (evenMask 217) (s39511,get4 s39511 0) p39511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h82 h86 h88 h90 h100 h102 h108
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u20 := (R (R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100) u102 102)
  have u98 := (R (R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102) u114 114)
  have good : Claims4 f s39511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z7065,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R Z5024 u38 38) u102 102),Z7714,(R u79 Z748 79)⟩,⟨Z1911,Z5843,Z1911,Z1911⟩,⟨(R u113 Z2727 113),Z6478,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3647,Z7155,(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5173,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2116,(R Z6046 u88 88),Z2116,Z2116⟩,⟨(R Z2907 u88 88),Z6596,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R Z7434 u98 98),(R u65 Z441 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z5622 u38 38) u102 102),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2318,Z6162,Z2318,Z2318⟩,⟨(R Z3096 u44 44),Z6735,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4866 u36 36) u100 100),(R Z7565 u88 88),(R u108 Z610 108)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5752,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2478,(R Z6366 u88 88),Z2478,Z2478⟩,⟨(R u63 Z3235 63),Z6873,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R (R Z7085 u88 88) u98 98),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),Z5050,(R Z7751 u98 98),(R u15 Z766 15)⟩,⟨Z2006,Z5890,Z2006,Z2006⟩,⟨(R (R Z2778 u22 22) u38 38),Z6500,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3696,(R Z7313 u88 88),(R u15 Z309 15)⟩,⟨Z1154,(R (R Z5444 u36 36) u100 100),Z1154,Z1154⟩,⟨Z2146,Z6080,Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6631,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z486,Z3866,(R Z7494 u88 88),Z486⟩,⟨Z1394,Z5661,Z1394,Z1394⟩,⟨Z2347,Z6260,Z2347,Z2347⟩,⟨Z3119,Z6778,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z660 79),Z4910,(R Z7596 u98 98),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5771 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6394 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),Z6899,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,Z7104,(R u65 Z128 65)⟩,⟨(R u20 Z926 20),(R (R Z5117 u36 36) u100 100),Z7819,(R u20 Z926 20)⟩,⟨Z2039,Z5978,Z2039,Z2039⟩,⟨(R u127 Z2834 127),(R Z6534 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z354,Z3741,Z7340,Z354⟩,⟨(R u20 Z1200 20),(R (R Z5471 u36 36) u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2189,(R Z6114 u88 88),Z2189,Z2189⟩,⟨(R u90 Z2995 90),Z6672,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4740,(R (R Z7512 u88 88) u98 98),(R u79 Z539 79)⟩,⟨(R u90 Z1433 90),Z5703,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2375,(R Z6296 u88 88),Z2375,Z2375⟩,⟨Z3184,(R Z6804 u88 88),Z3184,Z3184⟩⟩,⟨⟨Z695,Z4983,Z7637,Z695⟩,⟨Z1655,(R (R Z5794 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2608 49),Z6416,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3291 127),Z6968,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3614,(R Z7128 u98 98),(R u1 Z195 1)⟩,⟨(R u20 Z980 20),(R (R Z5149 u36 36) u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2080 u102 102),Z6008,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2875,(R Z6562 u98 98),Z2875,Z2875⟩⟩,⟨⟨Z401,Z3769,Z7396,Z401⟩,⟨(R u90 Z1315 90),Z5597,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2274 108),Z6135,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3049 127),Z6713,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4831,(R Z7538 u88 88),(R Z588 u44 44)⟩,⟨Z1493,(R (R Z5721 u38 38) u102 102),Z1493,Z1493⟩,⟨Z2401,Z6344,Z2401,Z2401⟩,⟨Z3214,Z6828,Z3214,Z3214⟩⟩,⟨⟨Z721,Z5005,Z7675,Z721⟩,⟨Z1809,(R (R Z5810 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u20 Z2665 20),Z6446,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3323,(R Z6997 u98 98),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3415,Z7069,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R (R Z5028 u38 38) u102 102),Z7727,(R u79 Z752 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z5849,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2738 113),Z6483,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3663,Z7160,(R Z268 u22 22)⟩,⟨(R u86 Z1111 86),Z5183,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2128,Z6054,Z2128,Z2128⟩,⟨(R Z2911 u88 88),Z6607,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3842,(R Z7444 u98 98),(R u65 Z450 65)⟩,⟨Z1343,Z5626,Z1343,Z1343⟩,⟨Z2328,Z6168,Z2328,Z2328⟩,⟨(R u108 Z3105 108),Z6740,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4870 u38 38) u102 102),Z7577,(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u108 Z2493 108),(R Z6372 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3242 63),Z6883,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R Z7089 u88 88),(R u1 Z91 1)⟩,⟨(R u79 Z786 79),Z5054,(R Z7757 u98 98),(R u79 Z786 79)⟩,⟨Z2013,Z5942,Z2013,Z2013⟩,⟨(R u86 Z2788 86),Z6512,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3703,(R Z7318 u88 88),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),Z5451,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,Z6091,Z2156,Z2156⟩,⟨Z2961,Z6640,Z2961,Z2961⟩⟩,⟨⟨Z492,Z3875,(R Z7499 u88 88),Z492⟩,⟨(R u20 Z1402 20),(R (R Z5667 u36 36) u100 100),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2352,Z6272,Z2352,Z2352⟩,⟨(R u127 Z3151 127),(R Z6783 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z677,Z4917,Z7612,Z677⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5775 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6399 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3262 127),Z6929,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z141,Z3578,Z7111,Z141⟩,⟨Z962,(R (R Z5129 u38 38) u102 102),Z7837,Z962⟩,⟨(R (R Z2052 u36 36) u38 38),Z5985,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),(R Z6539 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z369,Z3747,Z7349,Z369⟩,⟨Z1251,(R (R Z5479 u38 38) u102 102),Z1251,Z1251⟩,⟨(R Z2212 u44 44),Z6120,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3003,Z6695,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z550 79),Z4749,(R Z7518 u88 88),(R u79 Z550 79)⟩,⟨Z1447,(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),Z1447,Z1447⟩,⟨Z2381,Z6304,Z2381,Z2381⟩,⟨Z3191,Z6811,Z3191,Z3191⟩⟩,⟨⟨Z706,Z4988,Z7642,Z706⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R Z5798 u38 38) u102 102),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2623 113),Z6424,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),Z6979,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3618,(R Z7133 u98 98),(R u1 Z207 1)⟩,⟨(R u20 Z990 20),(R (R Z5154 u36 36) u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2084,Z6018,Z2084,Z2084⟩,⟨Z2882,(R Z6567 u98 98),Z2882,Z2882⟩⟩,⟨⟨(R Z405 u88 88),Z3793,(R (R Z7401 u88 88) u98 98),(R Z405 u88 88)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5603,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u108 Z2281 108),Z6140,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3057 127),Z6719,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z593,(R (R Z4840 u38 38) u102 102),(R Z7548 u88 88),Z593⟩,⟨Z1497,Z5726,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,Z6836,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z731 15),Z5010,Z7684,(R u15 Z731 15)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z5814 u38 38) u102 102),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6454 u98 98),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3327,Z7018,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,Z7074,(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z5035,(R Z7733 u98 98),(R u79 Z757 79)⟩,⟨Z1978,Z5865,Z1978,Z1978⟩,⟨(R u113 Z2745 113),Z6488,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3670,Z7170,(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5188,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z2134 u97 97),(R Z6061 u98 98),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2921 49),Z6618,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z460,Z3848,(R Z7450 u98 98),Z460⟩,⟨Z1375,Z5638,Z1375,Z1375⟩,⟨Z2338,Z6244,Z2338,Z2338⟩,⟨(R u108 Z3109 108),Z6745,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4874 u38 38) u102 102),Z7582,(R u79 Z645 79)⟩,⟨(R u90 Z1539 90),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2509 49),(R Z6379 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z6888,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,(R Z7094 u88 88),(R u1 Z103 1)⟩,⟨(R u79 Z790 79),Z5091,(R Z7765 u98 98),(R u79 Z790 79)⟩,⟨Z2022,Z5959,Z2022,Z2022⟩,⟨(R u63 Z2808 63),Z6523,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3718,Z7325,(R u79 Z335 79)⟩,⟨Z1181,Z5457,Z1181,Z1181⟩,⟨Z2168,Z6098,Z2168,Z2168⟩,⟨Z2977,Z6652,Z2977,Z2977⟩⟩,⟨⟨(R u90 Z501 90),Z3881,(R Z7503 u88 88),(R u90 Z501 90)⟩,⟨(R u20 Z1412 20),(R (R Z5673 u38 38) u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2360,Z6284,Z2360,Z2360⟩,⟨(R u127 Z3162 127),(R Z6793 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z684,Z4953,Z7621,Z684⟩,⟨Z1606,(R (R Z5784 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6405,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),(R Z6948 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3593,Z7117,(R Z163 u36 36)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5138 u36 36) u100 100),Z7850,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5991 u98 98),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),(R Z6547 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z380,Z3759,(R Z7359 u98 98),Z380⟩,⟨(R (R Z1260 u17 17) u26 26),Z5504,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 Z2219 108),Z6125,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3012 u114 114),Z6702,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4759 u38 38) u102 102),(R (R Z7523 u88 88) u98 98),(R u79 Z557 79)⟩,⟨Z1464,(R (R Z5713 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2390,(R Z6312 u98 98),Z2390,Z2390⟩,⟨Z3197,Z6817,Z3197,Z3197⟩⟩,⟨⟨Z711,(R (R Z4992 u36 36) u100 100),(R Z7651 u98 98),Z711⟩,⟨Z1765,(R (R Z5802 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6436,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3299 127),Z6988,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3633,Z7137,(R u65 Z221 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5158 u38 38) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2105 u33 33),Z6026,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2886,Z6575,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z414 1),Z3811,(R Z7408 u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),(R (R Z5610 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6147,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3068,Z6724,Z3068,Z3068⟩⟩,⟨⟨(R u108 Z601 108),Z4852,(R Z7553 u88 88),(R u108 Z601 108)⟩,⟨Z1504,Z5736,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6356 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,(R Z6841 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5016 u36 36) u100 100),(R Z7688 u98 98),(R u15 Z737 15)⟩,⟨Z1871,Z5818,Z1871,Z1871⟩,⟨Z2700,Z6459,Z2700,Z2700⟩,⟨Z3355,Z7034,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3439,Z7079,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),Z5041,(R Z7745 u98 98),(R u15 Z762 15)⟩,⟨Z1990,Z5872,Z1990,Z1990⟩,⟨(R Z2774 u38 38),(R Z6494 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u86 Z281 86),Z3689,(R Z7307 u88 88),(R u86 Z281 86)⟩,⟨Z1130,Z5192,Z1130,Z1130⟩,⟨Z2142,Z6067,Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6623,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3860,Z7488,(R Z482 u26 26)⟩,⟨Z1389,(R (R Z5654 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2342,(R Z6254 u98 98),Z2342,Z2342⟩,⟨(R u108 Z3114 108),Z6767,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4901,(R Z7590 u98 98),(R u79 Z656 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5766 u36 36) u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2515 49),(R Z6388 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6894,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,Z7099,(R u65 Z117 65)⟩,⟨(R u79 Z794 79),Z5097,Z7796,(R u79 Z794 79)⟩,⟨Z2028,Z5968,Z2028,Z2028⟩,⟨(R u63 Z2823 63),Z6527,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3733,(R Z7333 u98 98),(R u79 Z344 79)⟩,⟨Z1190,(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),Z1190,Z1190⟩,⟨(R u108 Z2175 108),Z6107,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2989 u26 26),Z6664,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),Z3886,(R Z7508 u88 88),(R u15 Z518 15)⟩,⟨(R u90 Z1423 90),(R (R Z5678 u38 38) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2369 u38 38),Z6290,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3166 127),(R Z6799 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z4979,Z7631,Z690⟩,⟨Z1631,(R (R Z5789 u38 38) u102 102),Z1631,Z1631⟩,⟨(R u49 Z2597 49),(R Z6410 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3271 63),(R Z6956 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3601,Z7122,(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u20 Z976 20),Z5145,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2076,Z5999,Z2076,Z2076⟩,⟨Z2865,(R Z6558 u98 98),Z2865,Z2865⟩⟩,⟨⟨Z392,Z3763,Z7380,Z392⟩,⟨(R u90 Z1267 90),Z5587,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2241,(R Z6130 u98 98),Z2241,Z2241⟩,⟨(R u63 Z3025 63),Z6708,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z576,Z4806,(R (R Z7528 u88 88) u98 98),Z576⟩,⟨Z1471,(R (R Z5717 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2397,Z6336,Z2397,Z2397⟩,⟨Z3209,Z6822,Z3209,Z3209⟩⟩,⟨⟨Z717,Z5001,Z7669,Z717⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z5806 u38 38) u102 102),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2647,Z6441,Z2647,Z2647⟩,⟨Z3318,(R Z6992 u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3641,Z7148,(R u65 Z232 65)⟩,⟨(R u86 Z1053 86),(R (R Z5162 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2110,Z6032,Z2110,Z2110⟩,⟨Z2897,Z6588,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z426 1),Z3817,Z7421,(R u1 Z426 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5614 u36 36) u100 100),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6156,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3086,Z6729,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4862 u36 36) u100 100),(R Z7561 u88 88),(R u108 Z606 108)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5748,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2470,(R Z6360 u88 88),Z2470,Z2470⟩,⟨Z3228,(R Z6847 u98 98),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5020 u36 36) u100 100),(R Z7693 u98 98),(R u79 Z744 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z5827,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u49 Z2712 49),Z6464,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3375,Z7055,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,Z7066,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R (R Z5025 u38 38) u102 102),Z7715,(R u79 Z749 79)⟩,⟨Z1912,Z5844,Z1912,Z1912⟩,⟨(R u113 Z2731 113),Z6479,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3649,Z7156,Z244⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5174,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2121,(R Z6047 u88 88),Z2121,Z2121⟩,⟨(R Z2908 u88 88),Z6598,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,Z7436,(R u65 Z446 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5623 u38 38) u102 102),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2319,Z6163,Z2319,Z2319⟩,⟨(R Z3097 u44 44),Z6736,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4867 u36 36) u100 100),(R Z7566 u88 88),(R u108 Z611 108)⟩,⟨(R u90 Z1532 90),(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2479 u44 44),(R Z6367 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3238 63),Z6878,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z88,Z3458,(R Z7086 u88 88),Z88⟩,⟨(R u15 Z767 15),Z5051,(R Z7752 u98 98),(R u15 Z767 15)⟩,⟨Z2007,(R Z5915 u98 98),Z2007,Z2007⟩,⟨(R (R Z2779 u22 22) u38 38),Z6504,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3697,(R Z7314 u88 88),(R u15 Z315 15)⟩,⟨Z1167,(R (R Z5445 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2153,Z6087,Z2153,Z2153⟩,⟨(R u113 Z2955 113),Z6632,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3868,(R Z7495 u88 88),(R u90 Z488 90)⟩,⟨(R u20 Z1399 20),Z5662,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2348,Z6263,Z2348,Z2348⟩,⟨(R u63 Z3127 63),(R Z6779 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,(R (R Z4911 u36 36) u100 100),Z7603,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5772 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6395 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z6900,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,Z7106,(R u65 Z129 65)⟩,⟨Z937,Z5125,Z7829,Z937⟩,⟨Z2040,Z5979,Z2040,Z2040⟩,⟨(R u127 Z2837 127),(R Z6535 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z364,Z3742,Z7341,Z364⟩,⟨(R u20 Z1201 20),(R (R Z5474 u38 38) u102 102),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2203,(R Z6115 u88 88),Z2203,Z2203⟩,⟨Z2997,Z6690,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4741 u36 36) u100 100),(R Z7513 u88 88),(R u79 Z543 79)⟩,⟨(R u90 Z1436 90),Z5704,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2377,Z6298,Z2377,Z2377⟩,⟨Z3185,(R Z6805 u88 88),Z3185,Z3185⟩⟩,⟨⟨Z702,Z4984,Z7639,Z702⟩,⟨(R Z1656 u88 88),(R (R Z5795 u38 38) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),Z6418,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3292 127),Z6969,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3615,(R Z7129 u98 98),(R u1 Z200 1)⟩,⟨(R u20 Z987 20),(R (R Z5150 u36 36) u100 100),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z2081 u100 100),Z6014,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2878,(R Z6563 u98 98),Z2878,Z2878⟩⟩,⟨⟨(R Z402 u88 88),Z3771,Z7397,(R Z402 u88 88)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5598 u36 36) u100 100),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u108 Z2275 108),Z6136,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3050 127),Z6715,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4836,(R Z7539 u88 88),(R Z589 u44 44)⟩,⟨Z1494,(R (R Z5722 u38 38) u102 102),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6346,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,(R Z6829 u98 98),Z3215,Z3215⟩⟩,⟨⟨Z722,Z5007,Z7677,Z722⟩,⟨Z1810,(R (R Z5811 u38 38) u102 102),Z1810,Z1810⟩,⟨(R Z2668 u36 36),Z6448,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3324,(R Z6998 u98 98),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7071,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),Z5029,Z7729,(R u79 Z753 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z5853,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2739 113),Z6484,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3665,Z7162,(R Z269 u38 38)⟩,⟨(R u86 Z1112 86),Z5184,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2130 u97 97),Z6056,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2912,Z6608,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z3843,(R Z7445 u98 98),(R u65 Z452 65)⟩,⟨Z1366,Z5634,Z1366,Z1366⟩,⟨Z2329,Z6234,Z2329,Z2329⟩,⟨Z3106,Z6741,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4871 u38 38) u102 102),(R Z7578 u98 98),(R u15 Z622 15)⟩,⟨Z1536,(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),Z1536,Z1536⟩,⟨(R u108 Z2497 108),(R Z6374 u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3247 63),Z6885,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R Z7091 u88 88),(R u1 Z92 1)⟩,⟨(R u79 Z787 79),Z5055,(R Z7758 u98 98),(R u79 Z787 79)⟩,⟨Z2015,Z5943,Z2015,Z2015⟩,⟨(R u86 Z2794 86),Z6519,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3704,(R Z7319 u88 88),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),Z5453,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2163 108),Z6092,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2965,Z6643,Z2965,Z2965⟩⟩,⟨⟨(R u90 Z495 90),Z3878,(R Z7500 u88 88),(R u90 Z495 90)⟩,⟨(R u20 Z1403 20),(R (R Z5668 u36 36) u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2354,Z6279,Z2354,Z2354⟩,⟨(R u127 Z3152 127),Z6786,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z678,Z4918,Z7614,Z678⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5779 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6400 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),Z6931,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z146,Z3579,Z7112,Z146⟩,⟨Z963,Z5134,Z7839,Z963⟩,⟨(R (R Z2053 u36 36) u38 38),Z5987,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R Z6540 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z372,Z3749,Z7350,Z372⟩,⟨Z1254,(R (R Z5480 u38 38) u102 102),Z1254,Z1254⟩,⟨(R Z2214 u44 44),Z6122,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3004 90),Z6696,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4756,(R Z7519 u88 88),(R u79 Z551 79)⟩,⟨Z1452,(R (R Z5709 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2384,Z6308,Z2384,Z2384⟩,⟨Z3194,Z6812,Z3194,Z3194⟩⟩,⟨⟨Z707,Z4989,(R Z7646 u98 98),Z707⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z5799 u38 38) u102 102),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2624 113),Z6426,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3296 127),Z6981,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3619,(R Z7134 u98 98),(R u1 Z211 1)⟩,⟨Z1023,(R (R Z5155 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2096,Z6019,Z2096,Z2096⟩,⟨Z2883,(R Z6568 u98 98),Z2883,Z2883⟩⟩,⟨⟨Z406,Z3794,(R Z7403 u88 88),Z406⟩,⟨(R u90 Z1321 90),Z5606,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2284 108),Z6143,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3061 127),Z6720,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4848,(R Z7549 u88 88),(R u108 Z595 108)⟩,⟨Z1499,Z5731,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6352 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3221,Z6837,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z732 15),Z5011,Z7685,(R u15 Z732 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z5815 u38 38) u102 102),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z6455 u98 98),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3351,Z7026,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,Z7075,(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z5037,(R Z7735 u98 98),(R u15 Z759 15)⟩,⟨Z1981,Z5867,Z1981,Z1981⟩,⟨Z2750,Z6490,Z2750,Z2750⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3680,Z7171,(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1122 86),Z5189,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2135 u97 97),(R Z6062 u98 98),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u49 Z2930 49),Z6619,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z472,Z3849,(R Z7451 u98 98),Z472⟩,⟨Z1376,Z5649,Z1376,Z1376⟩,⟨Z2339,Z6246,Z2339,Z2339⟩,⟨(R u108 Z3111 108),Z6746,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4875 u38 38) u102 102),Z7584,(R u79 Z646 79)⟩,⟨(R u86 Z1540 86),(R (R Z5761 u36 36) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2510 49),(R Z6380 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z6890,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,Z7096,(R u1 Z104 1)⟩,⟨(R u79 Z791 79),(R (R Z5092 u36 36) u100 100),(R Z7766 u98 98),(R u79 Z791 79)⟩,⟨Z2024,Z5960,Z2024,Z2024⟩,⟨(R u63 Z2811 63),Z6524,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3719,Z7326,(R u79 Z340 79)⟩,⟨(R u20 Z1187 20),Z5460,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2169,Z6099,Z2169,Z2169⟩,⟨Z2986,Z6659,Z2986,Z2986⟩⟩,⟨⟨(R u90 Z504 90),Z3882,(R Z7504 u88 88),(R u90 Z504 90)⟩,⟨Z1413,(R (R Z5674 u38 38) u102 102),Z1413,Z1413⟩,⟨Z2361,Z6286,Z2361,Z2361⟩,⟨(R u127 Z3163 127),(R Z6794 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z686,Z4955,Z7622,Z686⟩,⟨Z1617,(R (R Z5785 u36 36) u100 100),Z1617,Z1617⟩,⟨Z2594,Z6406,Z2594,Z2594⟩,⟨(R u63 Z3268 63),(R (R Z6949 u88 88) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z172,Z3595,(R Z7118 u98 98),Z172⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5139 u38 38) u102 102),Z7851,(R (R Z967 u81 81) u84 84)⟩,⟨Z2064,(R Z5992 u98 98),Z2064,Z2064⟩,⟨Z2855,(R Z6548 u98 98),Z2855,Z2855⟩⟩,⟨⟨Z383,Z3760,(R Z7360 u98 98),Z383⟩,⟨(R u90 Z1262 90),Z5505,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2223 108),Z6126,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,Z6703,Z3018,Z3018⟩⟩,⟨⟨Z562,Z4802,(R (R Z7524 u88 88) u98 98),Z562⟩,⟨Z1465,(R (R Z5714 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2393,Z6320,Z2393,Z2393⟩,⟨Z3200,Z6818,Z3200,Z3200⟩⟩,⟨⟨Z712,(R (R Z4993 u38 38) u102 102),Z7660,Z712⟩,⟨Z1783,(R (R Z5803 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z6438,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3300 127),Z6989,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3635,Z7139,(R u65 Z225 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5159 u38 38) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2107 u33 33),Z6027,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2888,Z6579,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z415 1),Z3813,(R Z7410 u88 88),(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z5611 u36 36) u100 100),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u108 Z2291 108),Z6148,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3071,Z6725,Z3071,Z3071⟩⟩,⟨⟨Z602,Z4858,(R Z7554 u88 88),Z602⟩,⟨Z1510,Z5738,Z1510,Z1510⟩,⟨Z2454,(R Z6357 u88 88),Z2454,Z2454⟩,⟨Z3225,(R Z6842 u98 98),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5017 u36 36) u100 100),(R Z7689 u98 98),(R u15 Z741 15)⟩,⟨Z1885,Z5822,Z1885,Z1885⟩,⟨(R u49 Z2701 49),Z6460,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3359,Z7035,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3451,(R Z7082 u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z5042,(R Z7746 u98 98),(R u15 Z763 15)⟩,⟨Z2001,Z5875,Z2001,Z2001⟩,⟨(R Z2775 u22 22),(R Z6495 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z287 86),Z3690,(R Z7308 u88 88),(R u86 Z287 86)⟩,⟨Z1148,Z5431,Z1148,Z1148⟩,⟨Z2143,Z6071,Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z6624,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3861,(R Z7489 u88 88),(R Z483 u26 26)⟩,⟨Z1390,Z5655,Z1390,Z1390⟩,⟨Z2343,(R Z6255 u98 98),Z2343,Z2343⟩,⟨Z3115,Z6772,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z657 79),Z4902,(R Z7593 u98 98),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5768 u36 36) u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2518 49),(R Z6389 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),Z6895,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,Z7100,(R u65 Z118 65)⟩,⟨Z810,Z5099,Z7807,Z810⟩,⟨Z2029,(R Z5974 u88 88),Z2029,Z2029⟩,⟨(R u63 Z2824 63),Z6528,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3735,Z7335,(R u79 Z346 79)⟩,⟨Z1191,(R (R Z5466 u36 36) u100 100),Z1191,Z1191⟩,⟨(R u108 Z2178 108),Z6108,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2990 u26 26),Z6667,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4733,(R Z7509 u88 88),(R u15 Z519 15)⟩,⟨(R u90 Z1424 90),(R (R Z5679 u38 38) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2370 u38 38),Z6292,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3175,(R Z6800 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z691,Z4980,Z7632,Z691⟩,⟨Z1644,(R (R Z5790 u38 38) u102 102),Z1644,Z1644⟩,⟨(R u49 Z2598 49),(R Z6411 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3272 63),(R Z6957 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3602,Z7124,(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u20 Z977 20),Z5146,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6000,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2870,(R Z6559 u98 98),Z2870,Z2870⟩⟩,⟨⟨Z394,Z3764,Z7385,Z394⟩,⟨(R u90 Z1268 90),(R (R Z5589 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2269 108),(R Z6131 u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3036 63),Z6710,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z579,Z4811,(R (R Z7529 u88 88) u98 98),Z579⟩,⟨Z1490,(R (R Z5718 u38 38) u102 102),Z1490,Z1490⟩,⟨(R Z2398 u102 102),Z6338,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3211,Z6825,Z3211,Z3211⟩⟩,⟨⟨Z718,(R (R Z5002 u36 36) u100 100),Z7670,Z718⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5807 u38 38) u102 102),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2652,Z6442,Z2652,Z2652⟩,⟨Z3319,(R Z6993 u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3642,Z7149,(R u65 Z233 65)⟩,⟨(R u86 Z1057 86),(R (R Z5163 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2112,Z6038,Z2112,Z2112⟩,⟨Z2899,Z6590,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z434 65),Z3820,Z7422,(R u65 Z434 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z5615 u36 36) u100 100),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2295,Z6158,Z2295,Z2295⟩,⟨Z3093,Z6730,Z3093,Z3093⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4863 u36 36) u100 100),(R Z7562 u88 88),(R u108 Z607 108)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5749,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2475 u44 44),(R (R Z6362 u88 88) u98 98),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3229,Z6862,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5021 u38 38) u102 102),(R Z7694 u98 98),(R u79 Z745 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z5828,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u49 Z2713 49),Z6466,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3376,Z7057,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,Z7067,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R (R Z5026 u38 38) u102 102),Z7716,(R u79 Z750 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z5845,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2732 113),Z6480,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3651,Z7157,Z247⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5177,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2122,(R Z6048 u88 88),Z2122,Z2122⟩,⟨(R Z2909 u88 88),Z6600,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3831,Z7440,(R u65 Z447 65)⟩,⟨(R u90 Z1337 90),(R (R Z5624 u38 38) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2326,Z6164,Z2326,Z2326⟩,⟨Z3099,Z6737,Z3099,Z3099⟩⟩,⟨⟨Z612,(R (R Z4868 u38 38) u102 102),Z7572,Z612⟩,⟨(R u90 Z1533 90),(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u108 Z2491 108),(R Z6368 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3239 63),Z6880,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R Z7087 u88 88),(R u1 Z89 1)⟩,⟨(R u15 Z768 15),Z5052,(R Z7755 u98 98),(R u15 Z768 15)⟩,⟨Z2009,Z5918,Z2009,Z2009⟩,⟨Z2781,Z6507,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z317 15),Z3699,(R Z7316 u88 88),(R u15 Z317 15)⟩,⟨Z1168,Z5447,Z1168,Z1168⟩,⟨Z2154,Z6088,Z2154,Z2154⟩,⟨(R u113 Z2956 113),Z6638,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z489,Z3873,(R Z7497 u88 88),Z489⟩,⟨Z1400,(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),Z1400,Z1400⟩,⟨Z2349,Z6264,Z2349,Z2349⟩,⟨(R u63 Z3128 63),Z6780,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,(R (R Z4912 u38 38) u102 102),Z7608,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5773 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R Z6396 u88 88),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,⟨(R u127 Z3260 127),Z6920,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,Z7107,(R u65 Z130 65)⟩,⟨Z960,Z5127,Z7831,Z960⟩,⟨Z2050,Z5982,Z2050,Z2050⟩,⟨(R u127 Z2840 127),(R Z6536 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z365,Z3745,(R Z7343 u98 98),Z365⟩,⟨Z1202,(R (R Z5477 u38 38) u102 102),Z1202,Z1202⟩,⟨(R Z2210 u44 44),(R Z6116 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u90 Z2998 90),Z6691,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4742 u38 38) u102 102),(R Z7515 u88 88),(R u79 Z544 79)⟩,⟨Z1439,Z5706,Z1439,Z1439⟩,⟨Z2378,Z6300,Z2378,Z2378⟩,⟨Z3188,Z6807,Z3188,Z3188⟩⟩,⟨⟨Z704,Z4986,Z7640,Z704⟩,⟨(R Z1657 u88 88),(R (R Z5796 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2621 113),Z6420,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3293 127),Z6970,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3616,(R Z7130 u98 98),(R u1 Z201 1)⟩,⟨(R u20 Z988 20),(R (R Z5152 u36 36) u100 100),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6015,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2880,(R Z6564 u98 98),Z2880,Z2880⟩⟩,⟨⟨(R Z403 u88 88),Z3773,(R Z7399 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1317 90),(R (R Z5599 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2278 108),Z6138,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3051 127),(R Z6717 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4838,(R Z7545 u88 88),(R Z590 u44 44)⟩,⟨Z1495,(R (R Z5723 u38 38) u102 102),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6347,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3217,Z6832,Z3217,Z3217⟩⟩,⟨⟨Z723,Z5008,Z7682,Z723⟩,⟨Z1811,(R (R Z5812 u38 38) u102 102),Z1811,Z1811⟩,⟨Z2678,Z6450,Z2678,Z2678⟩,⟨Z3325,(R Z6999 u98 98),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3418,(R Z7072 u98 98),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z754 79),Z5030,Z7730,(R u79 Z754 79)⟩,⟨(R Z1923 u97 97),Z5855,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2743 113),Z6486,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3666,Z7167,(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5186,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z2131 u97 97),Z6059,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u49 Z2914 49),Z6615,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z455,Z3845,(R Z7447 u98 98),Z455⟩,⟨Z1369,Z5636,Z1369,Z1369⟩,⟨Z2330,(R Z6238 u88 88),Z2330,Z2330⟩,⟨(R u108 Z3107 108),Z6742,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4872 u38 38) u102 102),Z7579,(R u15 Z630 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u108 Z2498 108),(R Z6375 u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3248 127),Z6886,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,(R Z7092 u88 88),(R u1 Z100 1)⟩,⟨(R u79 Z788 79),Z5056,(R Z7763 u98 98),(R u79 Z788 79)⟩,⟨Z2016,Z5955,Z2016,Z2016⟩,⟨(R (R Z2800 u102 102) u114 114),Z6520,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R u79 Z331 79),Z3706,Z7321,(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R (R Z5454 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2165 108),Z6095,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2966,Z6644,Z2966,Z2966⟩⟩,⟨⟨(R u90 Z497 90),Z3879,(R Z7501 u88 88),(R u90 Z497 90)⟩,⟨Z1404,(R (R Z5670 u36 36) u100 100),Z1404,Z1404⟩,⟨Z2355,Z6280,Z2355,Z2355⟩,⟨(R u127 Z3153 127),Z6791,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z682,Z4919,Z7615,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5782 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6402,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R Z6936 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3589,Z7114,(R u20 Z149 20)⟩,⟨(R (R Z964 u81 81) u84 84),Z5135,Z7841,(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2054 u38 38),Z5988,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6543 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z377,Z3756,Z7352,Z377⟩,⟨(R (R Z1257 u17 17) u26 26),Z5491,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u108 Z2217 108),Z6123,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z3007 90),Z6698,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4757,(R Z7520 u88 88),(R u79 Z555 79)⟩,⟨Z1453,(R (R Z5710 u36 36) u100 100),Z1453,Z1453⟩,⟨Z2386,(R Z6310 u98 98),Z2386,Z2386⟩,⟨Z3195,Z6814,Z3195,Z3195⟩⟩,⟨⟨Z708,Z4990,(R Z7648 u98 98),Z708⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z5800 u38 38) u102 102),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2632 113),Z6428,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3297 127),(R Z6982 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3620,(R Z7135 u98 98),(R u1 Z212 1)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5156 u36 36) u100 100),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2099,Z6023,Z2099,Z2099⟩,⟨Z2884,Z6571,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R Z7404 u88 88),(R u1 Z408 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5607,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u108 Z2287 108),Z6144,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3062 127),(R Z6721 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z599,(R (R Z4849 u36 36) u100 100),(R Z7550 u88 88),Z599⟩,⟨Z1500,Z5734,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6354 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3222,Z6838,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z5012 u36 36) u38 38) u100 100) u102 102),Z7686,(R u15 Z734 15)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z5816 u38 38) u102 102),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z6456 u98 98),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3352,Z7031,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3434,Z7076,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z760 15),Z5038,(R Z7737 u98 98),(R u15 Z760 15)⟩,⟨Z1983,Z5869,Z1983,Z1983⟩,⟨Z2753,Z6492,Z2753,Z2753⟩⟩,⟨⟨Z275,Z3684,(R Z7297 u98 98),Z275⟩,⟨(R (R u86 Z1126 86) u88 88),Z5190,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2136,(R Z6063 u98 98),Z2136,Z2136⟩,⟨(R u49 Z2932 49),Z6620,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3854,Z7478,(R Z480 u26 26)⟩,⟨Z1382,Z5652,Z1382,Z1382⟩,⟨Z2340,Z6248,Z2340,Z2340⟩,⟨Z3112,Z6747,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z647 79),Z4886,Z7585,(R u79 Z647 79)⟩,⟨(R u86 Z1541 86),(R (R Z5762 u36 36) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2511 49),(R Z6386 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z6891 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R Z7097 u98 98),(R u65 Z115 65)⟩,⟨(R u79 Z792 79),(R (R Z5093 u38 38) u102 102),(R Z7767 u98 98),(R u79 Z792 79)⟩,⟨Z2025,Z5966,Z2025,Z2025⟩,⟨(R u63 Z2814 63),Z6525,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3722,Z7331,(R u79 Z341 79)⟩,⟨(R u20 Z1188 20),Z5462,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2172,Z6100,Z2172,Z2172⟩,⟨(R Z2987 u26 26),Z6660,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z507 u66 66),Z3883,(R Z7505 u88 88),(R Z507 u66 66)⟩,⟨(R u20 Z1414 20),(R (R Z5676 u38 38) u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2364,Z6287,Z2364,Z2364⟩,⟨(R u127 Z3164 127),(R Z6795 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4964,Z7628,Z688⟩,⟨Z1629,(R (R Z5786 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2595 49),Z6407,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3269 63),(R Z6952 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3596,Z7120,(R (R Z188 u66 66) u84 84)⟩,⟨(R Z969 u81 81),Z5140,Z7852,(R Z969 u81 81)⟩,⟨Z2065,Z5995,Z2065,Z2065⟩,⟨Z2859,(R Z6555 u98 98),Z2859,Z2859⟩⟩,⟨⟨Z386,Z3761,(R Z7361 u98 98),Z386⟩,⟨(R u90 Z1264 90),Z5506,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2224 108),Z6127,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3019 63),Z6704,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z565,(R (R Z4803 u36 36) u100 100),(R (R Z7525 u88 88) u98 98),Z565⟩,⟨Z1469,(R (R Z5715 u36 36) u100 100),Z1469,Z1469⟩,⟨(R Z2395 u102 102),Z6323,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3201,(R Z6819 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z715,Z4997,Z7664,Z715⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z5804 u38 38) u102 102),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2636 113),Z6439,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3316,Z6990,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3637,Z7145,(R u65 Z226 65)⟩,⟨(R u86 Z1051 86),(R (R Z5160 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2108 u33 33),Z6028,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2891,Z6580,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z420 1),Z3814,Z7412,(R u1 Z420 1)⟩,⟨(R u90 Z1326 90),(R (R Z5612 u36 36) u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6154,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3073,Z6727,Z3073,Z3073⟩⟩,⟨⟨(R u108 Z604 108),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R Z7555 u88 88),(R u108 Z604 108)⟩,⟨Z1516,Z5746,Z1516,Z1516⟩,⟨Z2468,(R Z6358 u88 88),Z2468,Z2468⟩,⟨Z3226,(R Z6844 u98 98),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5018 u36 36) u100 100),(R Z7690 u98 98),(R u79 Z742 79)⟩,⟨Z1887,Z5824,Z1887,Z1887⟩,⟨(R u49 Z2706 49),Z6462,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3372,Z7036,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3452,(R Z7083 u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z764 15),Z5047,(R Z7748 u98 98),(R u15 Z764 15)⟩,⟨Z2002,Z5882,Z2002,Z2002⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6496 u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3691,(R Z7309 u88 88),(R (R Z295 u66 66) u102 102)⟩,⟨Z1151,(R (R Z5434 u38 38) u102 102),Z1151,Z1151⟩,⟨Z2144,Z6075,Z2144,Z2144⟩,⟨(R u113 Z2947 113),Z6626,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3863,(R Z7490 u88 88),(R Z484 u26 26)⟩,⟨Z1392,Z5659,Z1392,Z1392⟩,⟨Z2344,(R Z6256 u98 98),Z2344,Z2344⟩,⟨(R u108 Z3116 108),Z6775,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4908,(R Z7594 u98 98),(R u79 Z658 79)⟩,⟨(R u90 Z1545 90),(R (R Z5769 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6390 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3256 127),Z6897,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,Z7101,(R u65 Z126 65)⟩,⟨Z917,Z5101,Z7816,Z917⟩,⟨Z2030,(R Z5975 u88 88),Z2030,Z2030⟩,⟨(R u63 Z2826 63),Z6530,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3737,Z7336,Z349⟩,⟨Z1192,(R (R Z5469 u36 36) u100 100),Z1192,Z1192⟩,⟨Z2181,Z6110,Z2181,Z2181⟩,⟨(R Z2991 u26 26),Z6668,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z525 15),Z4736,(R Z7510 u88 88),(R u15 Z525 15)⟩,⟨Z1430,Z5693,Z1430,Z1430⟩,⟨Z2371,(R Z6294 u88 88),Z2371,Z2371⟩,⟨Z3177,(R Z6802 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z693,(R (R Z4981 u36 36) u100 100),(R Z7633 u98 98),Z693⟩,⟨(R Z1653 u88 88),(R (R Z5791 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2606 49),(R Z6412 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3273 63),(R Z6958 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3604,Z7125,(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u20 Z978 20),Z5147,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6003,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2871,(R Z6560 u98 98),Z2871,Z2871⟩⟩,⟨⟨Z397,Z3765,Z7387,Z397⟩,⟨(R u90 Z1271 90),Z5594,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2271 108),(R Z6132 u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3037 63),Z6711,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z586,Z4812,(R (R Z7530 u88 88) u98 98),Z586⟩,⟨Z1491,(R (R Z5719 u38 38) u102 102),Z1491,Z1491⟩,⟨(R Z2399 u102 102),Z6339,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3212,Z6826,Z3212,Z3212⟩⟩,⟨⟨Z719,(R (R Z5003 u38 38) u102 102),Z7671,Z719⟩,⟨(R Z1791 u33 33),(R (R Z5808 u38 38) u102 102),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u20 Z2656 20),Z6443,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3320,(R Z6994 u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3644,Z7152,(R u65 Z237 65)⟩,⟨(R u86 Z1058 86),(R (R Z5164 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2113,Z6039,Z2113,Z2113⟩,⟨Z2902,Z6591,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z437 65),Z3823,Z7426,(R u65 Z437 65)⟩,⟨(R u90 Z1330 90),(R (R Z5618 u38 38) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2300,Z6159,Z2300,Z2300⟩,⟨(R Z3094 u44 44),Z6733,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z608,(R (R Z4864 u36 36) u100 100),(R Z7563 u88 88),Z608⟩,⟨(R (R Z1526 u22 22) u26 26),Z5750,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2476 u44 44),(R (R Z6363 u88 88) u98 98),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3233 63),Z6865,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5022 u38 38) u102 102),(R Z7695 u98 98),(R u79 Z746 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z5837,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u49 Z2717 49),Z6470,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3378,(R Z7058 u98 98),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7068 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z5027 u38 38) u102 102),Z7722,(R u79 Z751 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z5848,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2733 113),Z6482,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3661,Z7159,Z249⟩,⟨(R u86 Z1110 86),Z5178,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2125,Z6052,Z2125,Z2125⟩,⟨(R Z2910 u88 88),Z6603,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3832,Z7442,(R u65 Z449 65)⟩,⟨Z1341,Z5625,Z1341,Z1341⟩,⟨Z2327,Z6166,Z2327,Z2327⟩,⟨(R u108 Z3100 108),(R Z6738 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z618,(R (R Z4869 u38 38) u102 102),Z7574,Z618⟩,⟨(R u86 Z1534 86),(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u108 Z2492 108),(R Z6371 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3241 63),Z6882,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,(R Z7088 u88 88),(R u1 Z90 1)⟩,⟨(R u79 Z785 79),Z5053,(R Z7756 u98 98),(R u79 Z785 79)⟩,⟨Z2010,Z5931,Z2010,Z2010⟩,⟨(R u86 Z2783 86),Z6511,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3701,(R Z7317 u88 88),(R u15 Z318 15)⟩,⟨Z1174,Z5450,Z1174,Z1174⟩,⟨Z2155,Z6090,Z2155,Z2155⟩,⟨(R u113 Z2958 113),Z6639,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3874,(R Z7498 u88 88),(R u90 Z491 90)⟩,⟨Z1401,(R (R Z5664 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2351,Z6267,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6782,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z676,Z4916,Z7610,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5774 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6398 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3261 127),(R Z6922 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z139,Z3575,(R Z7108 u98 98),Z139⟩,⟨Z961,(R (R Z5128 u36 36) u100 100),Z7832,Z961⟩,⟨(R (R Z2051 u36 36) u38 38),Z5984,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),(R Z6538 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z366,Z3746,Z7344,Z366⟩,⟨Z1235,(R (R Z5478 u38 38) u102 102),Z1235,Z1235⟩,⟨(R Z2211 u44 44),Z6118,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u90 Z3001 90),Z6692,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z545 79),Z4748,(R Z7516 u88 88),(R u79 Z545 79)⟩,⟨(R Z1445 u84 84),Z5707,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2380,Z6302,Z2380,Z2380⟩,⟨Z3190,(R Z6808 u98 98),Z3190,Z3190⟩⟩,⟨⟨Z705,Z4987,Z7641,Z705⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z5797 u38 38) u102 102),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2622 113),Z6423,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3294 127),Z6975,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3617,(R Z7131 u98 98),(R u1 Z206 1)⟩,⟨(R u20 Z989 20),(R (R Z5153 u36 36) u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨Z2881,(R Z6566 u98 98),Z2881,Z2881⟩⟩,⟨⟨(R Z404 u88 88),Z3774,(R Z7400 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1318 90),Z5601,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2280 108),Z6139,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3056 127),Z6718,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4839 u36 36) u100 100),(R Z7546 u88 88),(R Z591 u44 44)⟩,⟨Z1496,(R (R Z5724 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6348,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3219,Z6835,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z730 15),Z5009,Z7683,(R u15 Z730 15)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z5813 u38 38) u102 102),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6452,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3326,(R Z7000 u98 98),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,Z7073,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z5034,Z7731,(R u79 Z755 79)⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6487,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3668,Z7169,(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5187,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R Z2133 u97 97),Z6060,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2920 49),Z6616,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z3847,(R Z7449 u98 98),Z459⟩,⟨Z1370,Z5637,Z1370,Z1370⟩,⟨Z2331,Z6242,Z2331,Z2331⟩,⟨Z3108,Z6744,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4873 u38 38) u102 102),Z7581,(R u15 Z634 15)⟩,⟨(R u90 Z1538 90),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2504,(R Z6378 u88 88),Z2504,Z2504⟩,⟨(R u127 Z3249 127),(R Z6887 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R Z7093 u88 88),(R u1 Z101 1)⟩,⟨(R u79 Z789 79),Z5090,(R Z7764 u98 98),(R u79 Z789 79)⟩,⟨Z2019,Z5958,Z2019,Z2019⟩,⟨Z2806,Z6522,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3716,(R Z7322 u98 98),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R (R Z5455 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2166 108),Z6096,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2976,Z6647,Z2976,Z2976⟩⟩,⟨⟨Z498,Z3880,(R (R Z7502 u88 88) u98 98),Z498⟩,⟨(R u20 Z1411 20),(R (R Z5672 u38 38) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2358,Z6283,Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6792,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z683,Z4920,Z7620,Z683⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5783 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6404,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),(R Z6947 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3591,Z7115,(R u20 Z158 20)⟩,⟨(R (R Z965 u81 81) u84 84),Z5136,Z7842,(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2055 u36 36),(R Z5990 u98 98),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6544 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z378,Z3758,(R Z7356 u98 98),Z378⟩,⟨(R (R Z1259 u17 17) u26 26),Z5502,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u108 Z2218 108),Z6124,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3010 90),Z6700,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4758 u36 36) u100 100),(R Z7521 u88 88),(R u79 Z556 79)⟩,⟨Z1454,(R (R Z5712 u36 36) u100 100),Z1454,Z1454⟩,⟨Z2387,(R Z6311 u98 98),Z2387,Z2387⟩,⟨Z3196,Z6816,Z3196,Z3196⟩⟩,⟨⟨Z710,Z4991,(R Z7649 u98 98),Z710⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z5801 u38 38) u102 102),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2633 113),Z6435,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3298 127),Z6985,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3632,(R Z7136 u98 98),(R u1 Z213 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5157 u38 38) u102 102),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2104 u33 33),Z6025,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2885,Z6572,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z411 1),Z3810,(R Z7407 u88 88),(R u1 Z411 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6146,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3063 127),Z6723,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4850 u38 38) u102 102),(R Z7551 u88 88),(R u108 Z600 108)⟩,⟨Z1503,Z5735,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6355 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3223,(R Z6840 u98 98),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5014 u36 36) u100 100),Z7687,(R u15 Z735 15)⟩,⟨(R Z1817 u97 97),Z5817,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6458,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3353,Z7033,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3437,Z7078,(R u1 Z36 1)⟩,⟨(R u15 Z761 15),Z5040,(R Z7739 u98 98),(R u15 Z761 15)⟩,⟨Z1984,Z5870,Z1984,Z1984⟩,⟨Z2764,(R Z6493 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u86 Z276 86),Z3686,Z7306,(R u86 Z276 86)⟩,⟨Z1129,Z5191,Z1129,Z1129⟩,⟨Z2141,(R Z6064 u98 98),Z2141,Z2141⟩,⟨(R u113 Z2940 113),Z6622,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z481,Z3858,Z7487,Z481⟩,⟨Z1388,(R (R Z5653 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2341,Z6250,Z2341,Z2341⟩,⟨(R u108 Z3113 108),(R Z6765 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4897,Z7586,(R u79 Z648 79)⟩,⟨Z1542,(R (R Z5763 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2514 49),(R Z6387 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z6893,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,Z7098,(R u65 Z116 65)⟩,⟨(R u79 Z793 79),Z5095,(R Z7768 u98 98),(R u79 Z793 79)⟩,⟨Z2027,Z5967,Z2027,Z2027⟩,⟨(R u63 Z2815 63),Z6526,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3724,Z7332,(R u79 Z343 79)⟩,⟨(R u20 Z1189 20),Z5463,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u108 Z2174 108),Z6106,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2988 u26 26),Z6663,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z512,Z3885,(R Z7506 u88 88),Z512⟩,⟨(R u90 Z1421 90),(R (R Z5677 u38 38) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2367,Z6288,Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R (R Z6796 u88 88) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4965,Z7630,Z689⟩,⟨Z1630,(R (R Z5788 u36 36) u100 100),Z1630,Z1630⟩,⟨(R u49 Z2596 49),Z6408,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3270 63),(R Z6955 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3598,Z7121,(R (R Z189 u66 66) u100 100)⟩,⟨(R u20 Z975 20),Z5144,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2066,Z5996,Z2066,Z2066⟩,⟨Z2860,(R Z6556 u98 98),Z2860,Z2860⟩⟩,⟨⟨Z390,Z3762,Z7379,Z390⟩,⟨(R u90 Z1265 90),Z5507,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2229,Z6128,Z2229,Z2229⟩,⟨(R u63 Z3024 63),Z6706,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z567,(R (R Z4804 u38 38) u102 102),(R (R Z7527 u88 88) u98 98),Z567⟩,⟨Z1470,(R (R Z5716 u36 36) u100 100),Z1470,Z1470⟩,⟨(R Z2396 u102 102),Z6328,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3208,Z6821,Z3208,Z3208⟩⟩,⟨⟨Z716,Z5000,Z7667,Z716⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5805 u38 38) u102 102),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2645,Z6440,Z2645,Z2645⟩,⟨Z3317,Z6991,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3639,Z7146,(R u65 Z227 65)⟩,⟨(R u86 Z1052 86),(R (R Z5161 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2109 u33 33),Z6031,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2896,Z6587,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z423 1),Z3816,Z7420,(R u1 Z423 1)⟩,⟨(R u90 Z1327 90),(R (R Z5613 u36 36) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6155,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3082,Z6728,Z3082,Z3082⟩⟩,⟨⟨Z605,(R (R Z4861 u36 36) u100 100),(R Z7556 u88 88),Z605⟩,⟨(R (R Z1521 u22 22) u26 26),Z5747,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2469,(R Z6359 u88 88),Z2469,Z2469⟩,⟨Z3227,(R Z6846 u98 98),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5019 u36 36) u100 100),(R Z7691 u98 98),(R u79 Z743 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z5826,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u49 Z2707 49),Z6463,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3373,(R Z7054 u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3454,(R Z7084 u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z5049,(R Z7750 u98 98),(R u15 Z765 15)⟩,⟨Z2004,Z5883,Z2004,Z2004⟩,⟨(R (R Z2777 u22 22) u38 38),Z6499,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3694,(R (R Z7310 u88 88) u98 98),(R u15 Z308 15)⟩,⟨Z1153,Z5443,Z1153,Z1153⟩,⟨Z2145,Z6079,Z2145,Z2145⟩,⟨(R u113 Z2952 113),Z6628,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3864,(R (R Z7491 u88 88) u98 98),(R Z485 u26 26)⟩,⟨Z1393,Z5660,Z1393,Z1393⟩,⟨Z2345,Z6259,Z2345,Z2345⟩,⟨(R u108 Z3117 108),Z6776,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4909,(R Z7595 u98 98),(R u79 Z659 79)⟩,⟨(R u86 Z1546 86),(R (R Z5770 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2530 113),(R Z6391 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),Z6898,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,Z7103,(R u65 Z127 65)⟩,⟨(R u20 Z922 20),Z5116,Z7817,(R u20 Z922 20)⟩,⟨Z2038,(R Z5976 u88 88),Z2038,Z2038⟩,⟨Z2829,Z6532,Z2829,Z2829⟩⟩,⟨⟨Z353,Z3739,Z7339,Z353⟩,⟨(R u20 Z1199 20),(R (R Z5470 u36 36) u100 100),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2187 u98 98),Z6112,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2992,Z6670,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),Z4738,(R Z7511 u88 88),(R u15 Z531 15)⟩,⟨(R u90 Z1432 90),Z5700,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2372 u38 38),(R Z6295 u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3182,(R Z6803 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z694,(R (R Z4982 u38 38) u102 102),Z7635,Z694⟩,⟨(R Z1654 u88 88),(R (R Z5792 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2607 49),Z6414,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3274 63),Z6960,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z194,Z3613,Z7127,Z194⟩,⟨(R u20 Z979 20),(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6007,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2872,(R Z6561 u98 98),Z2872,Z2872⟩⟩,⟨⟨(R Z400 u88 88),Z3767,Z7392,(R Z400 u88 88)⟩,⟨(R Z1287 u81 81),Z5596,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2272 108),Z6134,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3045 127),Z6712,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4829 u38 38) u102 102),(R Z7532 u88 88),(R Z587 u44 44)⟩,⟨Z1492,(R (R Z5720 u38 38) u102 102),Z1492,Z1492⟩,⟨(R Z2400 u102 102),Z6340,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3213,Z6827,Z3213,Z3213⟩⟩,⟨⟨Z720,Z5004,Z7674,Z720⟩,⟨Z1808,(R (R Z5809 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u20 Z2660 20),Z6444,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3321,(R Z6995 u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3645,Z7154,(R u65 Z238 65)⟩,⟨(R Z1075 u81 81),Z5166,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2115,Z6040,Z2115,Z2115⟩,⟨Z2906,Z6595,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z440 65),Z3828,Z7433,(R u65 Z440 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z5619 u38 38) u102 102),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2303,Z6160,Z2303,Z2303⟩,⟨(R Z3095 u44 44),(R Z6734 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4865 u36 36) u100 100),(R Z7564 u88 88),(R u108 Z609 108)⟩,⟨(R u86 Z1528 86),Z5751,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2477 u44 44),(R (R Z6364 u88 88) u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3234 63),Z6868,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5023 u38 38) u102 102),(R Z7696 u98 98),(R u79 Z747 79)⟩,⟨(R Z1897 u33 33),Z5838,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2719 49),Z6472,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3380,Z7062,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39511 ok39511)
