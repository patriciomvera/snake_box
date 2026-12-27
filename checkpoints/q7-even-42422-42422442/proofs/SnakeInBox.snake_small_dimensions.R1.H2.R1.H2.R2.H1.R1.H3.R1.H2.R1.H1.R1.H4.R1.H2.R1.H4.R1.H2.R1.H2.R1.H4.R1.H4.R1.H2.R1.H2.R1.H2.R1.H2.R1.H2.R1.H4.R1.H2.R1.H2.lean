import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s15132 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372081028500401651824) (lf 155653) (lf 155653)) (lf 110514274869385) (lf 16980549875) (lf 774704900767711248)) (node (node (lf 14564139157) (lf 1130538759688732742) (lf 14564139157) (lf 14564139157)) (lf 16443400389) (lf 17249050865) (lf 1144037459110920208)) (node (node (lf 11068316684945203691532) (lf 8781713105571002810380) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 106994141370981130044981282) (lf 3514795) (lf 900812289283047464)) (node (node (lf 8389107765) (lf 9002983986652628320312) (lf 8389107765) (lf 8389107765)) (lf 1080992019110461608) (lf 1144021518205829148) (lf 1135030259721961518))) (node (node (node (lf 10000375941) (lf 1130537656284774412) (lf 10000375941) (lf 10000375941)) (lf 8560262142083443769480) (lf 17047675110) (lf 1080956277062172688)) (node (node (lf 1466531) (lf 140754334580840) (lf 1466531) (lf 1466531)) (lf 5973401673) (lf 3391773) (lf 8264916049926136627228)) (node (node (lf 133052988022946) (lf 101166210285606) (lf 133052988022946) (lf 133052988022946)) (lf 8929278100447367282850) (lf 3219847) (lf 9298077839840896450600)) (node (node (lf 17248526521) (lf 9076843027138708570180) (lf 17248526521) (lf 17248526521)) (lf 132507057873069) (lf 900827139401121836) (lf 9298167918430513791028))) (node (node (node (lf 109962438189188) (lf 16845832248) (lf 109962438189188) (lf 109962438189188)) (lf 8707854109071898083468) (lf 1693417238545760312) (lf 131948911902736)) (node (node (lf 88859811120682653817520134) (lf 114358336749576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 2056395) (lf 3424565) (lf 8264952078723155656732)) (node (node (lf 9002839869819446395028) (lf 17181376568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15906676933) (lf 107212852920336) (lf 8265042159511796252716)) (node (node (lf 13758963909) (lf 1153056760912593012) (lf 13758963909) (lf 13758963909)) (lf 16175194347) (lf 918833290969448500) (lf 1080987063388209206))) (node (node (node (lf 1220629) (lf 1130534360702631992) (lf 1220629) (lf 1220629)) (lf 62127843385361) (lf 9445872513900345000124) (lf 139646432886800)) (node (node (lf 101716168319113) (lf 7969930263337716285448) (lf 101716168319113) (lf 101716168319113)) (lf 16980353229) (lf 3293509) (lf 918820091662532636)) (node (node (lf 1515701) (lf 127557845188696) (lf 1515701) (lf 1515701)) (lf 16040911047) (lf 138551552344080) (lf 1008905279020367918)) (node (lf 44535120453641) (lf 132507192107217) (lf 1080976071694614604) (lf 1080976068271849548)))) (node (node (node (node (lf 872488965) (lf 1130512367248523272) (lf 872488965) (lf 872488965)) (lf 119310502125705) (lf 2023543) (lf 900805692213133328)) (node (node (lf 1286173) (lf 1130537660848177232) (lf 1286173) (lf 1286173)) (lf 14564237461) (lf 3187075) (lf 6641584557038233780252)) (node (node (lf 130303739076749) (lf 7674674278363839266836) (lf 130303739076749) (lf 130303739076749)) (lf 1876163) (lf 3309929) (lf 900812289283113000)) (node (node (lf 1548469) (lf 9076897063737167347768) (lf 1548469) (lf 1548469)) (lf 7449976939) (lf 92369915920424) (lf 1080962874132054068))) (node (node (node (lf 13221666949) (lf 1130522263658627092) (lf 13221666949) (lf 13221666949)) (lf 1679437) (lf 7986913337) (lf 94561624227856)) (node (node (lf 88255274414891845003001860) (lf 1130537662861443182) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1777865) (lf 3309861) (lf 810733698323693596)) (node (node (lf 31339638464533) (lf 129753513033766) (lf 31339638464533) (lf 31339638464533)) (lf 7047258149) (lf 3441021) (lf 1134999473396301864)) (node (node (lf 2097336) (lf 8560262136579375169606) (lf 2097336) (lf 2097336)) (lf 139104396091597) (lf 1008913530458210348) (lf 918844280247222326))) (node (node (node (lf 42334217805837) (lf 16846094424) (lf 42334217805837) (lf 42334217805837)) (lf 1958097) (lf 2072827) (lf 918833285130780688)) (node (node (lf 1384489) (lf 134149546344456) (lf 1384489) (lf 1384489)) (lf 8389402717) (lf 3473719) (lf 900805692213346332)) (node (node (lf 11437260579666835947558) (lf 127556503011396) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1892455) (lf 107213926793232) (lf 918828887755554860)) (node (lf 8412634141899923931268) (lf 17114718439) (lf 1135006073083625524) (lf 8265060189303468556360))) (node (node (node (lf 1286293) (lf 1130517868833275972) (lf 1286293) (lf 1286293)) (lf 15101206733) (lf 14093884496544902529086) (lf 1135017065582231568)) (node (node (lf 828755251310133384) (lf 9076770936559321677832) (lf 828755251310133384) (lf 828755251310133384)) (lf 8523620447) (lf 3391821) (lf 9371864809538799108124)) (node (node (lf 516147) (lf 129757942218856) (lf 516147) (lf 516147)) (lf 15503777959) (lf 774708756574732316) (lf 131948911968302)) (node (lf 48933703852101) (lf 132507057856721) (lf 1144026468625399884) (lf 9371954907919625748556)))) (node (node (node (node (lf 2483134469) (lf 1130534357481406472) (lf 2483134469) (lf 2483134469)) (lf 114912455598217) (lf 7986667575) (lf 1080949679992307728)) (node (node (lf 120958896808084) (lf 1130533263338471512) (lf 120958896808084) (lf 120958896808084)) (lf 990910679371776148) (lf 3383707) (lf 9297915703657241051164)) (node (node (lf 1062952877763674252) (lf 114360215797796) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1892547) (lf 3408241) (lf 7527172394363048755240)) (node (node (lf 12685058221) (lf 8560181070686570725444) (lf 12685058221) (lf 12685058221)) (lf 1941613) (lf 918841537642201128) (lf 8855337974269622157364))) (node (node (node (lf 4764803079) (lf 1130504672680280102) (lf 4764803079) (lf 4764803079)) (lf 130306155323589) (lf 7852597337) (lf 1080958476085461008)) (node (node (lf 6641602578041397330052) (lf 140754334679156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 778315) (lf 3391789) (lf 1008892084880785436)) (node (node (lf 93091568025198314593337364) (lf 9076626837863919976486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7852564549) (lf 3359103) (lf 9371954888128416448552)) (node (node (lf 1630403) (lf 8707836094666878156880) (lf 1630403) (lf 1630403)) (lf 139104127393965) (lf 1135014320024813612) (lf 1135017065582231606))) (node (node (node (lf 94568470126724) (lf 16846323828) (lf 94568470126724) (lf 94568470126724)) (lf 1712209) (lf 2072701) (lf 1135006070465789968)) (node (node (lf 31338833174537) (lf 7674728314962298044424) (lf 31338833174537) (lf 31338833174537)) (lf 8389369885) (lf 3391803) (lf 1080949679992520732)) (node (node (lf 11437512784544570728486) (lf 127556637229126) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 7986798663) (lf 13086670864) (lf 1080958476085805100)) (node (lf 126457260597442) (lf 62129856946257) (lf 131952334995510) (lf 1144024264971305032))) (node (node (node (lf 10537312389) (lf 1130534361507938372) (lf 10537312389) (lf 10537312389)) (lf 16175079633) (lf 141304358953199) (lf 1135019264605519888)) (node (node (lf 1044936279962468488) (lf 118756651761676) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6510321745) (lf 3424599) (lf 1144000075715493916)) (node (node (lf 1548467) (lf 17181802604) (lf 1548467) (lf 1548467)) (lf 62129453998121) (lf 878300893853155356) (lf 1135017065582231598)) (node (lf 48933166948361) (lf 1153054011597586640) (lf 1080987068958376032) (lf 1135030259721961558)))) (node (node (node (node (lf 4630814725) (lf 1130484879725854732) (lf 4630814725) (lf 4630814725)) (lf 8560262142083443769540) (lf 139654554599654) (lf 92362600939536)) (node (node (lf 319523) (lf 1130533264412213352) (lf 319523) (lf 319523)) (lf 12618104422856315822162) (lf 3326217) (lf 774704901438930972)) (node (node (lf 11142328850567594852390) (lf 134151425392676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1925283) (lf 3375481) (lf 9298059825442386935848)) (node (node (lf 16980091037) (lf 8707800059272789360708) (lf 16980091037) (lf 16980091037)) (lf 62129722466349) (lf 1134999476013858856) (lf 9298077846437966217268))) (node (node (node (lf 9740205152082650513412) (lf 1130534359494672422) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 130305886822541) (lf 1693418338862825560) (lf 3624255504)) (node (node (lf 8412526040113556504708) (lf 91268592222216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1810635) (lf 3408175) (lf 810733698457960476)) (node (node (lf 134702322458773) (lf 129754720993336) (lf 134702322458773) (lf 134702322458773)) (lf 16443580645) (lf 3473791) (lf 8855247897879028072492)) (node (node (lf 11953832472922519257092) (lf 1153049062452035672) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 9298226494919463764140) (lf 109964249595950) (lf 1080976068271767606))) (node (node (node (lf 1140957193) (lf 1130512370469748792) (lf 1140957193) (lf 1140957193)) (lf 53331750395921) (lf 14020088513050138345532) (lf 5771804688)) (node (node (lf 57727112224777) (lf 7674737322161552801800) (lf 57727112224777) (lf 57727112224777)) (lf 15101304989) (lf 3547567) (lf 900805693153017884)) (node (node (lf 3825655861) (lf 129756331606096) (lf 3825655861) (lf 3825655861)) (lf 16577798375) (lf 123156241842192) (lf 9298167914032467279916)) (node (lf 57729259987013) (lf 1657386792662138960) (lf 1008916280780783688) (lf 9298239987019668127816))) (node (node (node (lf 1777801) (lf 1130517868967493702) (lf 1777801) (lf 1777801)) (lf 1728595) (lf 140204511772910) (lf 138546787303440)) (node (node (lf 15772000427) (lf 17181016076) (lf 15772000427) (lf 15772000427)) (lf 141302345441489) (lf 3408225) (lf 9298239962830412316700)) (node (node (lf 2056363) (lf 17181884534) (lf 2056363) (lf 2056363)) (lf 132506789404841) (lf 1008913529384468508) (lf 131948912230446)) (node (lf 57729796874249) (lf 16577880275) (lf 1135039058432458864) (lf 1144052852273938518))))) (node (node (node (node (node (lf 1335429) (lf 2056219) (lf 1335429) (lf 1335429)) (lf 119311039013063) (lf 16980549861) (lf 85764994203664)) (node (node (lf 14564139145) (lf 140754334302278) (lf 14564139145) (lf 14564139145)) (lf 16443482329) (lf 17249050849) (lf 1135039055815114768)) (node (node (lf 11068532865973856059428) (lf 1153056753933271052) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1892581) (lf 3162467) (lf 92364748472360)) (node (node (lf 4094009373) (lf 9076770962947600744504) (lf 4094009373) (lf 4094009373)) (lf 1049465172316979368) (lf 774711505823563816) (lf 1144037459110920238))) (node (node (node (lf 11074117765) (lf 1107962482066153484) (lf 11074117765) (lf 11074117765)) (lf 8560262142083443753096) (lf 139654554599654) (lf 1134999473395925008)) (node (node (lf 1351717) (lf 1130534364192292972) (lf 1351717) (lf 1351717)) (lf 6510288969) (lf 3490077) (lf 8855211860285916020764)) (node (node (lf 1482805) (lf 114360350015526) (lf 1482805) (lf 1482805)) (lf 1876069) (lf 3375485) (lf 9371864816135868874792)) (node (node (lf 1540280) (lf 7969930297422576746566) (lf 1540280) (lf 1540280)) (lf 139104127639757) (lf 918828892922937388) (lf 9371954894725486215220))) (node (node (node (lf 24740957921293) (lf 16845930564) (lf 24740957921293) (lf 24740957921293)) (lf 1712331) (lf 2056315) (lf 138546786975760)) (node (node (lf 11275657378) (lf 118756383326216) (lf 11275657378) (lf 11275657378)) (lf 137453719142602) (lf 3359031) (lf 8855247889082935050268)) (node (node (lf 9002857885867424645268) (lf 108864805060676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15906676901) (lf 92369915805712) (lf 8855337969871575646252)) (node (lf 13490495621) (lf 16175194343) (lf 1008905283517022260) (lf 1135030259721961526))) (node (node (node (lf 1243022086335799314) (lf 1130537659237564472) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 62128917192721) (lf 9445872513899808129212) (lf 918844280247222288)) (node (node (lf 128105521160357) (lf 8560226073697495678984) (lf 128105521160357) (lf 128105521160357)) (lf 14832738461) (lf 3342661) (lf 8265060165114212745244)) (node (node (lf 1515689) (lf 129756868477016) (lf 1515689) (lf 1515689)) (lf 16040911015) (lf 139651063988240) (lf 109955995058222)) (node (lf 57730333745223) (lf 141303419363561) (lf 1080976073842098252) (lf 1144026463994560588)))) (node (node (node (node (lf 1409359877) (lf 1130517864806744072) (lf 1409359877) (lf 1409359877)) (lf 128106595147913) (lf 8523800691) (lf 918820090991050768)) (node (node (lf 1946329101) (lf 1130538760359821392) (lf 1946329101) (lf 1946329101)) (lf 16443449493) (lf 3449251) (lf 7379454319987958022172)) (node (node (lf 846771849111306380) (lf 8707800032884510294036) (lf 846771849111306380) (lf 846771849111306380)) (lf 1876131) (lf 3244397) (lf 92364748537896)) (node (node (lf 1548461) (lf 1153055657374416952) (lf 1548461) (lf 1548461)) (lf 16040960235) (lf 900812289282998307) (lf 1144013269854765108))) (node (node (node (lf 13221798021) (lf 1130531059751780372) (lf 13221798021) (lf 13221798021)) (lf 59928820162629) (lf 7986815065) (lf 918828887084204048)) (node (node (lf 99517413531813) (lf 1130538762373087342) (lf 99517413531813) (lf 99517413531813)) (lf 15101272265) (lf 3162407) (lf 85765531222044)) (node (node (lf 64325255864357) (lf 134151559610406) (lf 64325255864357) (lf 64325255864357)) (lf 7852630117) (lf 3473789) (lf 1144006672785260584)) (node (node (lf 565315) (lf 1153040265150922822) (lf 565315) (lf 565315)) (lf 139104396091565) (lf 1080958479508570156) (lf 109956934729782))) (node (node (node (lf 81000834017453136398098436) (lf 16846225512) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 1663175) (lf 2089211) (lf 98961818288144)) (node (node (lf 31338833174565) (lf 135249057988616) (lf 31338833174565) (lf 31338833174565)) (lf 6510321693) (lf 3506487) (lf 918820090991263772)) (node (node (lf 93696104730989123407855654) (lf 17181474884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7449944167) (lf 13086605328) (lf 8265060173910305767468)) (node (lf 1630279) (lf 1144046262788374758) (lf 1144021519816441908) (lf 8855355999663247949896))) (node (node (node (lf 12147925125) (lf 1130522266879852612) (lf 12147925125) (lf 12147925125)) (lf 16174948557) (lf 14093884496544902398014) (lf 1144024264971190288)) (node (node (lf 1044936279962468516) (lf 1153040260990173192) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 8523604055) (lf 3490125) (lf 1008892084881113116)) (node (node (lf 516139) (lf 135255500439656) (lf 516139) (lf 516139)) (lf 1908841) (lf 878296495806578716) (lf 139646432886830)) (node (lf 57729796874309) (lf 141303419347153) (lf 123158389325910) (lf 9372026965513663807564)))) (node (node (node (node (lf 4630618117) (lf 1130537656016338952) (lf 4630618117) (lf 4630618117)) (lf 128106595131529) (lf 69826975260759) (lf 1134992876326060048)) (node (node (lf 120958896808076) (lf 1130534362850115672) (lf 120958896808076) (lf 120958896808076)) (lf 1098997070428668052) (lf 3178761) (lf 9371702679952213475356)) (node (node (lf 1062952877763625100) (lf 118758262374436) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1892515) (lf 3457393) (lf 900812290222784552)) (node (node (lf 16980091061) (lf 1153030369411907652) (lf 16980091061) (lf 16980091061)) (lf 68727060930667) (lf 1008898686447255592) (lf 9371846808334429126708))) (node (node (node (lf 4765048839) (lf 1130522264866586662) (lf 4765048839) (lf 4765048839)) (lf 114912724033677) (lf 7852597305) (lf 1135001672419213328)) (node (node (lf 8412526040113757855906) (lf 140754334695542) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 778267) (lf 3457325) (lf 1080949679992455196)) (node (node (lf 134702322573477) (lf 114361557975096) (lf 134702322573477) (lf 134702322573477)) (lf 7852564517) (lf 3383707) (lf 1008900880973807660)) (node (node (lf 1663171) (lf 9076770976141740277840) (lf 1663171) (lf 1663171)) (lf 9298240007368016167116) (lf 1144008874291871788) (lf 1144024264971190326))) (node (node (node (lf 112160656171140) (lf 16846340214) (lf 112160656171140) (lf 112160656171140)) (lf 53331750395977) (lf 14020088513050675347548) (lf 1144013269854748688)) (node (node (lf 57728185999399) (lf 7969876220142187741192) (lf 57728185999399) (lf 57728185999399)) (lf 1843421) (lf 3473723) (lf 1134992876326273052)) (node (node (lf 11437512784544503578662) (lf 17181491270) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7986798631) (lf 109964249595920) (lf 1135001672419557420)) (node (lf 1646665) (lf 62129856913489) (lf 138551552344118) (lf 8855446071655795523656))) (node (node (node (lf 12147925125) (lf 1130537660042870852) (lf 12147925125) (lf 12147925125)) (lf 132505178579145) (lf 1153061709118619886) (lf 1144026463994478608)) (node (node (lf 1044936279962452104) (lf 129751768203276) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 6510288977) (lf 3490135) (lf 8855446047466539712540)) (node (node (lf 1548459) (lf 17181818990) (lf 1548459) (lf 1548459)) (lf 7047028777) (lf 900827138327379996) (lf 1144024264971190318)) (node (lf 57729259970569) (lf 7986913395) (lf 1135030262339436640) (lf 1144037459110920278)))) (node (node (node (node (lf 9463472261) (lf 16845471756) (lf 9463472261) (lf 9463472261)) (lf 7969930299079227113608) (lf 139654554599654) (lf 900812289282998288)) (node (node (lf 1351843) (lf 1130534363923857512) (lf 1351843) (lf 1351843)) (lf 12618104422856315822150) (lf 3260685) (lf 7379472334386467536924)) (node (node (lf 1360147564766552106) (lf 135250937036836) (lf 1360147564766552106) (lf 1360147564766552106)) (lf 1990851) (lf 3424633) (lf 9371846801737359360040)) (node (node (lf 4228309039) (lf 1153035866970128452) (lf 4228309039) (lf 4228309039)) (lf 68726792233005) (lf 1144006675268616232) (lf 1008905279020646452))) (node (node (node (lf 11342520453) (lf 1130537658029604902) (lf 11342520453) (lf 11342520453)) (lf 8707854109071898132676) (lf 1693418338862825528) (lf 112155286683664)) (node (node (lf 1368103) (lf 101164197019656) (lf 1368103) (lf 1368103)) (lf 2056413) (lf 3440943) (lf 7379508363183486566428)) (node (node (lf 6936804533563976614036) (lf 130854232637496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15638241477) (lf 3506559) (lf 9297969755648862617644)) (node (node (lf 97926681079912863791333380) (lf 9003074076237361938520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9298240007367613317292) (lf 123158389325870) (lf 123151745466422))) (node (node (node (lf 5435957261) (lf 1130517868027969592) (lf 5435957261) (lf 5435957261)) (lf 62127843418129) (lf 114852565098911132447113276) (lf 123151745204240)) (node (node (lf 57728185999369) (lf 7969885227341442498568) (lf 57728185999369) (lf 57728185999369)) (lf 1810637) (lf 3178821) (lf 8265042150715703230492)) (node (node (lf 3825655849) (lf 134154378182736) (lf 3825655849) (lf 3825655849)) (lf 15638257863) (lf 123158389325840) (lf 9371954890327439704108)) (node (lf 40136939708425) (lf 1657386792527921232) (lf 1080973874818842696) (lf 9372026963314640552008))) (node (node (node (lf 1777849) (lf 1130522267014070342) (lf 1777849) (lf 1777849)) (lf 1990867) (lf 17249067261) (lf 139646433148944)) (node (node (lf 128654404575394) (lf 7674674273965792755724) (lf 128654404575394) (lf 128654404575394)) (lf 123709823844560) (lf 3440993) (lf 9372026939125384740892)) (node (node (lf 137451571396778) (lf 8707800052675719594040) (lf 137451571396778) (lf 137451571396778)) (lf 132506789388457) (lf 1080971123422527516) (lf 138546787303470)) (node (lf 57730333745161) (lf 16577880243) (lf 1135039060579942512) (lf 9298240000213807661152))))) (node (node (node (node (node (lf 1597573) (lf 16845438984) (lf 1597573) (lf 1597573)) (lf 128107132035271) (lf 16980549813) (lf 810733698323546128)) (node (node (lf 118759605043336) (lf 1130531063778312272) (lf 118759605043336) (lf 118759605043336)) (lf 14832836757) (lf 17248952545) (lf 1144046255204073488)) (node (node (lf 11068532865973856059404) (lf 118757188632596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1925349) (lf 3195235) (lf 1008898681950552104)) (node (node (lf 8389107757) (lf 9076843020541638803512) (lf 8389107757) (lf 8389107757)) (lf 1080992019110232232) (lf 92369915854888) (lf 1135039055815114798))) (node (node (node (lf 13221601413) (lf 1130494775867523092) (lf 13221601413) (lf 13221601413)) (lf 1679563) (lf 7986913385) (lf 1144006672784883728)) (node (node (lf 29140078370853) (lf 1130537662727225452) (lf 29140078370853) (lf 29140078370853)) (lf 15101272265) (lf 3178789) (lf 9297933718055750565916)) (node (node (lf 29140480991253) (lf 118758396592166) (lf 29140480991253) (lf 29140480991253)) (lf 7315726437) (lf 3391869) (lf 1008898681950879784)) (node (node (lf 17181409464) (lf 8560226107782356140102) (lf 17181409464) (lf 17181409464)) (lf 132507057823949) (lf 918841537910636588) (lf 9298239976024551850036))) (node (node (node (lf 42333143965709) (lf 16845946950) (lf 42333143965709) (lf 42333143965709)) (lf 16040730823) (lf 1024123) (lf 139646432821264)) (node (node (lf 126455112851618) (lf 127552476479496) (lf 126455112851618) (lf 126455112851618)) (lf 1810525) (lf 3408183) (lf 9297969746852769595420)) (node (node (lf 65424767508519) (lf 114362363281476) (lf 65424767508519) (lf 65424767508519)) (lf 16443547813) (lf 107213658325008) (lf 9298059827641410191404)) (node (lf 15369609413) (lf 17114734831) (lf 1008913530995081268) (lf 1144037459110920246))) (node (node (node (lf 1243022086335799300) (lf 140754334187576) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 12396716465226405969936) (lf 9335178535360133824700) (lf 1008916274136809488)) (node (node (lf 128104447385737) (lf 1153035862943596552) (lf 128104447385737) (lf 128104447385737)) (lf 16980353181) (lf 3162439) (lf 8855355975473992138780)) (node (node (lf 516157) (lf 135254426697816) (lf 516157) (lf 516157)) (lf 16577781959) (lf 756694358065217564) (lf 5771804718)) (node (lf 48933166964745) (lf 141303419363537) (lf 1135019267223158860) (lf 8855446073854818779212)))) (node (node (node (node (lf 2483101701) (lf 1130522262853320712) (lf 2483101701) (lf 2483101701)) (lf 119311039013061) (lf 8523800663) (lf 85767678558224)) (node (node (lf 85837127663780156267462668) (lf 140754334384208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 16443482309) (lf 3482023) (lf 756690505076899868)) (node (node (lf 1062952877763674276) (lf 91270471270436) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1925351) (lf 3285391) (lf 1008898681950617640)) (node (node (lf 1548445) (lf 7674737355146901635140) (lf 1548445) (lf 1548445)) (lf 15906726059) (lf 918826688060915747) (lf 7527172400960118521908))) (node (node (node (lf 7231862348606289805445) (lf 16845668388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 44535388872717) (lf 7986815033) (lf 94563771711504)) (node (node (lf 95119098552453) (lf 140754334629998) (lf 95119098552453) (lf 95119098552453)) (lf 778333) (lf 3457321) (lf 918820090991198236)) (node (node (lf 64324987297813) (lf 135251071254566) (lf 64324987297813) (lf 64324987297813)) (lf 7315693637) (lf 3506557) (lf 8855446054063609479208)) (node (node (lf 581699) (lf 9076843028238220197958) (lf 581699) (lf 581699)) (lf 132507057627309) (lf 1080971124496269356) (lf 1008916274136809526))) (node (node (node (lf 112710479093893) (lf 16846258284) (lf 112710479093893) (lf 112710479093893)) (lf 1958087) (lf 2056435) (lf 1008905279020367888)) (node (node (lf 22542605918217) (lf 17180983304) (lf 22542605918217) (lf 22542605918217)) (lf 8389369933) (lf 3522871) (lf 85767678771228)) (node (node (lf 11437512784544570728498) (lf 114362497499206) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 7047274567) (lf 98966985670672) (lf 9371864818334892130348)) (node (lf 12027736542807803314182) (lf 1974385) (lf 13086933046) (lf 9298077857433082495048))) (node (node (node (lf 1220741) (lf 1130531062973005892) (lf 1220741) (lf 1220741)) (lf 15101206729) (lf 14093884496544365527102) (lf 1008918473160097808)) (node (node (lf 1044928033423917192) (lf 9076842994153359736840) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1843297) (lf 3244369) (lf 1080949679992782876)) (node (node (lf 417835) (lf 134156257230956) (lf 417835) (lf 417835)) (lf 7584161865) (lf 107212853067804) (lf 109956934729774)) (node (lf 44535120437257) (lf 141303419314385) (lf 139651063988310) (lf 9372081008709192351820)))) (node (node (node (node (lf 2483200005) (lf 1130538755527983112) (lf 2483200005) (lf 2483200005)) (lf 128107668971721) (lf 69826975260727) (lf 1144000075715018768)) (node (node (lf 6509797393) (lf 1130537661385048152) (lf 6509797393) (lf 6509797393)) (lf 1098999269451923604) (lf 3211529) (lf 774704900902060060)) (node (node (lf 61026049810471) (lf 127554355527716) (lf 61026049810471) (lf 61026049810471)) (lf 1990891) (lf 3482023) (lf 8265042157312772997160)) (node (node (lf 12684992669) (lf 7969930296323065118788) (lf 12684992669) (lf 12684992669)) (lf 68727060930637) (lf 1008913530189774888) (lf 8265060178308352278580))) (node (node (node (lf 1122313) (lf 1130531060959739942) (lf 1122313) (lf 1122313)) (lf 130306960662733) (lf 7852466233) (lf 1144008871808172048)) (node (node (lf 8412490009117514285188) (lf 76974940848136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1007699) (lf 3506477) (lf 1134992876326207516)) (node (node (lf 101716973625493) (lf 118759604551736) (lf 101716973625493) (lf 101716973625493)) (lf 6778560549) (lf 3408255) (lf 7527082324569524437036)) (node (node (lf 1728707) (lf 9003074071839315427408) (lf 1728707) (lf 1728707)) (lf 9298240007368016167084) (lf 1144021519279570988) (lf 112155958018102))) (node (node (node (lf 112161729912964) (lf 2097403) (lf 112161729912964) (lf 112161729912964)) (lf 44535388905489) (lf 14020088513050675347516) (lf 109955995058192)) (node (node (lf 57727112241161) (lf 8560172030501967134728) (lf 57727112241161) (lf 57727112241161)) (lf 15101305037) (lf 3522875) (lf 1144000075715231772)) (node (node (lf 1515577) (lf 118761215164496) (lf 1515577) (lf 1515577)) (lf 6912794663) (lf 112163272884240) (lf 1144008871808516140)) (node (lf 44535120453701) (lf 62129722695761) (lf 139651063988278) (lf 9298167929425630068808))) (node (node (node (lf 1515669) (lf 1130538759554515012) (lf 1515669) (lf 1515669)) (lf 132506252353741) (lf 140754603163894) (lf 123151745466384)) (node (node (lf 1400875) (lf 134149814779916) (lf 1400875) (lf 1400875)) (lf 12986944728738600517712) (lf 3318163) (lf 9298167905236374257692)) (node (node (lf 2056381) (lf 135256305746036) (lf 2056381) (lf 2056381)) (lf 108807456308923179341512744) (lf 918841536836894748) (lf 112155958018094)) (node (lf 57730333810761) (lf 16577896691) (lf 1135030264486920288) (lf 1135039055815114838)))) (node (node (node (node (lf 11074084997) (lf 1130504670935449612) (lf 11074084997) (lf 11074084997)) (lf 8560226109437932765320) (lf 17047675122) (lf 92364748423184)) (node (node (lf 1368227) (lf 1130537662458789992) (lf 1368227) (lf 1368227)) (lf 1777753) (lf 3457297) (lf 7527046286976412385308)) (node (node (lf 1466419) (lf 17181212708) (lf 1466419) (lf 1466419)) (lf 1990819) (lf 3449251) (lf 918826688732299304)) (node (node (lf 8523341879) (lf 8560262135479863541828) (lf 8523341879) (lf 8523341879)) (lf 110016382146554406048989228) (lf 810742501865848876) (lf 1135006070466068532))) (node (node (node (lf 13490004101) (lf 12348489755) (lf 13490004101) (lf 13490004101)) (lf 8117504253868195217548) (lf 1693418338862694456) (lf 5771739152)) (node (node (lf 30239724216359) (lf 107761266884616) (lf 30239724216359) (lf 30239724216359)) (lf 1728715) (lf 3457327) (lf 7527082315773431414812)) (node (node (lf 9002857885867424759972) (lf 134152767569976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15638241445) (lf 3539327) (lf 1008900880973873196)) (node (node (lf 11953940559313576148996) (lf 9076897081329353392216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999) (lf 139651063988270) (lf 131948912230454))) (node (node (node (lf 5435957257) (lf 1130522266074546232) (lf 5435957257) (lf 5435957257)) (lf 62128917192777) (lf 141304224719085) (lf 131948911968272)) (node (node (lf 10920940896786378440712) (lf 8560181037701221892104) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 2072797) (lf 3195205) (lf 9298059818845317169180)) (node (node (lf 3825639465) (lf 135253889826896) (lf 3825639465) (lf 3825639465)) (lf 15638257831) (lf 131954482479120) (lf 9372026947921477763116)) (node (lf 48933703852103) (lf 132507192107241) (lf 1135017070347386952) (lf 9372081006510169096264))) (node (node (node (lf 12416360585) (lf 1130531063107223622) (lf 12416360585) (lf 12416360585)) (lf 16443449555) (lf 17249067249) (lf 1080987063388209168)) (node (node (lf 1417261) (lf 8707800028486463782924) (lf 1417261) (lf 1417261)) (lf 140752589652184) (lf 3473761) (lf 9372080982320913285148)) (node (node (lf 4094074925) (lf 8560262128882793775160) (lf 4094074925) (lf 4094074925)) (lf 128108474212521) (lf 1134996726765027356) (lf 139646433148974)) (node (lf 114912455614661) (lf 2007157) (lf 1144052856904466556) (lf 9372026976508780085344))))) (node (node (node (node (node (lf 13020446852) (lf 1130511267736879112) (lf 13020446852) (lf 13020446852)) (lf 114912455614601) (lf 1135041812513980596) (lf 85765531074576)) (node (node (lf 237595) (lf 1130533262801600592) (lf 237595) (lf 237595)) (lf 16443449541) (lf 1157564759124345056) (lf 1144052852273938448)) (node (node (lf 95119232770189) (lf 134150351650836) (lf 95119232770189) (lf 95119232770189)) (lf 1990885) (lf 3211625) (lf 8264952085320225423400)) (node (node (lf 8389107741) (lf 9003074058645175894072) (lf 8389107741) (lf 8389107741)) (lf 1080992018976014504) (lf 810740302842593320) (lf 1008905279020384308))) (node (node (node (lf 11074183301) (lf 16845537300) (lf 11074183301) (lf 11074183301)) (lf 15772262603) (lf 7986913369) (lf 810742494416699408)) (node (node (lf 88255274378863047984037892) (lf 140754334613612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1843417) (lf 3195173) (lf 9371720694350722990108)) (node (node (lf 64324987412501) (lf 127554489745446) (lf 64324987412501) (lf 64324987412501)) (lf 7047258181) (lf 3416479) (lf 1080956277062549544)) (node (node (lf 2097340) (lf 1153035867104346182) (lf 2097340) (lf 2097340)) (lf 132507057823917) (lf 1008900885470511148) (lf 9372026952319524274228))) (node (node (node (lf 42334217707533) (lf 16846028880) (lf 42334217707533) (lf 42334217707533)) (lf 1712327) (lf 1040507) (lf 98959670804496)) (node (node (lf 15436406946) (lf 129751499767816) (lf 15436406946) (lf 15436406946)) (lf 6510321741) (lf 3424567) (lf 9371756723147742019612)) (node (node (lf 65424633258023) (lf 118760409858116) (lf 65424633258023) (lf 65424633258023)) (lf 15369543845) (lf 94568939094032) (lf 9371846803936382615596)) (node (lf 13758931077) (lf 17114718443) (lf 1080962877555081268) (lf 918844280918343752))) (node (node (node (lf 10537312389) (lf 1130512371275055172) (lf 10537312389) (lf 10537312389)) (lf 14027432137) (lf 14093884496544902529118) (lf 1080973869248479248)) (node (node (lf 128105521160329) (lf 8560262102494514708488) (lf 128105521160329) (lf 128105521160329)) (lf 6510338135) (lf 3211591) (lf 9298077833243826683932)) (node (node (lf 499755) (lf 17181638744) (lf 499755) (lf 499755)) (lf 16577781927) (lf 878294296783290396) (lf 123151745204270)) (node (lf 57729259986953) (lf 141303419347177) (lf 1135019269370642508) (lf 9298167931624653324364)))) (node (node (node (node (lf 4630585349) (lf 1130531058946473992) (lf 4630585349) (lf 4630585349)) (lf 128107132035269) (lf 8523800631) (lf 1008892084880637968)) (node (node (lf 120956816359564) (lf 1130531064315183192) (lf 120956816359564) (lf 120956816359564)) (lf 1098999269854691524) (lf 3514795) (lf 8264898035527627112476)) (node (node (lf 1062944631225090188) (lf 101166076067876) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1990887) (lf 3375473) (lf 1144006672784998440)) (node (node (lf 2072765) (lf 7969885260326791331908) (lf 2072765) (lf 2072765)) (lf 16040943787) (lf 918826693899681832) (lf 8265042163909842763828))) (node (node (node (lf 2617319431) (lf 16845684774) (lf 2617319431) (lf 2617319431)) (lf 100344827939109294114947084) (lf 7986683961) (lf 1008900880973791248)) (node (node (lf 99517413499013) (lf 1130538762775740532) (lf 99517413499013) (lf 99517413499013)) (lf 1007709) (lf 3375405) (lf 85767678705692)) (node (node (lf 93091568025198314593337380) (lf 17181229094) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7315693605) (lf 3539325) (lf 9298167911833444024360)) (node (node (lf 1614019) (lf 8560262142076933308496) (lf 1614019) (lf 1614019)) (lf 139104127590605) (lf 1135001675037114412) (lf 1080973869248479286))) (node (node (node (lf 112711552835717) (lf 16846274670) (lf 112711552835717) (lf 112711552835717)) (lf 130855844004038) (lf 2056427) (lf 1080962874132037648)) (node (node (lf 57727112241189) (lf 7305793433487435923464) (lf 57727112241189) (lf 57727112241189)) (lf 6241755165) (lf 3359035) (lf 1008892084880850972)) (node (node (lf 11437512781245968695334) (lf 118760544075846) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 7047274535) (lf 107214463729680) (lf 1008900880974135340)) (node (lf 15503794375) (lf 62129856946281) (lf 123158389325878) (lf 1008916274136924232))) (node (node (node (lf 1482901) (lf 1130533261996294212) (lf 1482901) (lf 1482901)) (lf 16174948553) (lf 115457101795695841518534718) (lf 1080976068271767568)) (node (node (lf 8560118005452542083208) (lf 114358605185036) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6510338129) (lf 3408215) (lf 1134992876326535196)) (node (node (lf 94905178124558540946620442) (lf 135255768875116) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7584161833) (lf 810737553593761820) (lf 1008916274136809518)) (node (lf 57730333745221) (lf 1085498367919587536) (lf 1080987066810892384) (lf 1080987063388209238)))) (node (node (node (node (lf 4630683653) (lf 140754333794312) (lf 4630683653) (lf 4630683653)) (lf 128107132035209) (lf 69826975031351) (lf 810740295393411088)) (node (node (lf 303139) (lf 1130538760896692312) (lf 303139) (lf 303139)) (lf 1098999269854576788) (lf 3293449) (lf 6641602571436743295004)) (node (node (lf 1360121175480811558) (lf 129753378816036) (lf 1360121175480811558) (lf 1360121175480811558)) (lf 1925315) (lf 3252619) (lf 8855337967672552390696)) (node (node (lf 16980091053) (lf 8560226106682844512324) (lf 16980091053) (lf 16980091053)) (lf 68727060930605) (lf 1080956280485314600) (lf 8855355988668131672116))) (node (node (node (lf 40134926016521) (lf 1130533259983028262) (lf 40134926016521) (lf 40134926016521)) (lf 130306155323533) (lf 7047159865) (lf 98959536537616)) (node (node (lf 8412526037914533249156) (lf 90169080578056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1810643) (lf 3359023) (lf 1144000075715166236)) (node (node (lf 134702591025317) (lf 127555697705016) (lf 134702591025317) (lf 134702591025317)) (lf 15906709733) (lf 3441023) (lf 8264952087519248678956)) (node (node (lf 11953940561512800755778) (lf 9076843038133824847960) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 9298240007368015970476) (lf 13086670894) (lf 1008918473160097846))) (node (node (node (lf 112161730035853) (lf 1130511270958104632) (lf 112161730035853) (lf 112161730035853)) (lf 62128917192781) (lf 14020088513050675216444) (lf 112155286749200)) (node (node (lf 57728185999397) (lf 1153029265873731592) (lf 57728185999397) (lf 57728185999397)) (lf 16980386013) (lf 3350935) (lf 7527172387765978988572)) (node (node (lf 31339772813353) (lf 127557308317776) (lf 31339772813353) (lf 31339772813353)) (lf 16040927463) (lf 13086933008) (lf 8855446056262632734764)) (node (lf 48933166964805) (lf 1657386792662171728) (lf 918844288233209928) (lf 9371954905720602493000))) (node (node (node (lf 1515657) (lf 140754334285892) (lf 1515657) (lf 1515657)) (lf 1080987069898653896) (lf 140754603163886) (lf 131948912230416)) (node (node (lf 3154485291) (lf 135249326424076) (lf 3154485291) (lf 3154485291)) (lf 141302345474257) (lf 3375457) (lf 9371954881531346681884)) (node (node (lf 1466539) (lf 17181868148) (lf 1466539) (lf 1466539)) (lf 132506789404873) (lf 107212853395484) (lf 123151745466414)) (node (lf 48933703852041) (lf 16443662515) (lf 1144037463741677664) (lf 1144046255204073558)))) (node (node (node (node (lf 13221568645) (lf 1130531059214909452) (lf 13221568645) (lf 13221568645)) (lf 8560262138234951729288) (lf 16577872102) (lf 1008898681950502928)) (node (node (lf 1400995) (lf 1130538761970434152) (lf 1400995) (lf 1400995)) (lf 6510288983) (lf 3277077) (lf 774704903586414620)) (node (node (lf 3691421747) (lf 1153056755543883812) (lf 3691421747) (lf 3691421747)) (lf 1597603) (lf 3187075) (lf 8855355982071061905448)) (node (node (lf 8523341871) (lf 1153040265016705092) (lf 8523341871) (lf 8523341871)) (lf 132507057873101) (lf 94568939175980) (lf 8855446060660679245876))) (node (node (node (lf 13490266249) (lf 12349038648) (lf 13490266249) (lf 13490266249)) (lf 8707854107422429315212) (lf 1693418338057388088) (lf 123151745138704)) (node (node (lf 88859811084653856798556166) (lf 108860778528776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 2056403) (lf 3375413) (lf 810733700605444124)) (node (node (lf 9002857885867424759956) (lf 135252279214136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16443613413) (lf 89620666875920) (lf 7527172396562072010796)) (node (node (lf 11953940561512599404548) (lf 1153056760107286632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 69826572574767) (lf 107214463746100) (lf 138546787303478))) (node (node (node (lf 1225023080250834952) (lf 1130533261190987832) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 53331750363153) (lf 141304224653533) (lf 138546787041296)) (node (node (lf 128104447402121) (lf 1153030365385375752) (lf 128104447402121) (lf 128104447402121)) (lf 1810589) (lf 3227973) (lf 9371846795140289593372)) (node (node (lf 12416622761) (lf 17181573200) (lf 12416622761) (lf 12416622761)) (lf 16577847527) (lf 138549404860432) (lf 9372080991117006307372)) (node (lf 57729796874311) (lf 141303419363565) (lf 1144024269602144328) (lf 1008918473160179788))) (node (node (node (lf 14563844233) (lf 1130537660177088582) (lf 14563844233) (lf 14563844233)) (lf 14564352149) (lf 17249067233) (lf 1135030259721961488)) (node (node (lf 59926403915789) (lf 9002947933666353479692) (lf 59926403915789) (lf 59926403915789)) (lf 140752589652176) (lf 3490145) (lf 8264916056523206393896)) (node (node (lf 4094074909) (lf 8707836081472738623544) (lf 4094074909) (lf 4094074909)) (lf 1080992019110461640) (lf 1135014318951071772) (lf 1080987063388209198)) (node (lf 128106595147973) (lf 8389566517) (lf 756690501989793808) (lf 9372081019704308629600))))))
set_option maxRecDepth 524288 in
private def p15132 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x29de20b846a94eb0674207846a94e70b4c17e4a7182c606a2537c345016529b6294848b088129ae08580f9076529a601489f28163009c0584a67867a02ca532c2d9012505be08d84bd02dd298e1a3820d0225298626784af0209132e265829887ef05ec1fb81208273009c1a28139016d083e19d820f022700940894135826a02da04bc12b012d0cce19c837e812f0ccc04b49f7837627dc1ba4a5f802e04a404b43538662005c1a94a4186ae2902253c347016d084600f8211008112561a380b489270074058420b841601021a9c3530379049600f8213008102fe24a8493094e12ac04b8a2d017e03040be812501ee066c2688a5d898a053250fca1f142109fe142827e94b70c341d94a598456289a52bc2d3052128460098a1094ab0fd42384a4f86b20e0a522c18d012129061f1837e89bb0d6426e49df93be243a50fc9f71431287650c8327002e141c4fe81bc94330c9c1ba4a11845a289a4f9c341039127a624281a893bf2454069890c93bb0d8c062497d86d20742299c35b03a10d9e1b3841a8a4f111450e4513888a144a28ec1851489031e04e80c68a2f06144ef4113835e044a28ac42512f914062228a1e88c7118c50d445b85c627a2054c44508b5025e04b80a8811b021c04641b7835606da0dcc1ab037106fe0d581be817f026405f4469888e11a2237c44708dd11ae223846a88cf111c23344ff888a2772276c44513e5115e222845688b3111422c446d888e11b226cc1ef149d133626c84cc89d7140427f44d78a0213aa24cc4d7093112b628a84ac893b145424e44c18a3a1302268c52709a113a629384e8898714cc26144d38a2e13b20b7c4d302dd1346268816e89eb00cc27a432f81362902053c32f014d073601981cc8a07112450c40fb813e03ea23ac44b08e902e604d80b8816f026c05b40b3813602ca05ac09b0169030e04e80c288c31124230412181420482058c09b01611196224846488ef061c28141c9835e0722119c44b08ed065e0d78a1082e70b840cb411384660722087c10f02e6044a527c017149d29260d88a488a0b0d04282447186be11c2529c35f07160c82528c225049d282604e8a08837b06ac0de40c181320302238c4710831293e0d58327037909fe13f82c283a306c40e849fb844a0b0a267c533099e05ba120c2db0481148623e81a689bb0fd420c4297813a27ea149c293056e0a5a1a9c4dd0a4200cc1a944e78426139a282c1af004a14120a2c09902890e761c4839c949b0fec0bd450584720722180c5210a0a0c02062c09d018907fe1ad81ff09cf0cec1c1435389ce07320a2c3530289292e0d5800f037913d604c83550181125e27a849694930d940e8414380e605060a181710281291e13882fe8777026c01180b0876f0b4c15282fa860b0eec18283b6948b11141668047143e0e6c0828a438a5612ce28a84b294830d1c05c45258236149429384b893b30fd420344218236111c4ec40a7812e004407f80a6883b10741878420947f0ae41274a3d85a60bea29ec18b034d135629e816f09b2135251dc14d147314dc263c51d098d28de0298112937b027c0034145828a03020e6c355035a07324c1c9bd086610c44c149bd931210dc4de497d8852109c4be4a35813a0d8c1904a3388960b0a518c851084a214a4e9c44513a50fe6190844d07f20b0a345c61b0d16025438a451b86ae0e0221ec529087a122e245851a945f02f4493451f85b608f20ddc1ab0375139628f84e4945b025c0534a2b91ee016c4ae4455888a1152514c05900ba23ba13ec27d0585114e2228452944f06ac19381eb03752896112823c94470b6c0e0823c9443100c2008320943f06141cd845888c7112c23f847506be063c16b84630716285a50ec2cd072a274a50dc44b08fe11da50cc2e108c5285e224846108c60fd419f832081c3026c00e8345026e038405b4a0d939a13da146c1b114190a06140828d058511e62258478942b06bc04d802b000d284e16d82c294230d1c01581c889c313d427044a78a42129a507c3f5083d283610181d09417011402386a2818f112c063836306ce11e2504c3670189281e04e80c6832b06544e3407180e2001a502c06d000d0c5618a8406938f0b7c4e34a0385b60a42500c16313d914360c781a6893f143424f450b8a2e142a4ffc44908c527f629084dc93f70da406244b18a4e12c2279c9cf09f113c624584f0899713cc28084ca93f30b8411f49f585ca27d2239c44b08e527de26e85210a0d27d60cc809293e70ffc0c0845693e30e2c1da45318a620f5a1c3c35906fd0e161c28303070d0f661ec85318a6214cc287451393ba0e5c29583d7091b123428949dd830627724edc15913b527be4e6852293db062c0d149e382fe278a4f5c1630345128e0b084a293d3013404949e7813e02840bd41978892065c1d8846493cb0dbc1ec4503888a140a248c491098605324f1c44505a20ffc22b44a18a4e12824f0c1b3036a0b0a4e8c9d107b5277e1cb810493bb0b441cb8458927724ec238893e93b7047c0a6450385a2115a255c51f0955122624485030601276623689d78a7212f628a84bc93ab046c28784b78a6612da4e9c3d708b2274628889cf8a4e14924e6c5330a61272e0af84a38312068a247c48f094527260cc82e5138f01a404849c5862a0c3420f49c3807e0212113c2270475) (q (ReplayFast.packedGroup 6 0x21c07b819b023605bc25c84bb055e128425884c7011a0404094814c834b019c23a823306be283c1ff89768153019c55c8233077a27740d4807715520c1c23980b3119a036402e872d0a261a3a033c50d15d2019c3ff86f715721e8c054818b14e206943c187310f8a2c7c0aa811f162e2c3c26640a980ce1bdc55c87a30ffe2a4c3fe875b072e0b443c180f707fe02a2171c19d082e11bc51c8a88811f02f40ad8adf1511019e286808e809b0b8c033804c811f14f40474147897a14e4234408f8eae2ae40d48163083a023c3ac87a10f861cbc58780a506de247c53389be811f055404787370e9e0bac1ff86fe811f06140478787028e1d82047c397011e25c20a3c3bf088e0e5c07b8147095e143c550805b07ad25ce0ab819f150d1d5e29e89c70eae29c439686f300862ae43cf80a516310ace1b782cc816302c4585408f862a27c44bb897307fe0efc3c0404d809a023a0a5c9cd088e0acc0a54b29918623140f188be87f30d941fc4b0981ee05f42684ae9831a069a4f8c9f107162ca23f3cae90fce1d641cc87fa95d32c241ca8ae896132c243ab445b93ce0b8c22d8b0496630d0c1d94b2f87fa2a9a596c11f025d0eae1d58481164111be175846e9657026c04e80ea80a7006c0294b2986060f2a593c39107fa11921adc35b06412c9616e8a169647273454d4b2185ba2aea58fcaf50ece06743c14b1d84f6048258dc93d062a24e219fc19d082e28ec53b4315867e0c52248c4910a452c6647c83bb12392c5e4f187a2962b278c4f78518861f0ce41c0830f080d129e01584a696270ce42034a8f85a22a3a588c1b5035e0a3a57fcb0f15fe1f12587c40f08221fca586c00500a11bfe3ab873d0dfe0dbc53d4b0b85b608fc15e829496130e6c3f24b07872e02a2501c1c1140511be20b846e95a30894568419385c2140c1d18192960b278400340a9830a041452180a8828f067c25b81468297066c4e684c30296133a1aec0e901e60d745034b03833e0efc08d4af58336067c3e240d781ae249a549c6f700861d6a45bc2bf05760a421e2c47d078913a61ab8af482ef096c0cf83bf09d1036606c89151526231206cc8b701aa0364486413382ee04cc0864193889211d4119835f032511a60cd84689603233449780cd123922de45b80cf117125e6207897895ff10343dd4afd83b2236257dc523139a29da57cc8051082036c4254af78a360e0457ac35908f12bce29a8a7688e70e0428d835908e52bc60cf851887b309841ec4aef898e053a576c2eb1535018e03187c285670acc2354aa785ba1192234c40f154d052e0a58468871f0e3c07d419393c2285a032c2dd03260192077c03b01dd01be08e806e878b0f1411944058752140a032c40508c9018e39780bd0f010006032800100c50ade15b82bd047d03e622780f902f5051e0a3811882070e5c07b8102829705b408a814a8a5f273c22c4143815e050a266ca89099a14ba575c2db15b917c607a817a8bdf17bc2f8832095d30e5c3a54ae784f20a62572c2db04752b8e011805095c30c1c181841e959b06cc5664adf82da046256ec1c1047501c616f807095a3099c51142cd872a096c4e8839505990f061e083c306412a160cf8a8494f7067453d4ac9869e2b4255bc02f1591287e0f58a1e9537067c54d445582ba1152545c191151529de0ce8a76874b0d141d24a9f831e2ada4c1c185153d26064c18425085a10ac4c041098686042224ac02b09292ad60c78ab4865f00ac1974a538466294c23a4aa9846611d41af841e93eb2aa40804093812627d402a407180e20242037c19300de101409f4a7785d629da56dc47d0465051e4e6846d08d20acc0a384ce82e31204286416982ee05c4055810c82a30eb408841098046042405c414f82a205a40a74ad985f2121a56bc16301d128b600c83351459297e19a8a5e84630c9c0dd41fd83fa08c40cb4ad580462b52565c33715952b561a1810901692b4e22e829495a30c9406a8374959f0b440c38458959b06c41274acb87ce0e0218ac315076908361a0820d04620722564c0d100712aae1a28294874b04dc059439f873e0e9419049f593ea00845554ac7932e238c0ed89a495570b945554ac5875208ea555c199012111561ff8185072e1154294852b098212cc5554ac388fe2ae255ac2d715692b0616484ec8a3b03dc28e4abf84d20bea55ec2a705f92aee0c789fe938f06344e34ab9831205840d24ab788f60692298c2570a612ad624189fe859b0b3422c4a6181ee2982559c43d08ed2ac61a180b2955f111c22287dc955b02f408b42b185a6291a117c22f05620bd2555c0a502062aa60b6812e954f0efc2344aa5896a123c0464aa3890206a2550c0f702092a7e1cd82cd0151140616685009523089411d43a7882205321d0c3a707420c8228cc2eb1521144628c843e89d314c41eb82b109d2144254ec2e914e92a6e1df846c953328e42354a9786de10fa547c181151d29ee207846b14f610ea54ac9cd08d92a4e0668926952310342354a8f826213042948456951b0dbc1ed445393a2114a545c0ab02792a2605e814a950f047c20780bd0296131c29b8a748f57103c3d54a85877e14c2541c52d09d60bd2298c53108d913a6274822e94f3111c20b811f14f12a060b1829694ff14d44e784ec94fb11fc0d34a7b891614da53cc4d508dd) (ReplayFast.packedGroup 6 0x10b44204215822621b20ffc42500960a1a09ac23b047a08540ff4027804e04d2143c137112908f6212802b112908ee004888f0096228210ac137041b10244a9886483ff0024025811191421094458404b8892112c56c40098012085415f82bb051e00ae40c8139116d002640c838507da2152000c1d3005604440008009032e24bc0ff820d00961752107c44f08920fa41d9420d841a07840ed8868841b202c0ea880683ff04440e98009032e00ac000892f1012219c0f688790096220a004c00103a620641068495119a0d5c1c28009075a083c0ff420d800204440158175125e05440d3804b85f21124225804a82a3206416082bb047a2b5411d404b87da121a004c81905820aec0048495047a0fa411f400982f205d40a84001841a044401581d31032198c407887d092a129c0cb81e503c203f409182290ed622145318289103e20ac00480590116012c000849f09350836088802b0896205c40681e703f621ec143887f083a0832406c817089620240f1880d050e204c20e89aa902f205c40481d9100d215e224844b090d0d1e0e980408223074c4df402b83a600ac4df811083fb020c424402b932627c40fc81fb103207f424a8347085a109442e8137111200ac44a43478362026c15d844f05820d1c1fc8819092a225c015888a83fb11342258113110221d2089c42d084a215c09b88728223026c4f88807068e06c415d844f05820fe440a81d306b6203c08981111015044e0fa880d050e10944094111903212541a3817902ea07f4089811093e3264c0f981d3100a26fe40c850e9357109440a499390960d6e04d833d06b5262e0078a5892e30d0c4264369889e11340d8836892cf1134225836691bf1134225888186ca1062431c43110f508362128880805700ac0bc8175041920664a58819055f112c09b8851084a237a09bc44d089204dc15748199296038c425420d94c60834088435b889e11340d8835a8017113c16082bb10ea219c0d883f880130024005881890bb109442e828710c5254e224844b15b22172484c361119a242243bc2451021205e0f381f310cd1dae44781e710191d963b2840d0ed5175643b81db102d17362ea840d0b99252e0ba81a2925f24bc406887b03b621aa497c92f100e0794433492f83ae07c4404485b911610b442d486590ca10b44594909848a21a2475c43710f52176216842b10b9237e20e885291af0d8442748cd889e113404d81af068e0c82195c32b045606da333c42d1155198e43e886d03b6203a1d4c18f075114fe29f8683073619ba29fc399072e19c2281c2d5148d13ce1128a128873003c19681bc880b101421c88de88c3259c4a981d7129510e64c981f11355101620288eb03b6267a202c1d703ca235a201c0cb125d04b6096890888030b6c11f42b9857a0ae414743af875e199c129866e875f097c12c87ca84bb097413186628753120c23042f185a20bd42798476858b063c24181a6854709b417d412986de056c22040af859614fc2a080af119a0b140c783af0252185423d8abb08c2100452941c1831e120420241298596183409488cd055a09ac30881c11536180a0e0c2cb015e2334094826b0c22099c304836d081a0a7c0c782f1055a0b1429b848b08720ff42328391054504a616588cd015e063c17882ad03820ea430a847b02510ea61c883a90c220a8e5428602838302bc165818f05e223341628a910a0611940e0828708f6120430486150c221834151840d06da26cc26e89ae875f0ebc201846489ab111c07b84d5153502fe1698abc802b005405f492782fa27d248fc19d14f1245605e892c86d30da419048bb9172064646988bb11cd043604d810c827b0b0412740af85920b2c3094073832202bc09e8141014201cc00340af813602bc00346d784b2097c36b48cd85960b1c30541438aaa094c2a94133832202bc0a18133027522e645c899d03b626a2086c09f0219230645c88d31177076446d48b983ce07cc4c742e586860ee2049c2e50125034646080d11245054e0ce8a9902a522d620786cc887f122c21f4133832204ca0c9c1931452016c45a47579226249406688c28ab3026c2ac44af88f21d5c25741ff844a2b940ff824e8eb70c2c18c83b88dcf007c0e4428385920b2c16386e684fb0a0c13e4759949211e23abc31d0626107a37fc2a90441156604e80e88a27268c4d781e711c1143e00e8040899b0d2c1ba44bb8976248449380db117112ee25d88c501a622ea25dc0d501a224da25cc33d149d12c60cd8a88895f001c237c31b0622107a1fac4af154104661fa846f04660f1c1e48ae900ce187c31f864d08ea102411983bd0c1e196c0ab811f033602f454484c50992273c25e811901ee18bc0c5855b0ab212c44f1867e89630b745108460895f2c8c25743f588de019c32d864d02b2193411983c70792156c2ac847507ea19fc0c78b2487eb058c23a83ff13160fd4554446f83520554237447387fe2a3a237c0670d02193433e865b023e103c0ce863f029a28e423443fb823e2c22157c345080d06961fa84070606283a033cae900cd064e51488c080cf14f4033416f806e2ca2094c44b13ce064a033c50d00cd046e01d80e881530fec09040679572019c39b87a114e202a2033c067157206943fd87590352058c3978aa9014a0c1c1b7847301662452080c11f02fe))) (q (ReplayFast.packedGroup 6 0x262c4fe850703710026426800f0026206456a8009045a206a004c09b036e0d0c1ad8009001621b2007c843036e0d6c4258027001e06dc009825102a2000440c844b064e289c26d89fd0956141c03f8723016a026401583cd099902d603f81b7004e02d441b834f005e030420780e0816b06dc04d8369068a044203fc1b706b6009c04d884b109a03541a18369105d009e004802706b62112013c027036d012e1548040804f012c4258027100900ae0d8844f089a026c1a188d70641009e03c81b1002609440a8844d013600ac03f8431085622944578099004e0d941d0407f8362113c16082bb0136224444a8343084a0fe444b404b809602d403f824d113501fe03f824d10e101fe40c8297002606c4000844f089a026c427836106420d14069883b00fe10c4419407f85760afc03f829481a7036c0698851108210c40fe40db869e0f5419283750a0e27f41958850816b012c0d8844f089a026c407881106c20c841a28813084a237c40a404b900a004c12881510002012c1a283d1077a0e4412882bb057e210c1f7822b0f960824147404b80260f441de8391036209440a88001089e113404d832110860fbc11581cf0f95004e00981b6802f0fb41c0401386b6212c00480db0026219c48488708027036c00b80130012012c05a880910b201e4475404b809602d605a8876809704dc004880910fe01e44314013836e036c00b8013000220640898137048a22a409a83cd115a012c2188892826b0a5c41c81351591044e06d8017027209144308113051904e606d8017048a224c21b886082270d9433340db802e004c192836b000220641c483cf069606b40db82af108620144208af90356003c06d837513fa142424b8139109210c426c8ab70226214209cc44b04061c6c2c58a490e260c0420988528227206404d83450272044a06dc34b079e0c9400088190a0e0dd456480db052e20c20dccac9105d06de0048844835b002442280b5903202d209ac50713fa10e2089c3691049004e004884506b6212c12280128223229421280e191be25ba009c81900260a5c40c882f01aa201405ac2070a1d004e0098009013621bc1a1800b8226002a009c0130362000422782c10576026c427884d06960d0c50c83f9079a214c1068855085607fa009c0011032141c4fe884d15aa206c0098231045202641f588548063206414b4017801221e41ad8885002e002443c835b110a06c422782c10576026c1a283f9026e216a013c44f08920b9200bc889084a237c4454009826a20640188009067a146c1f188548013210c40c8009045608b400b889915aa207a00bc0311086002411680168013212c0048151016a02640188843000220644ee80171422136c26f84e509a6016c0e6826507aa20da00bc81913ba206c4178023002e00240e5881901aa034c4028027108102d60188017001202d41f88819089a212c4ee882f01aa034c402884101c211c451840b580620f7c42a4099889e112459840318396002409e40278082020c10c4017908600240a881ad00022064227844d0892112c04d8027002e026419680b5067a00c411587110e4216442c6872303760c8426d834906ae0d641bb871f07a20e4c455840b091100c604c832d004e005c0308009000222dc0de84e3093200c403c880a806300c401c40b5804e018415d82bf155602641968027002e00240a881ad00022064227844d0892112c04d80b50222221411587210b22163439181bb0e3e0e4c19084db07a20d24255889b091228d41af8835113e105427a4111816a02640048151103204d411583d50e3d02d60138001079a06dc1e68099065a009c00b800902a2072c0008819089a026c442822b0e2216440dd821d09be007428580b501fa0e741e0889a8133009c00481510002113c2248099110e0d0c1d983cd022222140dbc34d1439026601380610012054400082bb057e0a541a281370132206422581b703721cac207870a8373112c20684110e1d06de429844b09ba212a04cc44f08920d3450e83cd07a60ecc453885f114610b452a896e804f00240a8800110320aec224844b057e209c09c828f026a009c009822d0e22164439181b9054a27f438e8507081a026410a81b7069a287c1e6848710a90856227844d0892026c19e832106b20ddc1d9896e8133000404c8215036f112c20e889e804f04d440c882702720afc15d828f00120544000844d0892112c11d823d004e0e4411587110e4606dc15289fd0e3a141c20680991142227c243847107dd02661a683d51431009e40c809912e2009a04cc81902720a1c11d828915aa026440e428990be10cc44c42879032229456a8820847b0c9c198889c8477085440c881b15aa213210ac33d00022064227844d0892112c04d822b0e22164439182a506421c741ac8377081a121c45941358012211a088c3e711190266219881e8013002414e802b00120a7415d82bf051d00264a58009026e0aec15f808105290026004800110321134225886b112e04dc44a80991052009c181841881331134225836706a620ca004c23b026a002411e8215026e0a1c004881900f204dc1a881ad05760afc44e880f06620fcc14484db052a009c1818343018a226441a809909120e2444d83e502210a26198800114950a1e2128850847b002411e888e847708ec004884a8477) (q (ReplayFast.packedGroup 6 0x4c41f1899b134e076c47240c580620f142ef8031078a01f42f4802b0172020c0d483e3036206bc1298957128a07644a640b98172062401883e5034d02e601883e107ca0f1459083090636101c188841b017203142fe89790ba503161ff85cb12f216fa05cc3110636106c0e989c080fb01f401881b3035e02e41358ae4817300c41ef83e112bd01f60d981af04a22b94128803100fa0e441d680b9018a0f7c57440c580620f141de85810afe15ac17482c9030a11642b68523033e2a5205cc0310722094403e83c5077a031456782ef012a148c4e6856308da06742a84031837a081c0de81b90062112c0a84031806202e412881b3035e2b9409c8064806306f418b830907660b6c01840b981ca06f405c847f08f607fc18b8309076a01941de8b0d040603840f682090a9202542b54209813208240c289d2841303142bf40e181c217ec2d883990bcd02e605c81bc840f0b4c0184203836606bc20040e581ca06f20ffc1b9031607f603d81a283e7062c53e41ed8af6019404a855c83a7173420784110bd905460d981af036a09fc13e8150837b0c5c18883ca83730c4418b81b9079504e609c855d04b2178a0dcc1bd049206c40d781b9043507360c681a2837b0024032802b00620b7c0ddc573012a154a0dcc311061206c40d78219007e0e0209cc257027106b61d7825704b904c60d881af02622b1c0ec817983ce2342098c1b1035e263406089a481cb0b7c01840c5812a158205cc46f08e9026616582c70ae9019603289c70af101f617080e480cb0c6c1848311062e02642f7817902aa16ec25185c502fe019403e81ad0b9e047c09884bf09822734294846913c617dc2fa847b023101f61848311000a01f40b18595016e03141c080d8813302e40c581790946022418481b1000a06bc0dc807d0102058c01581b7016e176404c821f04360fa451b41b98172128c2e28065035a241c0dbc30906360eac20340b982f2128c0b180b8835b06bc0da83fd07fe05442fa40b98612001405c85a90b7617141888595018a029448680bd0b9d05e60d685f5089206cc0da8178835b128c2e282d102fe0194276852d091e02340d1818b0b52010c2ad41ab86de25aa0c8c311061206c40d781d306e60e0c47689a103b626b20bcc2dd0585054616e829480cb01940a883110636173c2518191035211f42fb841b081e05e20c8c5f506220c24002831b02c2058c2e284070b9e165405b83ff123202942d4818b0a4217dc20d840f12e9054603283110636063c24085bb0b9e281c53885210b2a17dc20d80bd081e24b2032c31b0622054403285eb00f6173c20f8411094605e62fa83090636171420383ff02b22622032c1790ab6019c23d85f706360c2418883170bde054403085cf035e06d4154806505ba0a542ec85eb0b8a0ff41b682eb02b229ea0bcc55b00ce01840d781b508be2b4a0a8c17900c20c2418d81af02c20a4c0a8840682f300ac2ec806106220c6c4e185eb0b2a173c20f80c50822056c49880bd0b7505460d781b505ba0a4209cc2630aa904de0c681890ae1042e50682f481cb06cc0d78ac480130b4c17d827100120c44184837f04da28f203fc8c700b223ca004c07f13d229cc00480d385aa2afa004ca3d01a6120c03f826d0011038607085e3073616b2070c395072e1692004c31706120ecc01585db0bba175c1ca88910012226203fc07500fd00ae015813703ba039407081af12890386015813703c603940d7894903a6042c0704137835e03940d8894281cb038401581d703de07a40e98311061206c44a680b512a103860d881af08c101fe0d781b514ad00ae0d78151005604da034c0e7035100ae09c802b01c2039c06f8151019224d4492803300d21294255814508de2592034c1af027200ac070894701ca244c03f896301ce24d40648a2d14be029c07e890511e201a4586410b86220c2405a40e182a203840ec896081c306bc4a3407f83a601fc11b80e080ff01fc08583e907d626e2085c1b3032208d40da82c3062e0c24224817502f2000408583b480ff064411a815103b201fa0c8c1d301c3064407083eb137205440ec81af133d038618b830907661124070419186120fa410780e184ee034c07041518362253a09cc005068e00aa09bc95503aa251a088c18b0a4100ae0d781b1022204d40e9831106120dfc0d781b1022200ac09a83ed080904d645c81e503f607c44c841118056044409c83ed026a04da09cc1af0362101209ac1b1035e04d406dc1d703c62352015c02b01b504de0d881af03210446184831103a604440d781b111820dfc473411186120c440e981b1026e075c0884137835e06c40e983110612233c46981e306fe235209ac8cf022707bc46e411183de0dfc46e40e1862e0c2417e82d70765036e0d881af01b6234c46d81d511c1036e0d881af01b607840f6898e81b706c40d7899503b6268a06ac2e70aed034e0d981b505ee0b0a03fc1af00fd02d61f6837e805700ac0d881af016903060f98afc816b02d446781dd11a102d60f481d711b100ae0f8802a81330b6c588407f90d62782018c44b13c100ae0d881af03ee07944c64027830a0e5c1648458802706a40d1818f090d003e007872d06da1c52007c36f06e61f4a005c2d70751002621b885e800328540db80311086004c0048001004e06dc1ad884b07aa) (ReplayFast.packedGroup 6 0xc64242800d076a2134034826915b900c600b830b063a004422484070372214200bc01102ea05840d14015813a026c425882d019e20ba008c1bb002201dc00a4011802a00441c883130616000c0d1818d002e16bc02080310b560e5402d85a2806306242ce85af031a00c42b44041813a026c0754031835227a423e85a713c616cc29189cd153a167a00bc015034606340c48011013a0c7404d8041009606a4589807f07da005c2e480a502ba243a00bc09b013a012c064831309ce0e44001839b002e00c42e040178136000c02883ff002d01fe04d809d00960324189830b070101a603485f907321792034c39b072e1782020c015002206240c681a900d20e5c03f85650082161a03fc397063a2cac589807f0006026c0f6809e80ff0c745958b130006026c4f4807f0ade07fc04fc051002d01fe001809b00a2005c0de809503a501a62be8599165601a44f485f3012a157a034c39106260c2c00185f90732179402dc37f0426085c018c0510481005e47a80ff1231005600a8017031200c402d830b063a101c4bb405b813a026c58081b6802f069c00ac011013e02840bd8003031a06842ac801500a2064c00b85650b32160c1cd83970b1e165c13a80950b25005e001805103261564189830b013a026c00b804a802b06840c4809d063a026c02d804b1626026c04e81bd0029016e0d08559031a06242b285870b32160c1cb80418b2e27a423e85930b36278c1748523139a29d42c44015923224ac06688c88023279c0c48011002a06842a381630a9a026c2a180a5123900560d4854d002a150c0ae8040802b0c64185831d1656005458981bd12d901060d4804106320c2c04e809b0096005449c404186160c742c38599080e0ffc49e4031813a026c56b401193ce06340018051013a026c008807f11e6245c494805b12b200c40da896880630c4c1858003042e010407380b5035100464f3818d0006014418c830b013a026c1da875b0062016c13581931222248c008894504060c6418580690249004604d89110022000c3ad831906160ed40628207041601a600a8068840f026c488809d1246080e4ab81b5819e06d40b18b2a818b026c4888335013a248c11483cd129a0d5452883dd12ae033c062403184d60c4c0c9820314a200c4125851e84070f7c47c4201890a140a0ffc3ff0af907f604f80a1031605ea0f6c5c707fe17e20e9c5c307fe17ca0dec55f07fe15320ddc18f13cd05a616a8168837316741ff85ae836f161c1ff8598836b160c0218564815b00ec05680e88367011c02286a6836306c44bf8427130d06c6214842f137506be29f862b0c620e54319419181b6233a075c0eb0096160a05bc0b708e905a613482fe8123063416c8a6502a20242038c18d0ba201c20afc47f08e901961e483c700c905460108006816f0d7c4ff838b016d01ce1f68384800b00140394143800a0f02038c00500e104f60028a04826300141cf40e1800a26f206bc00508c502de0028a1680cb00141904007800a001a01cc0e3097100c610081d0805f00bc0188735072a1ce2018c39b072e1e5a017c7990e760e643d2400d801a252a000c001105a206c07f884c802b0f9c1da400d8062212c006882f12ce01ec429842b1091003605b8077100a003401780cf069e200c0328155088601ec42481fb007210ac03a8015104d02de000882c80cb0004194882c806314cc42a8163070a0f8c1f6813c805714ec275829f05e900164e3800480130ba454d4005800a00c40e94005800a0c44503400588de035c015818b001201941888309000a068c2518163016e0e04496891b12d6033c0a140d78056062c0d184a3036e06bc03d8075052503560858a9c815711ec119404b93be012c06580d6805700c4188831b0846074c015831f000a2c1406a80ab0012019418b8309036a271c27982dd02860ee44b7813101c202541378573008206420a1c545012a159a06ac9c701a904de0cf84d4806300c400284ae81ab058c0558251001201944e581a3031e03542a085610a9e155c1ff82e7053e0bc206ac18f0012019404a857f026e15dc06a813b859204e6276829f150503961648a83004d02e61cc8a84805700c40d8813d0892112c0048139017200ac03280e504a2099c2d085dd0bbe176c1748397150a16e2072c4490896002409c831706120ed407080e4827309bc13580b9005611242ee85a1062e0c241dc85d707362132098c5550ac20e6c2a440e5890e229a062c1d913ed02e60ba81fc815700c4566409993de140203ec4850561012e49080cf126d00c6018806500130a9c00440318156012c174807d077a271c04c80c508da14ec27582f5053a00ac0dd80b9006206c40d7821904360f8c03b81a8818b067c0ce85b681570ef402582e9018a00c403e85550a96067c2368535139e02ac05c81b1035e05c42b085010a92062c29e80e50345031603e8031015602e40d881af018a06340e681a701cb0f8c03b821c818b096403e80950ae902ae0a1825904be175a025c031078a01f42f480b9061206c418d81af018a039424083e307be17f410c821d0ac6096404a85810b7a14742da804b0b96101c1ff895a80970634002804b02d202ac0af8a8b051604ea072c031078a01f42f480e504b2158a072c0b912bd031601883c500fa17a405c85df04a6031401881b1035e)))) (q (q (ReplayFast.packedGroup 6 0x181a077c15d06de29b206ec40f14762a72056c4b102da0492047c005090611ec240808f015a1eec3f787f30eee051c3a787f3021a1dda056c08f000a024400380950d3e1204376847b0de21b3454e8539097a0434357408f800a120423d84830122001c05687ef0eee1fcc1df87bb161e11a429b8539098e12f4500808f0e4902b6240847b012a1b3437886ed0d5e081c54e83bf0a6e14e426384bd1402023c346405b8082016a048c9c9000901fe1b78a8d164e10ea02fc04f02e5001603f807d000a017c3a987f501221fe43bd87bf028e0432048c00500be1d4c00389c70dde01fc3bd804315861e740af840914360ef408087be80ff001401ac7f1000e271c01a405f80be01fc00287f500be07cc3fc877b14021efc394807388d2103c05e815b00d72bbc29b405f800a001c3f88195006b02543774005800a00440358005000e052c20e80350ef21f843de87f70a3a103c3a88a01018624543934035800a0244044814b083a0b44003803503da0c140e9896f03fe07f428e81770ea900d600380050122052c5008187015a128c0c5803500ee01ec06e82d3017e28f407f824700e605bc3b681bb0f8d00d60028091000e0b4c153804101fe0bec042800d04a2090c01a821105860a4c58e83fd02f611dc07a85230a5612dc24e8b0300be01143ba40dd8e0606ec38e40ad8fc60acc3954091800a02b404882010d5e1bb436681690de20efc10384690a6e14e426384bd011e04343468a010d3d02b6002800701221b840de81670dd901ae03e8005800e00143bb89c70dd60b440c3806b0e9e03dc02180dd01de1fcc3dd8b0f09461e6c0ac80ac81df1eec23e8adb157211d41de879b0812040206ec0430fde031627f8a430a2d01ae4e386eb030e0b443bb818b00d61fcc0d184a30f7605543cd8b0f015b047c27680c50a4501ae4e386eb030e1ddc00381110fde031c03587df0f76066c225818b030e0b44043844509461e6c08f84ed036e148a035c2cd06de1c9400181630159001600382c9012a271c35780050d3e03dc077806b08fa1b3456d8ab903360ef429280dc81df1a7c35786ed04c6009c1cb852b0062000c259848d0de202d41ed8a8d018e028c1b5868d02c603ba002c005022201ae25186f10d7e035c36640058d5e0b2437680050de2121c0048ab9025214d2002c0070dda098c164844b00d60b24001804f00820b6c27981c7144a0adc13383910db20db422983fd07fe0a4c35f807b000901ae35786cd03361bb43708165077a11e420489c515c20ecc03586bf03320372035c00302c201aa103c8b50de1080e1b7815d088106de27981b7099d07fe3be840f0ec907f63f1840f0f6907b60f68047008a1a7a0f6c74900861b820e9c395072e1d220e7c7ab0fa106f6242853d0d3e1474357416988fe05a20b3c1670de21abc0ddc3bf02c9059e50d83bd0d5e05961ca825b0a4e0f5c0b3816513a906e608f84b0836f2c742f84129939e037627686be816712b406e40ab897a049204fc449031e02ac23d8aa9071e293423a4007813e04a453e8a1b02be001c0f9847f03120d7c33c862d0352192c0b1861d15c2283c1ff80a501662462094c09f0122027c162860d0cf619e409484a30c9504a64f18523098619640ce81b6813f06e40008679013e06e4251864b0cb205640bf811f025218b44f183ff0a5214ac23984c10966022c09780a50c3a058c0d4847d0cee0e5c550863c825306e433a84a30c961964088818b0cee068c4f581550c3a278c1ff836f0a5214ac245848d025210ec179840908f20ef44f241b98c7a19d433d82e90946192c0dc867702a218b40c589eb0cb225cc30e4151877e05420dcc4a30c9605c433c80d70cb105ce1708173044a0ec41618281056d027e4e3860c8127112404f8092836f103c4ed41b5838e000a0ccc11f02b212420c2c26715d505d60e7801482a303dc081404d809a000a000c2dd0001052e169847f05fe092450d414385ae120c17e413d849a1d62099c0410006071c1484131872a2b3a092c19b1559032e065892281af0b2453f8a9c813f063422d40938332024a000c001013d0276000815080cb000403240918002024204dc001028501d60008b048083000409e4015800204c2003c00101ad000e0038001800601d406483130002062c00a804080b7016c15e8a02800701d404e809b160201dc0014103833e108203ac07502c627b4000407580ea0c641898001031607cc2cd8041034e12142cb83cb0b0a0efc42740758b2600040c581a30206150c04a856500ea2912086c0f71605040e15d89e681ff0aac15140eb85c21192073c27b09e5036e16483ff087a13b202dc2db00b503360f280da818307ac060407180e21b42047c19b011d03160cd814a816f0bac48f406b80d604ca05ac1850205027e0c7809e8143097c1318716813f11ec05b80aa81030b2416589c70d2101560ac805480ff121429e406982b20e9a02ac11f067d01060fe800080630ba45424015821a2b2c00a4017854e28f2008c2a701a5000e04e809b123a100c4a04001800600442258449057605d416080310082069c243800d002e000402d8054802f005c008844908960c2c18e840702ea069c0208487001a068c16082bb057e1d6c1f58a2304720a54040828e80b709cc56e4041802205d40d380310616004422482c10576) (q (ReplayFast.packedGroup 6 0x9c128801500ae044c015805b0dae000c01e819280b7182c30282530c12000c154860700da00f408f808502aa0cfa015c61504b21ba2013c015004e0b9c01582cb012a016c0118171015e0a7c10582f4815f0b9c09c867080b70b9c0898653027205c4343402b802a009c02d802302e20a0c0158a7703c100ae14182e70055016e013811302e202da00ac0af012a0054057802700b6094412f80b50d35016e089869705ce070435280e502710056057809501ae009c0e080af01aa097c011817d00b60b2412882db05ce10341798225002a093c00181cb038e2a4414d83910a5e13ba02dc251002a016a06ac0d7004e0b9c08980d50276070406e86d281ab070436282c9053e035435c40d7804e07040578113012a02de36386fd01b61b5202dc2510dba0894073805a816b0894073801500b7093c0ba805a815f009c08980af0c4e070431980db0c5102be05780270226070405a80d7010e02dc01180db09da148c4e68af10c7102de05b865081af035c30240b9815e0b9c30281390c2502de32f81170c8502d60e086530d0e026e06d866080b70aa402d4027938e009c04a8023004e03cc02b809b088e02d437286a30d6601c4505817d0336085c07b8417023e14d4268841d104502d604d80f3004e059401180b7058e02e434a829f016902e60be8399008e05dc3558a770a760a7c10040b785ce1a740a886ac8137008c07986a70df61ba435b817d03660a7c103402781e60b9c01180b9010e05fc0f680b7004e18c432081170cb9009e0e980af04ae04a404d80270c5104a60138638816f18ac094863b016e195a0f6c2e7017219cc34286350c8a0a7c10440b98c2a1844300860b0172180a079c04d03da0b9c0ff80f3012a18a432e81510c7107fe0f682e70daa1a6403881510d5507b60f680870046025406e81a78c8a069c31a41ed85b6044c11280e70046000c0e3812103da11240c7817b01f60c341c68227030a03ac11f8247066609f400d80cd01ba1b7a0f6c0db01ba1bf20f0c2e702721b4a0d3c19b023e0b9c0ac829f082208540a682b5099503760ac811f01b906460ab82e2826b027c00240db853e036a08dc40d08221b5206bc0d70c25036e0ac80da822f07cc579406b80d629da089c1230045042637d80950d09040e13186fa81e7198404a86d481e307b43a640e585920b2c35240cd9176064409a80cd022503460f089a8816b0b9c131810b15d900c622589fa8047008c2518637138e02543544027853e0352011c4a30046009c0038a010c2e00c408886470196193a018c4a3004e194c0118a010c2e001c20e86470186103448a40278046128c0ca8031004e28040684027804e04440114031812a1afa013c023094614f4500808f083a030c0ca822f004e1034208878a804f24b404a80bd0d71008e25180230c4e03dc018864f01ca027c06386470ca2066c01385230a5612dc2598003022e02d405e80a30c2e058c08d40e5894600c4011864f000e0b9c31380f70ca60efc0814031878a008c251800705ce189c329819f138e02bc302829f081a2bc429a853b139e13ac17a80310ca20704240864900ae012420e8902806309443138605000e0264567864907220b6c00181c71521008e25180230062271c04f8005012a0b9c34b86c30d8a0a7c13180e481a3025436186b90d12032e14f81fe81272b8423c4031878a008e2518023012600c4065818f13d5032e2518023012600c40c781a701a2023a018c0950061024e1768ae90126121a011c171138e128c01180950459008e0658251000603c40b1803b0326008c1ae40cb800603c40b1803b019503c625189c7000a034604a822a8197034406584a304d6064c503836306f2042407940d1819606a44e380d101d300ec00140d181e203a41f68ae30325032e4e384a3045e06a406180d10926012c1f6893301962442117c0950d1100c634b86c70d8a00c4361422d8d2e1b1428e86bc84571a5c36386890d7203dc53b89d7024906161128184843f01e4078404b8096124c25d421d81f60e3c4e284788117022c48541ff86de056e208815b03fe144210dc15b152d0866208866083ff130c25b80ad82b602b2018c3970061071614f840d03fd026e17483bf073214c200ac3c3044a039c04d8015038a2b9210bc00900e229dc376405f8892017a028c01b00a1085608f819b16122972099c2db02650726471851303c62362014c0290391084e1c88b2e84231c1c08f870c841f1e0c3e280bd0e61045608a8920816f03dc05b409981321462106c25b041905de023839902ee0fd2106ca8502ef0ab40bb4191917604d40c840db8822036a105c4f709f227344e78a770c52140432f420983060124103c39904ae080425a8aa084030b1c27584d7045d02e612b80b883ff0ba4085846683fb0e6c40041f3833e111c1fd410982120fba0d9c1b30c2a012431a40dd833a0372073c44d01cd045608a84d081ab0ba406a41ed8eba0e543af41298cde19cc1df863a81a304a406841d3833a067c31c41bd8d0a095c33941b7809e2b42096c12b025906660b180f082f3088410d833b0a3505ce07880e9067a2902068c0d1126505be1818a5a82d329ac08741678caa094c32b403184c600c20b2c26304b21b920a3c1c3043d007e00f89f282530fb425d4101894e087a060cac7018205e44c640d781ae) (ReplayFast.packedGroup 6 0x32c20889da839305640a64115907a04520aec18f154d03460e481ed01a207dc46d411786de057421d404980920642026c3ff009a115a024c173072e020a023c047039601240854047808e010c08b421f8f9a0e643a241bb8e36186c38b87190e0206ec388421b84aa098406b4219812a0ffc0604217808a011c0944215827204f4004849113c5084e50489dd08f107e622a813a83ef07b40ef88e683db072406881f503ba2372068c1f903ee03420e4c1c90a2607ec0f289a482f305e451f41af86de06ba06bc2150f721f8408f815901ae0a9c16982fd08fe0cfc3f5414383da084c3418143054e07b2109c213042b128c041421383da197400389c70c22061c16883ff017e11fc038868482531a7c10a8699023e04a43538213067d085625186968427056434c4129829604a2108c0d508aa044a0fec183154a04120d7c9d1159d03c616a8a90805703c40d78399005506be0fe87ea82eb06bc55a81cb02ca0e640f64083810605d2004c0090421083e004820e801f002400740678012019a105c0090fcd08260048af480c7002403142078012196a101c0090c7d0806004873283ff00243c041ed801219f20f0c0090ff5074e00486f48397002433641c580121d9a0e0c0090d9d06f60048786837300243db41b580121eb20d9c0090f8506c600487c4835b00243e741a780121baa0cac0090fdd0646004873682fb00243ca4177801219320bac0090f3d05ce00487a082cf00243d14165801218ba0a8c0090e79051e004874a827b0024383413b80121c1209cc0090e1904d6004872e82530024350411b80121bda08cc0090db5045e00486e282270024360410b8012183a084c0090e61040e004868e81ff002439640f38012187a077c0090e290396004867e81c7002435840dd80121dda06dc0090efd035e00487e481ab002437940cb80121f02060c0090fa902e600487fc816f00243f440b580121ffa058c0090d0102be0048782814300243eb409f80121f2204dc0090cc90256004878e811700243b7408980121d02041c2d3157a00243cf878905a60a9c17d808f08fe1e9c20682eb14ee14dc27880ff048600343c882c305422b9a040c3fd0a2a26044db8435130901c657d845680cb103410c405b80122bfa011c0f7160d005608c80098012025400380150046016c0e98b1480b7008c0048095000e0054038809a802b008c0048095002a001c17380711402016c29e84810d0e190c31189730cbd016e04a805b002a280400382e700ca197432089730c41019600a8a01000e074c14f8007081a146406e85370116186202dc0151402062c04a808900e21a1c084862500b6017c0de405b86de0254003829f05ce0b2c17a84fd09f6123424583db0426080a004c015001202040c58451000a01c4011805b0346107408d806505e601744b280831195016e00480810046048c164809f0a6a273c02d409f80e21854228800514ee181a004c0af0102002425186d301ba1b12004c0a1015e00240408005002a280434886f90d6a008c1df80790da5002600480af1392005402f82e902ca027c35986ed0dca2bc414f82c70215027e01180dd0d561b3436583bf058e0712004c0810c2602840578081002a001c3088603001214dc2638607082e2804011809f0bfd02be03880af01021bf4050c481014102be03880af01021bf2057c07101020424058801500be01c4378829f05ce00545008693015e0bd427d848b0daa046c10d40b180e2040c30a405f80be000a057c07105960b1c3744081832a0052032c2c900c901c60008015032a0f1400a8023000a0b9c5008071010202bc131813b012a1ad2057c0af0c8501c61e28015004600141738a0100e202c404a826302761b4c0658690816302c4057c29f01b602bc30c4071816a025437c80db00e102d634180db0cb902c632f80cb0c4502be56083ff01dd028629e8014813f055c0dc408b86de057421f406b817a01aa040c78501b61da203cc11f032101ae20b806a80db008c3b0406585ce04e202dc4ed0c0901361b9815d14d9012e0d8896e80630cbc1d28ab1077602c2016c15d014a249a013c17d014a009a015c3970fd9009e0ab8b2c802b044c1768015004e271c1e2800300ae016c026802d035a00aa016c06d038600f4016804b044500ae0138015078a271c001806d026a0bb4089805700b6013404f803100460194570802b03250196141829f1366025420881e080b700541e2800300da04d401389c700ae027c1768079055209dc0d68193006101360208277048e070c01e8147005a012e04280e303860a4c537802c80630c1402b8113017206bc04588fc805727643738292804f0054225811305b6027c0da803101ce0f14001821d163a01b4554817b0342009c1498085062a006c15b4027802a039c1e28aa90896044c16d8031163a08740bd81a1000601b40638023044a06d409a82e7013e013414e8079055204f40158479049e2b840138251070e13c410f84bb09f6020417a402b85b6044c124806502e62a4419b804b0056028430c80db0c4500ae17680c10d15009e20482db00060a6457081c704f2276414a4015802a0014047850c802b271c015809500b6009c00a80570046000c03680af055200f40e18085052600b40b183a4815f03740b3405b8056025401580870226194c0d386608057))) (q (q (ReplayFast.packedGroup 6 0x7040ac800902c6003c094408b89460f34044800103a608440454089838202240ac84a30225022e00481288113046c0e080891396044c08f833f034d022605a81030186036c067403580d600d44b04043808603dc062405d918601744a3407d80ca013c45e407b80fa01ec02a8079129d021e20e805b11ed0206274826d0492024c1bf4025804a01b203ec94912a2013c4b0407b928e018c4a1400583e2001203cc1ef000901ce12a800480e30984002406f83d60012035c2a1000901a60f3800480cb0794002406383c60012030c1df0009017e0ee800480bb076c002405583b20012027c1d7000901360ea8004808b07ec002403f83ea001201ac36d000900c61c8817480530cec014402d83d20012013c005008e015c182820b04ee086c47e4025804a07fa003c065000d008e11080d10009005606680048023271c00a40058022001405f4011938e00540028011079a03540028ab9012a030410c8023013e06b40278009035229c401880ef007e0294208891b034a2462011c04f138e013402189830a5214ac26084b3005a29c40774011938e019c00a4005807e0014241847b0142271c0d68a770a6a013c0268087094602540f9808a800b271c0268005090a0f3401a82d1030e11f4050803f035a01c42518218800b00fc4e3804d000a008c06087d908fe1f743348a770a7212f400b82690f9a01143b8820d00e604340088a010375008e002803f138e01340c382d100aa11fc011819d0a322c54038805d0a6a273c567801100be1e44098801704d21e32008c7430022009a02fc16108fe10745008385054e020202ec9c7009a146404c8535139e13fc00887ca80ab271c0268187007e020c02781ad072e13fc00a85230a56010c26184b3020a05ac0b684a300d20252027c0090111009e10f8395072e1cfa011c0a100fa1f6c0118a010e3610741c280270355008e3ed866b01420b143ee8aaf007e271c026874700861dcc1cb82d1030e021c0cd80f7004629840fe83fd024e047403087930312058409f404d809a128c35d404d8db2013436f8055007d01360a58118807f06d4008803f0f5e06d432a89c70d920b143d887a904b60e540268a01035e1c22026c1b50caa271c36482c50f6200fc3d787a9072a096c022830500ae23f41248a1b12021d8c1df87b2807f01f40da4027839e103420887b2804b00940138037878a020a013c0090402048c03183ff08a20f340fc8163001d009605783ff0302271c07182d101ba01c40e2400f81fa0e5c58d40098946271c29e8a01001e040c09e808f001211ec09c81350822056410a819b02750026500800f02760424251813d0012067c29e808f027229dc29b84c7082e0722007c00f004e009401b800f0a7a023c4e380151402128c0c58003009a047c0ab803f067e02dc057811b041e0114167819b02fe052426284c9094212f4046812500c203d415481c3052622dc1fb404d8a7a023c4e381c1036207140cf804d162a00d2026c1b10a7a023c1758a9b0a7212341df83cd138e005424389e500be096c0dc40258a7a11f40078a010946000c01e80250152048423c8307049a092457b86fe804b003c001803d138e005429e847d1402084c23d844b0946062c0bd804d020e027401281a301b201ec1878292809b062c07c8003007a00fc23d847d03260924123847915c22bdc1d981a3021e01ec080403f84ce013c0c94037801e14f425189c7002a062c0898037089611f423d808302e60dbc0c382cd02fa0aa40998b1d02f606dc0704037894606f429e808f02ce29dc20b85370a72131c25e80ad00d9003e29e808f1402128c01b81bd00da02f4007816705d629dc20b81530a7205b4055400f812a11f400782a102b500e6465805d12b900de29e808f138e0054500818b018600fc04581c503460a84208803706e601ec03b875711ce00e4474403f807e020c0888481083a016c48a804c807f0f3401f8385001e11ec517804d836a06cc0e0818105a20a84026403f80d6055c0da81b106e200fa035c06f06e206d403580a080df082401f81b1041e028408f8149006e02cc264403f877e01e457683d90369009e01e8002802b009c08584a302ee005403782d109da148c4e681a908fa00fa037c027002a2a8c0724027894605dc00a810b02e2039416884ed07fe148c29489cd0982009c0b28111007f02c401f8202804f081c013816301e500fe5788006802b042c037803f01ca2a7c23d8161002900fe1038007010600fc2518176807f061c208815913c60ffc29185291566130c260848b0542053c59681170876026c05d80a301e60dac01f80ec80df081c0858083040602c403980f301960674207846b0a6a273c0438a0102c605940c184ff03e604dc072806f02ed036e0e080bd01c500d601a80d582e2020a05ac1c1081e046a031c1c502b201b201ac0630106058c0d98a71006a128c23e841102e610740ac893e80c7020c0d983c5016a103c03180c3019f107449640cb85d6001a023c217008e051a05cc83f0229020e06d80b902c2020a05cc0cf03c2032c0ca811f0286019c06d815508f60cfc05c40cf832a032c20889c701aa05fc08f80db02aa0ffc4f185230a52058c26184c1091603fc097843b019e053a06dc14300ce023c00981cd01aa2a7c0f084a30106278c29184c30196072c0cd80da8397) (ReplayFast.packedGroup 5 0x265c02789a4808700e40318079131900e601c8995131e01844ce40398072268c02a89ae8073013403789a88003057c0004037947a0002019c2a3000100c61db8000805f0a9c000402785a60002012c485000100862418000803711fc000401984da000200bc2fb0001005617c800080270b5c0004011802e0002006c0d30001001e003800c801709c40004009870a002c1bf400580ba001403e8942800b017403e8005117d000600880010026271c004801900b6107400a800304d6006c02388f680330f1400040158012000402d841d1196016447b826b00ad004e0008013078a016c20e8038802700041e2800300b6107400d8a2a801f01144a84001938e019c007847b0012000402b8047010d003e004800100ae011c182820b11e50006033808f05b60894000800f0246004c16d82250012215c243818f0006039c0e3812102f603ec18683a3044e03ac4fc8185048e09f419980510029004e004800f0246019c041847b002606cc0a880430049004e033800f02fe215c091811f0822056423d8009043a031c5198025163a066c0a6817b098a068405c893a801f128c0078083001206444e38001008601b2007c4a300ce05cc23d800f02aa004a007c2dd00ce11ec0b381bd011e29dc29c848d0a6e122c02d841d031e020c4f581a3027a01dc03f825100710036018830512dd002e538800d054e0034007800b06f60202007ca3d001b002c1be800f06760cdc19c837b003200440068a0108f60ae457280270416024403589b0801b0dec1be827705b60dec1be827700320cec19b8339044a08fc0068293004201d200ccae1001611e4124800f0672256c00c800b08f60cf4007891106f6058c19c802f028204b40048048805f058c19d833706f60a1454889ed0415006619e800f1222058c19d833706720c8c064897b133226d400c8097095213840388229138e0232005c093066e003c005895905f2002c0b1833706720c0c18384190095002e4f5833706760df41bd8339011200dc007808b01e20cf448881630192002c0c58095005e029c25284ab0062064c06f8533006502561bd833701120df4045833b067200dc07889eb0316063402b402f922223fc47d812b139600ba045c339066e022a01bc2f9090e063c01b4093866e0ce41bd808a811b00440048057008e23ba045c15d090d02260b180e900e70104042402f93da00ba019c93312462534019814515c22572038c019037d017602e894e806f03ac13b400f86f60df4007803701ae01cc0a1403786760dec0078083066e0944078400f86fa01c4128801700210006044803701120f3404581030946044c00081d307fe)) (q (ReplayFast.packedGroup 3 0x8c5408072801f00144be800e800f00140cc800b0022001c0074011804e091c00b4007803205e40194005800e00540b1800d0022004c0024015804e002c01983848023006401840078a66081400840018042009400080068017002c008401380520212007c039002601940074013917e018c4624009805e007c01b8009006e007c0098015003e00dc1238013805a07440b78013002d007e0cb83410a0a007c01b8021034205a4182403992c2230c034894e806f0fac01b401f94d2007c0424015802a01ec00a8009801205bc22e8041052500b6016803880571034015402d805a00fc021402d808a017c0168990808b) (ReplayFast.packedGroup 2 0xbc002800300ee06a400689ed003610740004003801a000c00289c700a5000e00280770352023c4e3800b000600ec01e801d070a00240878007042e00d406b4007800a01dc0d4808f0042002c182801b083a23dc01588f2800b0014003800f0032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15132 : (runProg 6 (evenMask 217) (s15132,get4 s15132 0) p15132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h64 h76 h79 h80 h88 h96 h103 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u72 := (R u103 (R u79 (R u71 Z335 71) 79) 103)
  have u69 := (R u103 (R u79 (R u71 Z341 71) 79) 103)
  have u87 := (R u103 (R u79 (R u71 Z346 71) 79) 103)
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have good : Claims4 f s15132 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5871,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1848,(R u106 Z2978 106),(R Z4753 u72 72)⟩,⟨⟨(R u76 Z607 76),Z6596,(R u76 Z607 76),(R u76 Z607 76)⟩,(R u106 Z2170 106),(R u96 Z3305 96),(R Z4897 u72 72)⟩,⟨⟨(R Z1116 u24 24),Z7027,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u49 Z2505 49),Z3763,(R Z5330 u87 87)⟩,⟨⟨(R u29 Z1507 29),Z7715,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2676 u124 124),Z4188,(R Z5579 u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6092,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1869,(R (R (R Z3050 u91 91) u107 107) u124 124),(R Z4795 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6672 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u60 Z2250 60),Z3452,Z5097⟩,⟨⟨(R (R Z1304 u73 73) u91 91),(R (R Z7567 u24 24) u88 88),(R (R Z1304 u73 73) u91 91),(R (R Z1304 u73 73) u91 91)⟩,(R u113 Z2521 113),Z3868,Z5388⟩,⟨⟨(R u96 Z1645 96),Z7757,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2764,Z4332,Z5645⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),(R (R Z6452 u24 24) u88 88),(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,Z1976,(R (R u60 Z3078 60) u64 64),(R (R Z4822 u72 72) u87 87)⟩,⟨⟨Z960,(R (R Z6821 u24 24) u88 88),Z960,Z960⟩,(R u109 Z2325 109),Z3566,Z5122⟩,⟨⟨Z1357,(R (R (R Z7642 u24 24) u64 64) u88 88),Z1357,Z1357⟩,(R u113 Z2554 113),(R Z3980 u72 72),Z5468⟩,⟨⟨(R u106 Z1749 106),(R Z7852 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u103 Z2816 103),Z4434,(R Z5698 u91 91)⟩⟩,⟨⟨⟨Z459,Z6520,Z459,Z459⟩,Z2049,Z3207,(R (R Z4848 u72 72) u91 91)⟩,⟨⟨Z1029,Z6856,Z1029,Z1029⟩,(R u109 Z2363 109),Z3639,(R Z5159 u107 107)⟩,⟨⟨(R u96 (R u76 Z1451 76) 96),(R (R Z7667 u24 24) u88 88),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,(R u113 Z2613 113),(R Z4044 u72 72),(R Z5516 u87 87)⟩,⟨Z1825,Z2869,Z4606,(R Z5803 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5996,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1853,Z2999,(R Z4758 u72 72)⟩,⟨⟨Z671,Z6620,Z671,Z671⟩,(R u106 Z2177 106),Z3318,Z5075⟩,⟨⟨Z1140,Z7240,Z1140,Z1140⟩,(R u113 Z2509 113),Z3799,(R Z5353 u91 91)⟩,⟨⟨(R u96 (R u93 Z1527 93) 96),Z7730,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u49 Z2682 49),(R Z4266 u91 91),(R Z5594 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6208,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1924,(R u60 Z3056 60),(R (R Z4801 u72 72) u91 91)⟩,⟨⟨Z907,Z6692,Z907,Z907⟩,(R u106 (R u76 Z2283 76) 106),Z3495,(R Z5102 u87 87)⟩,⟨⟨Z1321,(R (R Z7573 u24 24) u88 88),Z1321,Z1321⟩,(R u49 Z2526 49),Z3876,(R Z5406 u107 107)⟩,⟨⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z7776,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,Z2774,Z4352,(R Z5663 u91 91)⟩⟩,⟨⟨⟨Z267,(R (R Z6468 u24 24) u88 88),Z267,Z267⟩,(R u103 (R u71 Z2013 71) 103),(R u109 (R u93 Z3141 93) 109),(R Z4829 u72 72)⟩,⟨⟨Z989,(R (R Z6826 u24 24) u88 88),Z989,Z989⟩,(R u45 Z2332 45),Z3577,(R Z5128 u91 91)⟩,⟨⟨(R Z1381 u11 11),(R (R Z7646 u24 24) u88 88),(R Z1381 u11 11),(R Z1381 u11 11)⟩,Z2575,(R Z3992 u72 72),(R Z5475 u107 107)⟩,⟨Z1761,(R u103 Z2830 103),Z4462,Z5756⟩⟩,⟨⟨⟨(R u106 (R u76 Z498 76) 106),Z6540,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R u103 Z2058 103),(R Z3233 u64 64),(R Z4866 u72 72)⟩,⟨⟨(R Z1036 u88 88),Z6867,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u45 Z2385 45),Z3672,Z5164⟩,⟨⟨(R u29 Z1473 29),(R (R Z7673 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2617 113),Z4130,(R (R Z5528 u87 87) u91 91)⟩,⟨Z1829,Z2878,Z4620,Z5810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6016,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1857,(R u60 Z3009 60),(R Z4764 u72 72)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z6636,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u106 Z2184 106),Z3341,Z5086⟩,⟨⟨(R Z1145 u88 88),(R (R Z7504 u24 24) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u113 Z2513 113),Z3827,Z5373⟩,⟨⟨(R u93 Z1531 93),Z7735,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2734,Z4280,Z5613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6408,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1962,(R u60 Z3066 60),(R Z4809 u72 72)⟩,⟨⟨Z930,(R Z6708 u64 64),Z930,Z930⟩,(R u45 Z2303 45),Z3528,(R Z5110 u87 87)⟩,⟨⟨Z1330,Z7586,Z1330,Z1330⟩,(R u49 Z2530 49),Z3880,Z5411⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),Z7798,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2780,Z4364,(R Z5670 u91 91)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z6484 u24 24) u88 88),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z2030,Z3158,(R Z4836 u72 72)⟩,⟨⟨Z997,Z6840,Z997,Z997⟩,(R u45 Z2339 45),Z3591,(R Z5134 u91 91)⟩,⟨⟨(R Z1385 u11 11),(R (R Z7654 u24 24) u88 88),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u49 Z2589 49),(R (R Z4004 u72 72) u91 91),(R Z5495 u107 107)⟩,⟨(R (R Z1815 u67 67) u107 107),Z2843,(R Z4498 u91 91),(R Z5778 u107 107)⟩⟩,⟨⟨⟨(R u106 Z503 106),Z6556,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u103 Z2064 103),Z3242,(R Z4874 u72 72)⟩,⟨⟨(R Z1040 u88 88),(R (R Z6975 u24 24) u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u16 Z2450 16),Z3719,(R Z5182 u107 107)⟩,⟨⟨(R u93 Z1485 93),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2647,Z4140,(R Z5549 u87 87)⟩,⟨Z1833,(R Z2892 u88 88),Z4696,(R Z5855 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6036,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1865,(R (R Z3046 u107 107) u124 124),(R (R Z4787 u72 72) u91 91)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2212 u11 11),Z3359,(R Z5090 u91 91)⟩,⟨⟨(R Z1170 u24 24),(R (R Z7509 u24 24) u88 88),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u113 Z2517 113),Z3858,Z5380⟩,⟨⟨(R u93 Z1536 93),Z7743,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2750,Z4306,Z5623⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6436,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1969,(R (R u60 Z3073 60) u64 64),(R (R (R Z4814 u72 72) u87 87) u91 91)⟩,⟨⟨Z934,(R (R Z6806 u24 24) u88 88),Z934,Z934⟩,(R u109 Z2315 109),Z3538,(R Z5115 u91 91)⟩,⟨⟨Z1353,(R (R Z7638 u24 24) u88 88),Z1353,Z1353⟩,(R u113 Z2550 113),Z3884,Z5439⟩,⟨⟨(R Z1734 u42 42),(R Z7822 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2785,(R Z4384 u87 87),(R Z5676 u91 91)⟩⟩,⟨⟨⟨(R u16 Z364 16),Z6500,(R u16 Z364 16),(R u16 Z364 16)⟩,Z2045,(R Z3182 u64 64),(R (R (R Z4843 u72 72) u91 91) u107 107)⟩,⟨⟨Z1005,Z6848,Z1005,Z1005⟩,(R u109 Z2359 109),Z3620,(R Z5151 u107 107)⟩,⟨⟨(R u60 Z1417 60),(R (R Z7662 u24 24) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2603 113),(R Z4030 u72 72),Z5501⟩,⟨Z1821,(R (R Z2865 u24 24) u64 64),Z4572,Z5784⟩⟩,⟨⟨⟨(R u76 (R u75 Z600 75) 76),Z6572,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,Z2083,(R (R Z3263 u95 95) u111 111),(R (R Z4892 u72 72) u107 107)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2478,Z3759,Z5188⟩,⟨⟨(R u93 Z1497 93),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2661,Z4172,(R (R Z5573 u87 87) u107 107)⟩,⟨Z1837,(R u113 Z2933 113),Z4714,(R Z5862 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5906 u24 24) u88 88),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1849,(R u106 Z2989 106),(R (R Z4754 u72 72) u87 87)⟩,⟨⟨(R u76 Z611 76),(R Z6600 u64 64),(R u76 Z611 76),(R u76 Z611 76)⟩,(R u106 Z2174 106),(R u96 Z3306 96),(R Z4899 u72 72)⟩,⟨⟨(R Z1117 u24 24),(R Z7036 u64 64),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u113 Z2506 113),Z3765,(R (R Z5334 u87 87) u107 107)⟩,⟨⟨(R u29 Z1508 29),Z7716,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2678 u124 124),Z4254,(R Z5580 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6093,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1870,(R (R Z3051 u91 91) u107 107),(R Z4797 u72 72)⟩,⟨⟨Z883,Z6676,Z883,Z883⟩,(R u60 Z2259 60),Z3456,Z5098⟩,⟨⟨Z1307,(R (R Z7570 u24 24) u88 88),Z1307,Z1307⟩,Z2522,Z3873,Z5389⟩,⟨⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z7769,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,Z2768,Z4334,Z5646⟩⟩,⟨⟨⟨Z261,(R (R Z6456 u24 24) u88 88),Z261,Z261⟩,(R u103 (R u71 Z2007 71) 103),Z3105,(R (R Z4824 u72 72) u87 87)⟩,⟨⟨(R (R (R Z983 u67 67) u87 87) u91 91),(R (R Z6822 u24 24) u88 88),(R (R (R Z983 u67 67) u87 87) u91 91),(R (R (R Z983 u67 67) u87 87) u91 91)⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3572,Z5123⟩,⟨⟨Z1359,(R (R Z7643 u24 24) u88 88),Z1359,Z1359⟩,(R u113 Z2555 113),(R Z3986 u72 72),Z5469⟩,⟨(R u106 Z1753 106),(R u103 Z2819 103),Z4450,(R Z5700 u91 91)⟩⟩,⟨⟨⟨(R (R Z482 u12 12) u42 42),Z6524,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,Z2050,Z3208,(R Z4859 u72 72)⟩,⟨⟨Z1030,Z6857,Z1030,Z1030⟩,(R u109 Z2364 109),Z3641,Z5160⟩,⟨⟨(R u96 (R u76 Z1456 76) 96),(R (R Z7668 u24 24) u88 88),(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,(R u113 Z2614 113),(R Z4048 u72 72),(R (R Z5522 u87 87) u91 91)⟩,⟨Z1826,Z2871,Z4608,(R Z5806 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6000,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1854,(R u60 Z3000 60),(R Z4759 u72 72)⟩,⟨⟨(R u16 Z682 16),Z6624,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u106 Z2178 106),Z3333,Z5078⟩,⟨⟨(R Z1142 u88 88),Z7267,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u113 Z2510 113),Z3813,(R (R Z5357 u91 91) u107 107)⟩,⟨⟨(R u96 (R u93 Z1528 93) 96),(R Z7731 u64 64),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u113 Z2708 113),Z4273,(R Z5597 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6212,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1936,(R u60 Z3060 60),(R Z4804 u72 72)⟩,⟨⟨Z920,Z6696,Z920,Z920⟩,(R u76 Z2286 76),Z3498,(R (R Z5103 u87 87) u91 91)⟩,⟨⟨Z1322,(R (R Z7575 u24 24) u88 88),Z1322,Z1322⟩,(R u49 Z2527 49),Z3877,(R Z5407 u107 107)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R Z7781 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2775,Z4354,(R (R Z5666 u91 91) u107 107)⟩⟩,⟨⟨⟨Z273,(R (R Z6472 u24 24) u88 88),Z273,Z273⟩,(R u103 (R u71 Z2016 71) 103),(R u109 (R u93 Z3147 93) 109),(R (R Z4832 u72 72) u107 107)⟩,⟨⟨Z991,(R (R Z6827 u24 24) u88 88),Z991,Z991⟩,(R u45 Z2333 45),Z3578,(R Z5129 u91 91)⟩,⟨⟨Z1382,(R (R (R Z7651 u24 24) u64 64) u88 88),Z1382,Z1382⟩,(R u49 Z2576 49),(R (R Z3996 u72 72) u87 87),Z5476⟩,⟨Z1765,(R Z2835 u87 87),Z4468,Z5757⟩⟩,⟨⟨⟨(R u76 Z499 76),Z6544,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u103 Z2059 103),(R Z3234 u64 64),(R Z4867 u72 72)⟩,⟨⟨(R Z1037 u88 88),(R Z6868 u64 64),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u45 Z2394 45),Z3677,(R Z5178 u107 107)⟩,⟨⟨(R u29 Z1474 29),(R (R Z7676 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2628,Z4132,(R (R Z5531 u87 87) u91 91)⟩,⟨Z1830,Z2880,(R Z4676 u107 107),Z5813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6020,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1860,Z3011,(R Z4766 u72 72)⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z6640,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u106 Z2186 106),Z3351,Z5087⟩,⟨⟨(R Z1147 u88 88),(R (R Z7505 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u113 Z2514 113),Z3829,(R Z5376 u107 107)⟩,⟨⟨(R u93 Z1533 93),(R Z7740 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2736,Z4294,Z5616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6424,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1963,(R u60 Z3067 60),(R Z4811 u72 72)⟩,⟨⟨Z931,(R Z6712 u64 64),Z931,Z931⟩,(R u45 Z2305 45),Z3531,(R Z5111 u87 87)⟩,⟨⟨Z1342,(R (R Z7635 u24 24) u88 88),Z1342,Z1342⟩,(R u49 Z2531 49),Z3881,(R Z5426 u87 87)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),Z7801,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2781,Z4366,(R Z5671 u91 91)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z6488 u24 24) u88 88),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z2041,(R Z3179 u64 64),(R Z4837 u72 72)⟩,⟨⟨Z998,Z6841,Z998,Z998⟩,(R u109 (R u106 Z2356 106) 109),Z3594,(R Z5136 u91 91)⟩,⟨⟨(R Z1386 u11 11),(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z1386 u11 11),(R Z1386 u11 11)⟩,(R u49 Z2590 49),(R Z4012 u72 72),(R Z5497 u107 107)⟩,⟨Z1818,Z2846,(R Z4508 u91 91),Z5779⟩⟩,⟨⟨⟨(R u106 Z505 106),Z6560,(R u106 Z505 106),(R u106 Z505 106)⟩,Z2068,(R Z3259 u95 95),(R Z4875 u72 72)⟩,⟨⟨(R Z1041 u88 88),(R (R Z6977 u24 24) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u16 Z2453 16),Z3722,Z5183⟩,⟨⟨(R u93 Z1486 93),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u60 Z2648 60),Z4152,(R Z5550 u87 87)⟩,⟨Z1834,(R u49 Z2895 49),Z4702,(R Z5856 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6056 u24 24) u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1866,(R (R Z3047 u91 91) u124 124),(R Z4789 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6660,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2214 u11 11),Z3376,Z5092⟩,⟨⟨(R (R Z1172 u7 7) u24 24),(R (R Z7510 u24 24) u88 88),(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,(R u113 Z2518 113),Z3860,Z5381⟩,⟨⟨(R u29 Z1564 29),(R Z7747 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2754,Z4310,(R Z5638 u107 107)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z6440,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1971,(R (R u60 Z3074 60) u64 64),(R (R Z4817 u72 72) u87 87)⟩,⟨⟨Z936,(R (R Z6818 u24 24) u88 88),Z936,Z936⟩,(R u109 Z2316 109),Z3539,Z5117⟩,⟨⟨Z1354,(R (R Z7639 u24 24) u88 88),Z1354,Z1354⟩,(R u113 Z2551 113),Z3885,Z5441⟩,⟨⟨Z1735,Z7824,Z1735,Z1735⟩,Z2786,(R Z4404 u87 87),(R (R Z5693 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u16 Z368 16),Z6504,(R u16 Z368 16),(R u16 Z368 16)⟩,Z2046,Z3183,(R (R Z4844 u72 72) u91 91)⟩,⟨⟨Z1009,Z6849,Z1009,Z1009⟩,(R u109 (R u106 Z2360 106) 109),Z3632,Z5152⟩,⟨⟨(R u60 Z1422 60),(R (R Z7664 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2604 113),(R Z4032 u72 72),Z5502⟩,⟨Z1822,(R (R Z2866 u24 24) u64 64),Z4576,Z5785⟩⟩,⟨⟨⟨(R u76 (R u75 Z601 75) 76),Z6576,(R u76 (R u75 Z601 75) 76),(R u76 (R u75 Z601 75) 76)⟩,(R u109 (R u106 Z2115 106) 109),(R u96 Z3294 96),(R (R Z4893 u72 72) u107 107)⟩,⟨⟨(R (R Z1091 u69 69) u87 87),Z6984,(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,(R (R Z2483 u80 80) u111 111),Z3760,Z5189⟩,⟨⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z7707,(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,Z2667,Z4176,(R (R Z5575 u87 87) u107 107)⟩,⟨Z1838,(R u113 Z2934 113),Z4716,Z5864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5984 u24 24) u88 88),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1850,(R u106 Z2991 106),(R Z4755 u72 72)⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z6608,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,(R u106 Z2175 106),(R u96 Z3310 96),(R Z4900 u72 72)⟩,⟨⟨(R Z1119 u24 24),(R (R Z7231 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u113 Z2507 113),Z3767,(R Z5335 u87 87)⟩,⟨⟨(R u29 Z1509 29),Z7721,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2679 u124 124),(R Z4258 u87 87),(R Z5582 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6184,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u109 (R u103 Z1899 103) 109),(R u60 Z3054 60),(R Z4798 u72 72)⟩,⟨⟨Z894,Z6680,Z894,Z894⟩,(R u106 Z2279 106),Z3488,Z5100⟩,⟨⟨Z1315,(R (R Z7571 u24 24) u88 88),Z1315,Z1315⟩,(R u49 Z2523 49),Z3874,(R Z5403 u107 107)⟩,⟨⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z7770,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,Z2772,Z4336,Z5648⟩⟩,⟨⟨⟨Z262,(R (R Z6460 u24 24) u88 88),Z262,Z262⟩,(R u103 Z2009 103),(R u45 (R u29 Z3115 29) 45),(R (R Z4825 u72 72) u87 87)⟩,⟨⟨(R (R Z986 u67 67) u91 91),(R (R Z6823 u24 24) u88 88),(R (R Z986 u67 67) u91 91),(R (R Z986 u67 67) u91 91)⟩,Z2329,Z3574,Z5125⟩,⟨⟨Z1369,(R (R Z7644 u24 24) u88 88),Z1369,Z1369⟩,(R u113 Z2557 113),(R Z3988 u72 72),Z5471⟩,⟨(R u106 Z1755 106),(R u103 Z2821 103),Z4452,(R Z5701 u91 91)⟩⟩,⟨⟨⟨(R (R Z485 u12 12) u42 42),(R Z6532 u64 64),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,(R Z2053 u39 39),Z3209,(R Z4863 u72 72)⟩,⟨⟨Z1031,(R Z6862 u64 64),Z1031,Z1031⟩,(R u109 Z2365 109),Z3642,Z5161⟩,⟨⟨(R u29 Z1468 29),(R (R Z7671 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2615 113),Z4126,(R (R (R Z5526 u87 87) u91 91) u107 107)⟩,⟨Z1827,Z2874,Z4614,Z5807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6004,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1855,(R u60 Z3005 60),(R (R Z4762 u72 72) u107 107)⟩,⟨⟨Z696,(R Z6628 u64 64),Z696,Z696⟩,(R u106 Z2179 106),Z3335,(R Z5082 u107 107)⟩,⟨⟨(R Z1143 u88 88),(R (R Z7489 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u113 Z2511 113),Z3823,(R Z5358 u91 91)⟩,⟨⟨(R u96 (R u93 Z1529 93) 96),Z7733,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R u113 Z2714 113),Z4277,Z5608⟩⟩,⟨⟨⟨Z87,(R (R Z6356 u24 24) u88 88),Z87,Z87⟩,Z1937,(R u60 Z3061 60),(R (R Z4807 u72 72) u107 107)⟩,⟨⟨Z921,(R Z6700 u64 64),Z921,Z921⟩,(R u45 Z2297 45),Z3512,(R Z5106 u87 87)⟩,⟨⟨Z1327,(R (R Z7576 u24 24) u88 88),Z1327,Z1327⟩,(R u49 Z2528 49),Z3878,Z5408⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),Z7785,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2776,Z4356,(R Z5667 u91 91)⟩⟩,⟨⟨⟨Z291,(R (R Z6476 u24 24) u88 88),Z291,Z291⟩,(R u103 (R u71 Z2022 71) 103),(R u109 (R u93 Z3150 93) 109),(R Z4833 u72 72)⟩,⟨⟨Z992,(R (R (R Z6828 u24 24) u64 64) u88 88),Z992,Z992⟩,(R u45 Z2337 45),Z3579,(R (R Z5132 u91 91) u107 107)⟩,⟨⟨(R Z1383 u11 11),(R (R Z7652 u24 24) u88 88),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u49 Z2578 49),(R Z3998 u72 72),Z5480⟩,⟨(R Z1788 u39 39),Z2840,(R (R Z4492 u91 91) u107 107),Z5759⟩⟩,⟨⟨⟨(R u106 (R u76 Z500 76) 106),Z6548,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u103 Z2061 103),(R Z3235 u64 64),(R Z4871 u72 72)⟩,⟨⟨(R Z1038 u88 88),Z6872,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2435,Z3691,(R Z5179 u107 107)⟩,⟨⟨(R u29 Z1477 29),(R (R Z7679 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u60 Z2645 60),(R Z4136 u87 87),(R (R Z5545 u87 87) u107 107)⟩,⟨Z1831,Z2883,(R Z4692 u107 107),Z5816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6024,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1861,Z3012,(R Z4767 u72 72)⟩,⟨⟨(R u16 Z792 16),Z6644,(R u16 Z792 16),(R u16 Z792 16)⟩,(R u106 Z2187 106),Z3352,(R Z5088 u87 87)⟩,⟨⟨Z1161,(R (R Z7506 u24 24) u88 88),Z1161,Z1161⟩,(R u113 Z2515 113),Z3830,Z5377⟩,⟨⟨(R u93 Z1534 93),Z7741,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2748,Z4296,Z5620⟩⟩,⟨⟨⟨Z141,Z6428,Z141,Z141⟩,Z1964,(R u60 Z3068 60),(R Z4812 u72 72)⟩,⟨⟨Z932,(R (R Z6719 u24 24) u88 88),Z932,Z932⟩,(R u45 Z2307 45),Z3533,(R Z5113 u87 87)⟩,⟨⟨Z1347,(R (R Z7636 u24 24) u88 88),Z1347,Z1347⟩,(R u49 Z2532 49),Z3882,Z5434⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),Z7809,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2782,Z4368,(R (R Z5674 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z2043,(R Z3180 u64 64),(R (R Z4839 u72 72) u91 91)⟩,⟨⟨Z999,Z6842,Z999,Z999⟩,(R u109 Z2357 109),Z3596,(R Z5137 u91 91)⟩,⟨⟨Z1413,(R (R Z7660 u24 24) u88 88),Z1413,Z1413⟩,(R u49 Z2591 49),(R Z4016 u72 72),(R Z5498 u107 107)⟩,⟨Z1819,Z2852,(R Z4512 u91 91),Z5781⟩⟩,⟨⟨⟨(R u76 (R u75 Z594 75) 76),Z6564,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,Z2070,(R (R Z3260 u95 95) u111 111),(R (R Z4889 u72 72) u107 107)⟩,⟨⟨Z1042,(R (R Z6979 u24 24) u88 88),Z1042,Z1042⟩,(R Z2456 u64 64),Z3756,Z5185⟩,⟨⟨(R u93 Z1488 93),(R (R Z7685 u24 24) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2651,Z4156,(R (R Z5553 u87 87) u107 107)⟩,⟨Z1835,(R u113 Z2921 113),Z4704,(R Z5858 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6060,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1867,(R (R (R Z3048 u91 91) u107 107) u124 124),(R (R Z4793 u72 72) u107 107)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6664,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2242,Z3395,Z5093⟩,⟨⟨Z1254,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1254,Z1254⟩,(R u113 Z2519 113),Z3861,(R Z5384 u107 107)⟩,⟨⟨(R u29 Z1566 29),Z7748,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2757,Z4318,(R Z5641 u107 107)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z6449 u24 24) u88 88),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1972,(R (R u60 Z3075 60) u64 64),(R (R (R Z4820 u72 72) u87 87) u107 107)⟩,⟨⟨Z941,(R (R Z6819 u24 24) u88 88),Z941,Z941⟩,(R u109 Z2322 109),Z3540,Z5118⟩,⟨⟨Z1355,(R (R Z7640 u24 24) u88 88),Z1355,Z1355⟩,(R u113 Z2552 113),Z3886,(R Z5449 u91 91)⟩,⟨⟨(R Z1736 u42 42),Z7830,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2787,(R Z4420 u87 87),(R (R Z5694 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u16 Z371 16),Z6508,(R u16 Z371 16),(R u16 Z371 16)⟩,Z2047,Z3195,(R (R Z4845 u72 72) u91 91)⟩,⟨⟨(R Z1014 u24 24),Z6850,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u109 (R u106 Z2361 106) 109),Z3633,Z5155⟩,⟨⟨(R u60 Z1428 60),(R (R Z7665 u24 24) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2605 113),(R Z4036 u72 72),Z5505⟩,⟨Z1823,Z2867,Z4584,Z5788⟩⟩,⟨⟨⟨(R u76 Z605 76),Z6580,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u106 Z2165 106),(R u96 Z3299 96),(R Z4894 u72 72)⟩,⟨⟨Z1095,Z7011,Z1095,Z1095⟩,(R (R Z2484 u80 80) u111 111),Z3761,Z5192⟩,⟨⟨(R u29 Z1505 29),Z7712,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2670,Z4182,(R (R Z5576 u87 87) u107 107)⟩,⟨Z1845,Z2946,Z4732,Z5865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z5992,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1851,(R Z2994 u124 124),(R (R Z4756 u72 72) u91 91)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6612,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u106 Z2176 106),(R Z3311 u124 124),(R Z4903 u72 72)⟩,⟨⟨Z1127,(R (R Z7235 u24 24) u88 88),Z1127,Z1127⟩,(R u113 Z2508 113),Z3794,Z5347⟩,⟨⟨(R u29 Z1510 29),Z7724,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R Z2680 u124 124),Z4262,(R Z5593 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6188 u24 24) u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u109 Z1905 109),(R u60 Z3055 60),(R Z4800 u72 72)⟩,⟨⟨Z906,(R Z6688 u64 64),Z906,Z906⟩,(R u106 (R u76 Z2281 76) 106),Z3489,Z5101⟩,⟨⟨Z1317,(R (R Z7572 u24 24) u88 88),Z1317,Z1317⟩,(R u49 Z2525 49),Z3875,(R Z5404 u107 107)⟩,⟨⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z7775 u64 64),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,Z2773,Z4350,Z5649⟩⟩,⟨⟨⟨Z263,(R (R Z6464 u24 24) u88 88),Z263,Z263⟩,(R u103 (R u71 Z2010 71) 103),(R u45 (R u29 Z3121 29) 45),(R (R Z4826 u72 72) u91 91)⟩,⟨⟨(R (R (R Z988 u67 67) u87 87) u91 91),(R (R Z6824 u24 24) u88 88),(R (R (R Z988 u67 67) u87 87) u91 91),(R (R (R Z988 u67 67) u87 87) u91 91)⟩,(R u45 Z2331 45),Z3575,Z5126⟩,⟨⟨Z1375,(R (R Z7645 u24 24) u88 88),Z1375,Z1375⟩,(R u113 Z2558 113),(R Z3990 u72 72),Z5472⟩,⟨(R u106 Z1756 106),(R u103 Z2827 103),Z4454,(R Z5755 u107 107)⟩⟩,⟨⟨⟨(R u76 Z496 76),Z6536,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u103 Z2057 103),(R Z3232 u64 64),(R Z4864 u72 72)⟩,⟨⟨Z1035,Z6863,Z1035,Z1035⟩,(R u45 Z2383 45),Z3644,Z5163⟩,⟨⟨(R u29 Z1470 29),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2616 113),Z4128,(R (R Z5527 u87 87) u91 91)⟩,⟨Z1828,Z2877,Z4616,Z5809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1856,(R u60 Z3006 60),(R Z4763 u72 72)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z6632,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u106 Z2183 106),Z3337,Z5083⟩,⟨⟨(R Z1144 u88 88),(R (R Z7501 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u113 Z2512 113),Z3826,(R Z5362 u91 91)⟩,⟨⟨(R u96 (R u93 Z1530 93) 96),Z7734,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R u113 Z2720 113),Z4278,Z5612⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6404 u24 24) u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1948,(R u60 Z3062 60),(R Z4808 u72 72)⟩,⟨⟨Z926,Z6704,Z926,Z926⟩,(R u45 Z2300 45),Z3527,(R (R Z5109 u87 87) u107 107)⟩,⟨⟨Z1329,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1329,Z1329⟩,(R u49 Z2529 49),Z3879,Z5410⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),Z7797,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2777,Z4362,(R Z5668 u91 91)⟩⟩,⟨⟨⟨Z292,(R (R Z6480 u24 24) u88 88),Z292,Z292⟩,(R (R u103 Z2024 103) u111 111),(R u109 (R u93 Z3151 93) 109),(R Z4834 u72 72)⟩,⟨⟨Z993,Z6839,Z993,Z993⟩,(R u45 Z2338 45),Z3589,(R Z5133 u91 91)⟩,⟨⟨(R Z1384 u11 11),(R (R Z7653 u24 24) u88 88),(R Z1384 u11 11),(R Z1384 u11 11)⟩,(R u49 Z2579 49),(R Z4000 u72 72),(R Z5494 u107 107)⟩,⟨(R u103 Z1797 103),Z2841,(R Z4496 u91 91),(R Z5774 u107 107)⟩⟩,⟨⟨⟨(R u106 (R u76 Z501 76) 106),Z6552,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u103 Z2062 103),Z3237,(R Z4872 u72 72)⟩,⟨⟨Z1039,(R (R Z6974 u24 24) u88 88),Z1039,Z1039⟩,(R u16 Z2444 16),Z3718,(R Z5181 u107 107)⟩,⟨⟨(R u29 Z1483 29),(R (R Z7680 u24 24) u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u60 Z2646 60),Z4138,(R Z5546 u87 87)⟩,⟨Z1832,(R Z2889 u88 88),Z4694,(R Z5853 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6028 u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1863,Z3018,(R Z4786 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6648,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u106 Z2188 106),Z3357,Z5089⟩,⟨⟨(R (R Z1169 u7 7) u24 24),(R (R Z7507 u24 24) u88 88),(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,(R u113 Z2516 113),Z3854,Z5378⟩,⟨⟨(R u93 Z1535 93),Z7742,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2749,Z4298,Z5621⟩⟩,⟨⟨⟨Z160,Z6432,Z160,Z160⟩,Z1966,(R u60 Z3072 60),(R (R Z4813 u72 72) u87 87)⟩,⟨⟨Z933,(R (R Z6794 u24 24) u88 88),Z933,Z933⟩,(R u109 Z2314 109),Z3536,(R Z5114 u87 87)⟩,⟨⟨Z1348,(R (R Z7637 u24 24) u88 88),Z1348,Z1348⟩,(R u113 Z2549 113),Z3883,Z5438⟩,⟨⟨(R Z1733 u42 42),Z7821,(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2784,(R (R Z4376 u87 87) u91 91),(R Z5675 u91 91)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z6496,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z2044,(R Z3181 u64 64),(R (R Z4840 u72 72) u91 91)⟩,⟨⟨Z1004,(R Z6847 u64 64),Z1004,Z1004⟩,(R u109 Z2358 109),Z3613,Z5148⟩,⟨⟨Z1415,(R (R Z7661 u24 24) u88 88),Z1415,Z1415⟩,(R u113 Z2602 113),(R (R Z4028 u72 72) u107 107),Z5499⟩,⟨Z1820,(R (R Z2864 u24 24) u64 64),Z4556,Z5782⟩⟩,⟨⟨⟨(R u76 (R u75 Z599 75) 76),(R Z6568 u64 64),(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,(R Z2082 u72 72),(R (R Z3261 u95 95) u111 111),(R (R Z4890 u72 72) u107 107)⟩,⟨⟨(R u29 Z1044 29),(R (R Z6980 u24 24) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2475,Z3758,Z5186⟩,⟨⟨(R u93 Z1493 93),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2660,(R Z4168 u107 107),(R (R Z5572 u87 87) u107 107)⟩,⟨Z1836,(R u113 Z2928 113),Z4708,(R Z5859 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6080,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1868,(R (R (R Z3049 u91 91) u107 107) u124 124),(R Z4794 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6668,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u60 Z2248 60),Z3417,(R Z5096 u107 107)⟩,⟨⟨(R u29 Z1255 29),(R Z7566 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2520 113),Z3866,Z5386⟩,⟨⟨(R u29 Z1568 29),(R Z7753 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2763,(R Z4322 u91 91),Z5643⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z6451 u24 24) u88 88),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1975,(R (R u60 Z3077 60) u64 64),(R (R Z4821 u72 72) u87 87)⟩,⟨⟨Z959,(R (R Z6820 u24 24) u88 88),Z959,Z959⟩,(R u109 Z2323 109),Z3563,(R Z5121 u107 107)⟩,⟨⟨Z1356,(R (R Z7641 u24 24) u88 88),Z1356,Z1356⟩,(R u113 Z2553 113),(R Z3978 u72 72),Z5464⟩,⟨⟨(R Z1737 u42 42),(R Z7842 u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2796,(R Z4424 u91 91),(R (R Z5696 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R Z376 u7 7) u24 24),Z6516,(R (R Z376 u7 7) u24 24),(R (R Z376 u7 7) u24 24)⟩,Z2048,Z3198,(R (R Z4847 u72 72) u91 91)⟩,⟨⟨Z1025,(R Z6855 u64 64),Z1025,Z1025⟩,(R u109 (R u106 Z2362 106) 109),Z3635,Z5156⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2612 113),(R Z4042 u72 72),Z5508⟩,⟨Z1824,Z2868,Z4588,(R Z5802 u107 107)⟩⟩,⟨⟨⟨(R u76 Z606 76),Z6592,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u106 Z2166 106),(R u96 Z3300 96),(R Z4896 u72 72)⟩,⟨⟨Z1114,Z7013,Z1114,Z1114⟩,(R (R Z2485 u80 80) u111 111),Z3762,Z5322⟩,⟨⟨(R u29 Z1506 29),Z7713,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2675 u124 124),Z4184,(R Z5577 u87 87)⟩,⟨Z1847,(R u60 Z2959 60),(R Z4752 u72 72),Z5868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15132 ok15132)
