import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s27565 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135001675037114412) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 9371864810638310735902) (lf 57727112241189) (lf 57727112241189)) (node (lf 65426781003847) (lf 1071971070926241872) (lf 65426781003847) (lf 65426781003847)) (lf 69827109511255)) (node (node (lf 110512261177481) (lf 7527091316375616405520) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339638464533) (lf 9372080991117006307372) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956932425629850) (lf 738667308461096972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 114852565098911132447113276)) (node (node (lf 1140957193) (lf 98967589650476) (lf 1140957193) (lf 1140957193)) (node (lf 116561924391044) (lf 1130484879725854732) (lf 116561924391044) (lf 116561924391044)) (node (lf 7852597349) (lf 8781587017975575740452) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 963870386419851398) (lf 6346391615862070296604) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15906513101) (lf 936838892849070116) (lf 15906513101) (lf 15906513101)) (lf 139104127639725) (lf 3375473))) (node (node (node (lf 1089541) (lf 100065222246416) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 7379472340983537303592) (lf 57728185999369) (lf 57728185999369)) (node (lf 9076798002144061571270) (lf 1130534363923857512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 135805995245751)) (node (node (lf 15944059559941) (lf 1134986279256702992) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339772698647) (lf 1117004865827618892) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832738461) (lf 7305649321597894688782) (lf 14832738461) (lf 14832738461)) (lf 2089185)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (node (lf 1646665) (lf 1130534357749841932) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1062963868517138488) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 10551960982613777399830) (lf 6715425576528734748700) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 53331750412365) (lf 138001997414438) (lf 53331750412365) (lf 53331750412365)) (lf 17114718443) (lf 3441021))) (node (node (node (lf 1351813) (lf 9150287701274697891856) (lf 1351813) (lf 1351813)) (node (lf 7315234853) (lf 900812289685913640) (lf 7315234853) (lf 7315234853)) (node (lf 12691900403601495457864) (lf 7969633025762309292040) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 66528440295481)) (node (node (lf 112709673787525) (lf 112160655638556) (lf 112709673787525) (lf 112709673787525)) (node (lf 1405189058262908968) (lf 9298276023513268551766) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 14967038111) (lf 8707601874500905631764) (lf 14967038111) (lf 14967038111)) (lf 3482023)) (node (node (lf 10182981059645083369476) (lf 136352864600136) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 119311039013063) (lf 1130493676355878932) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500738633) (lf 8781695128555888640080) (lf 66527500738633) (lf 66527500738633)) (lf 3391821)) (node (node (lf 319523) (lf 9371900838335818137628) (lf 319523) (lf 319523)) (node (lf 123709085556937) (lf 114359611818040) (lf 123709085556937) (lf 123709085556937)) (lf 16443662547) (lf 11275624488))) (node (node (node (lf 13355835527) (lf 7895963147455695224848) (lf 13355835527) (lf 13355835527)) (node (lf 1949838) (lf 9150593959243499175976) (lf 1949838) (lf 1949838)) (node (lf 778315) (lf 7674737322161552801800) (lf 778315) (lf 778315)) (lf 16712114409)) (node (node (lf 43432789794823) (lf 117658348077086) (lf 43432789794823) (lf 43432789794823)) (node (lf 4094009373) (lf 1130512367248523272) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 936838887815561252) (lf 843877) (lf 843877)) (lf 3522833)) (node (node (lf 30238650327047) (lf 117661971955796) (lf 30238650327047) (lf 30238650327047)) (node (lf 8560262142083443769480) (lf 891797948437413910) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1117020815994978472) (lf 3318163)) (node (node (lf 99517413499013) (lf 6715389548831227346974) (lf 99517413499013) (lf 99517413499013)) (node (lf 102762974726248130400632852) (lf 1044943975603830854) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576213) (lf 17046683683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135017065582231619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1134993975838097438) (lf 31338833174537) (lf 31338833174537)) (node (lf 103367511432038939215151174) (lf 1044953871208480856) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 69826975031351)) (node (node (lf 900812293645844612) (lf 9297978747454954586128) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337380) (lf 9150548929844295155764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321693) (lf 8560027917512914272268) (lf 6510321693) (lf 6510321693)) (lf 2089087)) (node (node (lf 10035389073414974177288) (lf 11543363628) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1630279) (lf 85221546704908) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 8707836070477622345764) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 1302683) (lf 8264852999531353325596) (lf 1302683) (lf 1302683)) (node (lf 14832738445) (lf 1044925283906158628) (lf 14832738445) (lf 14832738445)) (lf 130307497500845) (lf 3195253))) (node (node (node (lf 1409392645) (lf 116557896908816) (lf 1409392645) (lf 1409392645)) (node (lf 127554691563656) (lf 8264916056523206393896) (lf 127554691563656) (lf 127554691563656)) (node (lf 9076798002144061472918) (lf 1130534364192292972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135805189939383)) (node (node (lf 24740957888517) (lf 9298122862643030704144) (lf 24740957888517) (lf 24740957888517)) (node (lf 65424633159703) (lf 9371909871923351961676) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338135) (lf 8707601871202370748430) (lf 6510338135) (lf 6510338135)) (lf 139654890193120)) (node (node (lf 12013707411) (lf 112162400469046) (lf 12013707411) (lf 12013707411)) (node (lf 57730333745223) (lf 85221680922638) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 1071984262045827128) (lf 7449927751) (lf 7449927751)) (lf 3359035)) (node (node (lf 14966579351) (lf 9150404801462079504412) (lf 14966579351) (lf 14966579351)) (node (lf 5436465225) (lf 138003205521446) (lf 5436465225) (lf 5436465225)) (lf 909421) (lf 3359103))) (node (node (node (lf 2617319431) (lf 6641539514444890226704) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 9371846801737359360040) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709622509769) (lf 738665109437841416) (lf 123709622509769) (lf 123709622509769)) (lf 66528305946681)) (node (node (lf 112710479093893) (lf 123155772080156) (lf 112710479093893) (lf 112710479093893)) (node (lf 1007679) (lf 698136016694919176) (lf 1007679) (lf 1007679)) (node (lf 12986944728738600517712) (lf 9076861015148939018260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 117110136283283) (lf 116561923440716) (lf 117110136283283) (lf 117110136283283)) (node (lf 119310502125705) (lf 137998641856532) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807751456828358694338600) (lf 9076861048134287851600) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342675)) (node (node (lf 1400995) (lf 9298275991627431346204) (lf 1400995) (lf 1400995)) (node (lf 123159329702032) (lf 138004279394360) (lf 123159329702032) (lf 123159329702032)) (lf 16309182643) (lf 12215148598))) (node (node (node (lf 40134926016521) (lf 6715389541134645952528) (lf 40134926016521) (lf 40134926016521)) (node (lf 335889) (lf 7822230229749414133804) (lf 335889) (lf 335889)) (node (lf 1810635) (lf 8560226073697495678984) (lf 1810635) (lf 1810635)) (lf 1121531563521933528)) (node (node (lf 9731956875) (lf 139648580960286) (lf 9731956875) (lf 9731956875)) (node (lf 8523341879) (lf 1130522262853320712) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 936838887815708708) (lf 1925349) (lf 1925349)) (lf 3211543)) (node (node (lf 10256777044238822162438) (lf 139652204838996) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13758980235) (lf 1130531059885998102) (lf 13758980235) (lf 13758980235)) (lf 15906726059) (lf 3473761)) (node (node (lf 8412490009117514285188) (lf 8264952079822667284510) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16443416787) (lf 1071965573368102982) (lf 16443416787) (lf 16443416787)) (lf 139104933028021) (lf 810740302842593320)))) (node (node (node (node (lf 1335429) (lf 1135023665269669972) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 8265105202209998159902) (lf 2751766537) (lf 2751766537)) (node (lf 122610110881943) (lf 1071975468972752984) (lf 122610110881943) (lf 122610110881943)) (lf 136905775538391)) (node (node (lf 9597722763) (lf 9298059812248247402512) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 9371954894725486215220) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241755165) (lf 8707800028486463782924) (lf 6241755165) (lf 6241755165)) (lf 115457101795695841518534718)) (node (node (lf 9731956873) (lf 136350985551916) (lf 9731956873) (lf 9731956873)) (node (lf 98531217821732469624815622) (lf 1130517865075179532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 114354578456614) (lf 15638241445) (lf 15638241445)) (lf 3227943)) (node (node (lf 10478164980977407000588) (lf 7379454319987958022172) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535523106831) (lf 1071946881670430756) (lf 44535523106831) (lf 44535523106831)) (lf 1067481769849749676) (lf 3375481))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 7379517376979811090472) (lf 1400875) (lf 1400875)) (node (lf 66526426882133) (lf 1108016360619688046) (lf 66526426882133) (lf 66526426882133)) (lf 9150697582724241866934)) (node (node (lf 81000833945388945089052676) (lf 9372062961325334003728) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16510279858) (lf 1135024762163740750) (lf 16510279858) (lf 16510279858)) (node (lf 6376054863) (lf 972855590743490574) (lf 6376054863) (lf 6376054863)) (lf 3227907)) (node (node (lf 14161436819) (lf 123157516910646) (lf 14161436819) (lf 14161436819)) (node (lf 48933703852041) (lf 936833944174329870) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 8560262136579375169606) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 1302673) (lf 8265060165114212745244) (lf 1302673) (lf 1302673)) (node (lf 5436448841) (lf 138004547862566) (lf 5436448841) (lf 5436448841)) (lf 893033) (lf 3473791))) (node (node (node (lf 4764852231) (lf 8264852992934283558928) (lf 4764852231) (lf 4764852231)) (node (lf 129753983303844) (lf 1116985074618318888) (lf 129753983303844) (lf 129753983303844)) (node (lf 136903762026697) (lf 74770549096456) (lf 136903762026697) (lf 136903762026697)) (lf 13872496543863466033208)) (node (node (lf 7526974222789667537028) (lf 92369580261406) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2056371) (lf 1130485978969063432) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 7674584207470803320854) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3293449)) (node (node (lf 117110136283269) (lf 138552156323916) (lf 117110136283269) (lf 117110136283269)) (node (lf 14027399305) (lf 1062934734143586324) (lf 14027399305) (lf 14027399305)) (node (lf 136904835899561) (lf 9076897092324469669996) (lf 136904835899561) (lf 136904835899561)) (lf 3424599)) (node (node (lf 88253503491431971867082756) (lf 6715371534432717832222) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16309199059) (lf 134150821412920) (lf 16309199059) (lf 16309199059)) (lf 66528306159669) (lf 639043))) (node (node (node (lf 9740205152082650513412) (lf 9371720687753653223440) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282405043) (lf 7822320301741961707564) (lf 12282405043) (lf 12282405043)) (node (lf 1827019) (lf 8781623031379431981064) (lf 1827019) (lf 1827019)) (lf 2089211)) (node (node (lf 10671480967) (lf 109962437656616) (lf 10671480967) (lf 10671480967)) (node (lf 680003) (lf 1130533257969762312) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 7969885242734605287460) (lf 1990887) (lf 1990887)) (lf 3440925)) (node (node (lf 100615985488007) (lf 139652339056726) (lf 100615985488007) (lf 100615985488007)) (node (lf 100344827939109294114947084) (lf 1107970730551590934) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1941613) (lf 3309923)) (node (node (lf 10847144912192706764834) (lf 7896026205547059920926) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 16443482325) (lf 1107994370387132486) (lf 16443482325) (lf 16443482325)) (lf 139104664461493) (lf 1144006675268616232)))) (node (node (node (node (lf 1204363) (lf 86871082516496) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 9372062969021915398174) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804116164759) (lf 1130538760896692312) (lf 135804116164759) (lf 135804116164759)) (lf 136905775440055)) (node (node (lf 1155085) (lf 954842291477528592) (lf 1155085) (lf 1155085)) (node (lf 134152566751380) (lf 9371909859828724056118) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832804045) (lf 6051207674188580175886) (lf 14832804045) (lf 14832804045)) (lf 1148555360443678942)) (node (node (lf 114908697043081) (lf 112162266251316) (lf 114908697043081) (lf 114908697043081)) (node (lf 117661167575174) (lf 1130531059214909452) (lf 117661167575174) (lf 117661167575174)) (node (lf 2007269) (lf 1044953867785797670) (lf 2007269) (lf 2007269)) (lf 3244337)) (node (node (lf 14832345229) (lf 8264898035527627112476) (lf 14832345229) (lf 14832345229)) (node (lf 100949364644900102929465414) (lf 1130538757407031332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1957999) (lf 3219847))) (node (node (node (lf 11074117765) (lf 6715317483540607893520) (lf 11074117765) (lf 11074117765)) (node (lf 1400971) (lf 8264961092519480180776) (lf 1400971) (lf 1400971)) (node (lf 53332287332425) (lf 630578718380752904) (lf 53332287332425) (lf 53332287332425)) (lf 66528440393833)) (node (node (lf 95118293049483) (lf 94568469331996) (lf 95118293049483) (lf 95118293049483)) (node (lf 66524279136309) (lf 1144052852273938510) (lf 66524279136309) (lf 66524279136309)) (node (lf 6375989279) (lf 9076861011850404134926) (lf 6375989279) (lf 6375989279)) (lf 3326211)) (node (node (lf 46731190509587) (lf 13422411848) (lf 46731190509587) (lf 46731190509587)) (node (lf 14027399367) (lf 1071941932995690510) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 8781623070961850581072) (lf 16577847527) (lf 16577847527)) (lf 3260743)) (node (node (lf 1843357) (lf 954848888547295260) (lf 1843357) (lf 1843357)) (node (lf 6510223433) (lf 135250333057062) (lf 6510223433) (lf 6510223433)) (lf 1990771) (lf 774708755769425936))) (node (node (node (lf 9597689991) (lf 6346436645261274316816) (lf 9597689991) (lf 9597689991)) (node (lf 16040419471) (lf 9150539916047970631720) (lf 16040419471) (lf 16040419471)) (node (lf 1117015867454554312) (lf 891787497708126216) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905775554793)) (node (node (lf 7527046286980976582788) (lf 109961766567966) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 137450900242586) (lf 137997836402696) (lf 137450900242586) (lf 137450900242586)) (node (lf 15101272273) (lf 8560226081394077073430) (lf 15101272273) (lf 15101272273)) (lf 3162383)) (node (node (lf 954862087049461892) (lf 15033172046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 128107668971721) (lf 85222217793558) (lf 128107668971721) (lf 128107668971721)) (lf 1117020816129425576) (lf 3359067)) (node (node (lf 95119098552453) (lf 8264898036627138740254) (lf 95119098552453) (lf 95119098552453)) (node (lf 1089988771796639890) (lf 936857584546742342) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 66528305913909) (lf 15033172035))) (node (node (node (lf 110512261111943) (lf 7822230214356251344912) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308953267) (lf 9150548925446248644652) (lf 16308953267) (lf 16308953267)) (node (lf 2056403) (lf 639588116658765836) (lf 2056403) (lf 2056403)) (lf 14020088513050675347548)) (node (node (lf 1140973581) (lf 123156577386536) (lf 1140973581) (lf 1140973581)) (node (lf 15369674957) (lf 1130537656016338952) (lf 15369674957) (lf 15369674957)) (node (lf 1990819) (lf 9002902910864219226148) (lf 1990819) (lf 1990819)) (lf 3359007)) (node (node (lf 819742003734659206) (lf 138555109113976) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15906480331) (lf 90170355810340) (lf 15906480331) (lf 15906480331)) (lf 8389500973) (lf 3260777)) (node (node (lf 1384489) (lf 900806792127774750) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 1044949473161969744) (lf 1761367) (lf 1761367)) (lf 9298276040563618513076) (lf 918828892922937388))))) (node (node (node (node (node (lf 155653) (lf 954862087988478004) (lf 155653) (lf 155653)) (node (lf 3825541159) (lf 963857187447881758) (lf 3825541159) (lf 3825541159)) (node (lf 47834326425623) (lf 1130534362313244752) (lf 47834326425623) (lf 47834326425623)) (lf 69827109511223)) (node (node (lf 756683911430455428) (lf 819734302253563920) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64325255864357) (lf 7896026217641687826484) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321749) (lf 7305649320498383061004) (lf 6510321749) (lf 6510321749)) (lf 16980549869)) (node (node (lf 44531361882121) (lf 100067101294636) (lf 44531361882121) (lf 44531361882121)) (node (lf 125358017413252) (lf 698140415009931276) (lf 125358017413252) (lf 125358017413252)) (node (lf 7047258149) (lf 9002947946860493013028) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 237595) (lf 6641539521041959993372) (lf 237595) (lf 237595)) (node (lf 14027432077) (lf 1130517866685792292) (lf 14027432077) (lf 14027432077)) (lf 130307900154029) (lf 3457393))) (node (node (node (lf 872488965) (lf 109960827043856) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 7527046293573482151976) (lf 128104447385737) (lf 128104447385737)) (node (lf 8191327264458147414166) (lf 1130537662458789992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310323415)) (node (node (lf 24740957921293) (lf 1143993478645661712) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 9371900864724097204300) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353181) (lf 7674584203072756809742) (lf 16980353181) (lf 16980353181)) (lf 2072825)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (node (lf 48933703852103) (lf 1098963530625744908) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 1098992666072973368) (lf 7986815079) (lf 7986815079)) (lf 3522871)) (node (node (lf 10551960982613777399822) (lf 8264952078723155656732) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5436465229) (lf 114359611818022) (lf 5436465229) (lf 5436465229)) (lf 17114718439) (lf 3473789))) (node (node (node (lf 1105927) (lf 9297861653864642740240) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 8265042157312772997160) (lf 7315234829) (lf 7315234829)) (node (lf 123709622509781) (lf 7969669054559328321544) (lf 123709622509781) (lf 123709622509781)) (lf 66528440164409)) (node (node (lf 112710479126669) (lf 10469621788) (lf 112710479126669) (lf 112710479126669)) (node (lf 1405189058262892584) (lf 9298276029010826690656) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 17114587295) (lf 1062930883168108564) (lf 17114587295) (lf 17114587295)) (lf 3514795)) (node (node (lf 10182981059645553156100) (lf 138551887888456) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 128107132035271) (lf 85222083575828) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731139051561) (lf 9003056057440805912656) (lf 57731139051561) (lf 57731139051561)) (lf 3457357)) (node (node (lf 352291) (lf 9150548916650155622428) (lf 352291) (lf 352291)) (node (lf 114912724066449) (lf 138002668585016) (lf 114912724066449) (lf 114912724066449)) (lf 16443662515) (lf 11543085091))) (node (node (node (lf 13355901063) (lf 8264898028930557345808) (lf 13355901063) (lf 13355901063)) (node (lf 3020234769) (lf 9298167911833444024360) (lf 3020234769) (lf 3020234769)) (node (lf 680011) (lf 7969885227341442498568) (lf 680011) (lf 680011)) (lf 16712114393)) (node (node (lf 9961376916589078724614) (lf 123155906297886) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8389107757) (lf 936833943771676680) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 972867685371396132) (lf 843843) (lf 843843)) (lf 3195157)) (node (node (lf 47830836371463) (lf 123159530176596) (lf 47830836371463) (lf 47830836371463)) (node (lf 1663051) (lf 1130512368188047382) (lf 1663051) (lf 1663051)) (lf 7449976939) (lf 3375457)) (node (node (lf 125906229502117) (lf 774706002561171486) (lf 125906229502117) (lf 125906229502117)) (node (lf 12544308436063486623764) (lf 1130531063107223622) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 139104664576181) (lf 17046683715)))) (node (node (node (node (lf 1106053) (lf 1135019264605519939) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 1144001175227056158) (lf 57728185999399) (lf 57728185999399)) (node (lf 103367511432038939215151126) (lf 1130531064315183192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113039213253971786519593014)) (node (node (lf 900812294115631238) (lf 9371765723749927010320) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 93091568025198314593337364) (lf 9371909858729212428340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369941) (lf 936825693676175372) (lf 8389369941) (lf 8389369941)) (lf 14093884496544902529118)) (node (node (lf 79724190736521) (lf 116559775957036) (lf 79724190736521) (lf 79724190736521)) (node (lf 47834058006599) (lf 85221546852364) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 8707908128071660404772) (lf 15906709733) (lf 15906709733)) (lf 3309861)) (node (node (lf 1269907) (lf 9297870667660967264284) (lf 1269907) (lf 1269907)) (node (lf 15906480269) (lf 1130531060825522212) (lf 15906480269) (lf 15906480269)) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 2483134469) (lf 117657408552976) (lf 2483134469) (lf 2483134469)) (node (lf 127554691563656) (lf 9297933724652820332584) (lf 127554691563656) (lf 127554691563656)) (node (lf 9076798001593970114710) (lf 1099008061853302892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372063017957968363734)) (node (node (lf 42333143932933) (lf 9298167898639304491024) (lf 42333143932933) (lf 42333143932933)) (node (lf 93696104730989123407855638) (lf 9372062994310682837068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338127) (lf 8781388847497343172622) (lf 6510338127) (lf 6510338127)) (lf 3162371)) (node (node (lf 14161191059) (lf 12214452278) (lf 14161191059) (lf 14161191059)) (node (lf 48933166964745) (lf 137998239055886) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 1108015258624950328) (lf 7449927719) (lf 7449927719)) (lf 3391803)) (node (node (lf 14966579343) (lf 9371765730346996776988) (lf 14966579343) (lf 14966579343)) (node (lf 6510223439) (lf 127553751547942) (lf 6510223439) (lf 6510223439)) (lf 7449944145) (lf 3383707))) (node (node (node (lf 4764803079) (lf 6715326490739862650896) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 8265060171711282511912) (lf 130303739125901) (lf 130303739125901)) (node (lf 136903762043081) (lf 7674584199774221926408) (lf 136903762043081) (lf 136903762043081)) (lf 66527500640313)) (node (node (lf 112711552835717) (lf 136349911810076) (lf 112711552835717) (lf 112711552835717)) (node (lf 94905178124558540946620442) (lf 698139315229851656) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348696) (lf 738672804811276310) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211529)) (node (node (lf 99516339626117) (lf 117661435084876) (lf 99516339626117) (lf 99516339626117)) (node (lf 128106595147913) (lf 891797948303196180) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 9076861052532334362712) (lf 136904835915945) (lf 136904835915945)) (lf 3391829)) (node (node (lf 1466531) (lf 9372062967922403770396) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 129752774836280) (lf 5839167571) (lf 5839167571)) (lf 9224480056519836713138) (lf 12214362166))) (node (node (node (lf 9740061023700435124228) (lf 7379472327789397770256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 167128720539664) (lf 7896026213243641315372) (lf 167128720539664) (lf 167128720539664)) (node (lf 2056413) (lf 9076734907762302648328) (lf 2056413) (lf 2056413)) (lf 1024123)) (node (node (lf 9731956871) (lf 94569274638376) (lf 9731956871) (lf 9731956871)) (node (lf 8523341855) (lf 1044920334828765192) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 972867685371543588) (lf 1990885) (lf 1990885)) (lf 3277079)) (node (node (lf 100615985488019) (lf 123159664394326) (lf 100615985488019) (lf 100615985488019)) (node (lf 128656552321162) (lf 1062934734277804054) (lf 128656552321162) (lf 128656552321162)) (lf 16040943819) (lf 3490145)) (node (node (lf 8412526037914533249156) (lf 9371756724247253647390) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295916693) (lf 1130534361642156102) (lf 14295916693) (lf 14295916693)) (lf 136905641205941) (lf 819747502097350696)))) (node (node (node (node (lf 1138823) (lf 1135024762163740739) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 9150548917749667250206) (lf 7046766629) (lf 7046766629)) (node (lf 135804250415303) (lf 1130534362850115672) (lf 135804250415303) (lf 135804250415303)) (lf 136905775538359)) (node (node (lf 13624254603) (lf 7822338300747308433424) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 9372080995515052818484) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369885) (lf 8707836057283482812428) (lf 8389369885) (lf 8389369885)) (lf 17114783983)) (node (node (lf 114908697059465) (lf 138550008840236) (lf 114908697059465) (lf 114908697059465)) (node (lf 98531217821735768159698950) (lf 972862741059141644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 118753161838630) (lf 16443613413) (lf 16443613413)) (lf 3260711)) (node (node (lf 10478164998020038606868) (lf 756690504540028956) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 61028331806735) (lf 1098968479434702884) (lf 61028331806735) (lf 61028331806735)) (lf 1135037413930401964) (lf 3424633))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (node (lf 1417387) (lf 819747496393097256) (lf 1417387) (lf 1417387)) (node (lf 53332287348809) (lf 1130538762373087342) (lf 53332287348809) (lf 53332287348809)) (lf 9372063017957162926262)) (node (node (lf 81000834017446539126980612) (lf 9372080975723843518480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252212596886) (lf 1144031961552699470) (lf 135252212596886) (lf 135252212596886)) (node (lf 8523604055) (lf 936826793187803150) (lf 8523604055) (lf 8523604055)) (lf 3260675)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729796874249) (lf 1044920335231418382) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 9076861042636729712710) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 15100797073) (lf 9150503880653881835548) (lf 15100797073) (lf 15100797073)) (node (lf 6510223437) (lf 130852286480422) (lf 6510223437) (lf 6510223437)) (lf 893009) (lf 3506559))) (node (node (node (lf 2617434119) (lf 9150296708473952649232) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 1134999473396236328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008925627905638600) (lf 936823494652772360) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 13872496543862660726840)) (node (node (lf 7527046280383705464964) (lf 94568603549726) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400987) (lf 738675560167014408) (lf 1400987) (lf 1400987)) (node (lf 15101321433) (lf 7969732112650693017622) (lf 15101321433) (lf 15101321433)) (lf 3326217)) (node (node (lf 810733704834072708) (lf 139651667968076) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15638143177) (lf 1130537656821645332) (lf 15638143177) (lf 15638143177)) (lf 128108474212521) (lf 3178841)) (node (node (lf 88255274378863047984037892) (lf 7379454321087469649950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295916691) (lf 138005084799032) (lf 14295916691) (lf 14295916691)) (lf 68727597867093) (lf 14227767363))) (node (node (node (lf 9740205152083120300038) (lf 6715425569931664982032) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12148170899) (lf 954857684640317484) (lf 12148170899) (lf 12148170899)) (node (lf 2056415) (lf 9002983960264349253640) (lf 2056415) (lf 2056415)) (lf 2056435)) (node (node (lf 711647915559436422) (lf 112161460944936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 14295867593) (lf 1071941932593037320) (lf 14295867593) (lf 14295867593)) (node (lf 1892515) (lf 8560181053094384680996) (lf 1892515) (lf 1892515)) (lf 3473693)) (node (node (lf 118208171532423) (lf 136354475212896) (lf 118208171532423) (lf 118208171532423)) (node (lf 14027432139) (lf 1130538756467507222) (lf 14027432139) (lf 14027432139)) (lf 7315742765) (lf 3342691)) (node (node (lf 10847144904496058220550) (lf 9150404802561591132190) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14832803989) (lf 1130538759688732742) (lf 14832803989) (lf 14832803989)) (lf 139104664330421) (lf 810742501865848876)))) (node (node (node (node (lf 1335435) (lf 92368640737296) (lf 1335435) (lf 1335435)) (node (lf 3825541129) (lf 9372080983420424912926) (lf 3825541129) (lf 3825541129)) (node (lf 135804653068487) (lf 1062977065811017832) (lf 135804653068487) (lf 135804653068487)) (lf 136905775308983)) (node (node (lf 15944059559947) (lf 963849490866487312) (lf 15944059559947) (lf 15944059559947)) (node (lf 1098977826827436180) (lf 9372080996614564446262) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353237) (lf 7969669057857863204878) (lf 16980353237) (lf 16980353237)) (lf 2089213)) (node (node (lf 14026940557) (lf 12080234548) (lf 14026940557) (lf 14026940557)) (node (lf 126457260597382) (lf 1062934733606715404) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443547813) (lf 1108015258624950310) (lf 16443547813) (lf 16443547813)) (lf 3391797)) (node (node (lf 990878240020267148) (lf 9297915703657241051164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 100948774286038799349235726) (lf 10402332710) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449960527) (lf 3375485))) (node (node (node (lf 1155205) (lf 702640711941718032) (lf 1155205) (lf 1155205)) (node (lf 1925291) (lf 9150404808059149271080) (lf 1925291) (lf 1925291)) (node (lf 66526963769429) (lf 7674476113383164837896) (lf 66526963769429) (lf 66526963769429)) (lf 66528440393817)) (node (node (lf 112710479093899) (lf 98966515908636) (lf 112710479093899) (lf 112710479093899)) (node (lf 66524279136297) (lf 9150593983432754987092) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523603999) (lf 7305649324896429572116) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 29139004465157) (lf 116561655005256) (lf 29139004465157) (lf 29139004465157)) (node (lf 14564270279) (lf 1130534357884059662) (lf 14564270279) (lf 14564270279)) (node (lf 16040911047) (lf 9002983999846767853648) (lf 16040911047) (lf 16040911047)) (lf 3293511)) (node (node (lf 1843345) (lf 1134992876326469660) (lf 1843345) (lf 1843345)) (node (lf 53331750363153) (lf 138005219033126) (lf 53331750363153) (lf 53331750363153)) (lf 7986913395) (lf 918813493921603600))) (node (node (node (lf 10134560903) (lf 6715371526736136437776) (lf 10134560903) (lf 10134560903)) (node (lf 1392782) (lf 9150548923247225389096) (lf 1392782) (lf 1392782)) (node (lf 778333) (lf 936823494652919816) (lf 778333) (lf 778333)) (lf 16712130793)) (node (node (lf 1171471) (lf 112160789856286) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 85221278416904) (lf 4094074925) (lf 4094074925)) (node (lf 15101272273) (lf 9076861016248450646038) (lf 15101272273) (lf 15101272273)) (lf 3211535)) (node (node (lf 954862087519248516) (lf 16643981390) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 119311039013001) (lf 137998775926806) (lf 119311039013001) (lf 119311039013001)) (lf 1049465172316979368) (lf 3391835)) (node (node (lf 125905692598437) (lf 9150341752166807830558) (lf 125905692598437) (lf 125905692598437)) (node (lf 1744981) (lf 1130517868967493702) (lf 1744981) (lf 1744981)) (lf 68727329169461) (lf 16643981379))) (node (node (node (lf 92918464454789) (lf 9297969740255699828752) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308920467) (lf 9371909854331165917228) (lf 16308920467) (lf 16308920467)) (node (lf 1728667) (lf 7674485122781442850828) (lf 1728667) (lf 1728667)) (lf 14020088513050675347516)) (node (node (lf 1140973577) (lf 136350717116456) (lf 1140973577) (lf 1140973577)) (node (lf 14295867525) (lf 1130538755527983112) (lf 14295867525) (lf 14295867525)) (node (lf 1089999768121016482) (lf 7969930278730879074340) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3408159)) (node (node (lf 963857191810515078) (lf 139654620758136) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13758980237) (lf 137999715598372) (lf 13758980237) (lf 13758980237)) (lf 7315497005) (lf 3309929)) (node (node (lf 2751782949) (lf 7896125284738862252062) (lf 2751782949) (lf 2751782949)) (node (lf 65426915254343) (lf 1130531063778312272) (lf 65426915254343) (lf 65426915254343)) (lf 9150688575524852891828) (lf 94568939372588))))) (node (node (node (node (node (lf 90119) (lf 1116991674574110772) (lf 90119) (lf 90119)) (node (lf 2751782921) (lf 1008893184392675358) (lf 2751782921) (lf 2751782921)) (node (lf 65426781003799) (lf 1130537660848177232) (lf 65426781003799) (lf 65426781003799)) (lf 66528440279095)) (node (node (lf 900799099506311300) (lf 7822239221555506102288) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864341) (lf 9150404814656219037748) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321741) (lf 7674584201973245181964) (lf 6510321741) (lf 6510321741)) (lf 16980484317)) (node (node (lf 5435957261) (lf 109962706092076) (lf 5435957261) (lf 5435957261)) (node (lf 125358554284164) (lf 738675560435449868) (lf 125358554284164) (lf 125358554284164)) (node (lf 7852630117) (lf 9076734923155465437220) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 253979) (lf 6715326497336932417564) (lf 253979) (lf 253979)) (node (lf 130306155323533) (lf 972867689868099620) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590605) (lf 3482023))) (node (node (node (lf 1409359877) (lf 112159850332176) (lf 1409359877) (lf 1409359877)) (node (lf 11342741640) (lf 774711500119310376) (lf 11342741640) (lf 11342741640)) (node (lf 9076798002144061571222) (lf 1108013062084804712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310323383)) (node (node (lf 42333143965709) (lf 9298113855443775946768) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508503) (lf 8265105227498765598796) (lf 65424767508503) (lf 65424767508503)) (node (lf 9298167940976408625308) (lf 7969732108252646506510) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2072801)) (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (node (lf 57729796874311) (lf 1107970729880502284) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 1107999865461932088) (lf 7047274567) (lf 7047274567)) (lf 3178809)) (node (node (lf 86441664369572064459407374) (lf 9297969746852769595420) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535523155985) (lf 138002668584998) (lf 44535523155985) (lf 44535523155985)) (lf 139654017663206) (lf 3506557))) (node (node (node (lf 1006706695) (lf 9371648630159615164432) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 9150485872852442087464) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441764553) (lf 8559964864919107715080) (lf 119311441764553) (lf 119311441764553)) (lf 66528306077785)) (node (node (lf 112711552868493) (lf 116558702215196) (lf 112711552868493) (lf 112711552868493)) (node (lf 516157) (lf 698134917183275016) (lf 516157) (lf 516157)) (node (lf 1144037465621446814) (lf 7969930269934786052116) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3547567)) (node (node (lf 99516339626131) (lf 139651399532616) (lf 99516339626131) (lf 99516339626131)) (node (lf 114912455614601) (lf 137998641709076) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032777) (lf 9076843033735778336848) (lf 8121032777) (lf 8121032777)) (lf 3359055)) (node (node (lf 417827) (lf 9371909845535072895004) (lf 417827) (lf 417827)) (node (lf 123159329734856) (lf 118757658394680) (lf 123159329734856) (lf 123159329734856)) (lf 16577880275) (lf 12080930868))) (node (node (node (lf 891795199122014343) (lf 9150341744470226436112) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 368681) (lf 9372062974519473537064) (lf 368681) (lf 368681)) (node (lf 104576584825608356753915930) (lf 8560181037701221892104) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905641238745)) (node (node (lf 9961593089371192508422) (lf 136350046027806) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8389107741) (lf 1130517864806744072) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1044925280483065892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077)) (node (node (lf 47832447049751) (lf 136353669906516) (lf 47832447049751) (lf 47832447049751)) (node (lf 5302231115) (lf 936833944711200790) (lf 5302231115) (lf 5302231115)) (lf 16040960235) (lf 3408225)) (node (node (lf 125906229436549) (lf 7895981169550786134046) (lf 125906229436549) (lf 125906229436549)) (node (lf 12544308438262711230484) (lf 1062958374113345606) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 134706483601589) (lf 774708756574732316)))) (node (node (node (node (lf 1138821) (lf 138546787237955) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 9150539910550412492830) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311441748119) (lf 1062968269717995608) (lf 119311441748119) (lf 119311441748119)) (lf 113038991888536552793096246)) (node (node (lf 900812294115631236) (lf 900799095546380304) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 99517816152213) (lf 9150593965840568942644) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820701) (lf 1062926485121597452) (lf 6241820701) (lf 6241820701)) (lf 14093884496544902398014)) (node (node (lf 9731956877) (lf 117659287601196) (lf 9731956877) (lf 9731956877)) (node (lf 98530627489893313900199942) (lf 891797947766325260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 9003056033251550101540) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 1269899) (lf 6346436651858344083484) (lf 1269899) (lf 1269899)) (node (lf 8707854109071898132620) (lf 1062939682415673380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135037413930598604) (lf 3277175))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (node (lf 15570641032) (lf 9371720700947792756776) (lf 15570641032) (lf 15570641032)) (node (lf 1777753) (lf 1130537662727225452) (lf 1777753) (lf 1777753)) (lf 9372063017957968363702)) (node (node (lf 42334217805837) (lf 9371954874934276915216) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418967) (lf 1135023662652096590) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523620447) (lf 9002749776382260445198) (lf 8523620447) (lf 8523620447)) (lf 3195139)) (node (node (lf 12013723795) (lf 116560447045686) (lf 12013723795) (lf 12013723795)) (node (lf 57729259986953) (lf 891797947900542990) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 7969930297422576746566) (lf 7986798663) (lf 7986798663)) (lf 3522875)) (node (node (lf 999886538786652302) (lf 9371846795140289593372) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 53331750412305) (lf 138004279394342) (lf 53331750412305) (lf 53331750412305)) (lf 909417) (lf 3408255))) (node (node (node (lf 1543626759) (lf 711647911196475408) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 963862685006020648) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709622493385) (lf 7969732104954111623176) (lf 123709622493385) (lf 123709622493385)) (lf 13872496543863466164312)) (node (node (lf 112711552966797) (lf 138548935098396) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466539) (lf 1130484879457419272) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 738672806019235862) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227913)) (node (node (lf 117108525670533) (lf 123158993305676) (lf 117108525670533) (lf 117108525670533)) (node (lf 14564335817) (lf 1130522263658627092) (lf 14564335817) (lf 14564335817)) (node (lf 128108608430249) (lf 9076861061328427384936) (lf 128108608430249) (lf 128108608430249)) (lf 3539285)) (node (node (lf 1351717) (lf 9372080982320913285148) (lf 1351717) (lf 1351717)) (node (lf 102158438002440724053245970) (lf 138004547862584) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2007157) (lf 13422362691))) (node (node (node (lf 9740205138888510980100) (lf 7527046280379342618640) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 9297978762848117375020) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 8560262102494514708488) (lf 1810587) (lf 1810587)) (lf 1040507)) (node (node (lf 10671497359) (lf 98967321215016) (lf 10671497359) (lf 10671497359)) (node (lf 581699) (lf 1130531058946473992) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1044925280483213348) (lf 1876131) (lf 1876131)) (lf 3375389)) (node (node (lf 118208171532435) (lf 136353804124246) (lf 118208171532435) (lf 118208171532435)) (node (lf 1679437) (lf 1071941933532561430) (lf 1679437) (lf 1679437)) (lf 16040943787) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 7527091324072197799966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16443449557) (lf 1098987171132375110) (lf 16443449557) (lf 16443449557)) (lf 136905641074869) (lf 1008898686447255592)))) (node (node (node (node (lf 1204359) (lf 1135043456478969976) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 9298122870339612098590) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311441649815) (lf 1130537661385048152) (lf 119311441649815) (lf 119311441649815)) (lf 140204444672183)) (node (node (lf 13624270987) (lf 9150503874056812068880) (lf 13624270987) (lf 13624270987)) (node (lf 99517749035156) (lf 7896125297933001785398) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101305045) (lf 9076861010750892507148) (lf 15101305045) (lf 15101305045)) (lf 17114783967)) (node (node (lf 14026940559) (lf 139649520484396) (lf 14026940559) (lf 14026940559)) (node (lf 127008023060679) (lf 1130522263121756172) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941733) (lf 127550328602662) (lf 1941733) (lf 1941733)) (lf 3309863)) (node (node (lf 10478164998020038606860) (lf 7822176177757792567324) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 61028197556239) (lf 1130537657895387172) (lf 61028197556239) (lf 61028197556239)) (lf 9298226494919463764140) (lf 3449251))) (node (node (node (lf 1122437) (lf 6346382602065745772560) (lf 1122437) (lf 1122437)) (node (lf 11611234443) (lf 7822239234749645635624) (lf 11611234443) (lf 11611234443)) (node (lf 66526963769431) (lf 1130538762775740532) (lf 66526963769431) (lf 66526963769431)) (lf 9372058511608756486326)) (node (node (lf 95117487743115) (lf 86871887822876) (lf 95117487743115) (lf 95117487743115)) (node (lf 16510279830) (lf 1135043453861691470) (lf 16510279830) (lf 16510279830)) (node (lf 6376054815) (lf 7969885230639977381902) (lf 6376054815) (lf 6376054815)) (lf 3285391)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (node (lf 57730333745161) (lf 1130531059349127182) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 8560262142076933308496) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 1843359) (lf 9298077833243826683932) (lf 1843359) (lf 1843359)) (node (lf 53331750395921) (lf 138004682096678) (lf 53331750395921) (lf 53331750395921)) (lf 860241) (lf 3539327))) (node (node (node (lf 4764917767) (lf 9297870661063897497616) (lf 4764917767) (lf 4764917767)) (node (lf 129753983303820) (lf 1144006672785195048) (lf 129753983303820) (lf 129753983303820)) (node (lf 1117015867454570708) (lf 972852292208607240) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 13872496542763149099064)) (node (node (lf 7527046286980976582794) (lf 98966650126366) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2056363) (lf 1130493675550572552) (lf 2056363) (lf 2056363)) (node (lf 15101321425) (lf 8560027923010472411158) (lf 15101321425) (lf 15101321425)) (lf 3195149)) (node (node (lf 954848892909928580) (lf 14227767374) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14564270217) (lf 1130538756333289492) (lf 14564270217) (lf 14564270217)) (lf 136904835670185) (lf 3211609)) (node (node (lf 88255274414891845003001860) (lf 756691604051656734) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16309215443) (lf 135250333057080) (lf 16309215443) (lf 16309215443)) (lf 68727597867061) (lf 14362001475))) (node (node (node (lf 9740205152083120300036) (lf 7379508356586416799760) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308936883) (lf 7896161321232462676012) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 9076770936559321677832) (lf 1826971) (lf 1826971)) (lf 2056427)) (node (node (lf 1187857) (lf 11274928168) (lf 1187857) (lf 1187857)) (node (lf 15369609417) (lf 1130534357481406472) (lf 15369609417) (lf 15369609417)) (node (lf 1990891) (lf 8707755005684329529380) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 118209782210711) (lf 138553498501216) (lf 118209782210711) (lf 118209782210711)) (node (lf 130306155323595) (lf 90170355662884) (lf 130306155323595) (lf 130306155323595)) (lf 7315693645) (lf 3178857)) (node (node (lf 88859811120682653817520134) (lf 9297978755151535980574) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443416725) (lf 972891879123910736) (lf 16443416725) (lf 16443416725)) (lf 134705544077493) (lf 819749701120606252)))) (node (node (node (node (lf 1335443) (lf 94567664025616) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 6641602578033813061672) (lf 7046897705) (lf 7046897705)) (node (lf 135804653068439) (lf 1130533264412213352) (lf 135804653068439) (lf 135804653068439)) (lf 140204310421719)) (node (node (lf 24740957888523) (lf 1008885487811280912) (lf 24740957888523) (lf 24740957888523)) (node (lf 134152566636692) (lf 1117002666804363336) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832803997) (lf 738668406764765198) (lf 14832803997) (lf 14832803997)) (lf 17114800353)) (node (node (lf 14026940553) (lf 117659824472116) (lf 14026940553) (lf 14026940553)) (node (lf 1035945575462789254) (lf 1130533258238197772) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1876133) (lf 972891874627551288) (lf 1876133) (lf 1876133)) (lf 3424565)) (node (node (lf 1302559) (lf 9371702679952213475356) (lf 1302559) (lf 1302559)) (node (lf 100949364644900102929465358) (lf 16844783654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449927759) (lf 3391869))) (node (node (node (lf 11074183301) (lf 7822122127965194256400) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 9297978760649094119464) (lf 1417261) (lf 1417261)) (node (lf 66526426865737) (lf 7969624018563054534664) (lf 66526426865737) (lf 66526426865737)) (lf 66528440393785)) (node (node (lf 112711552835723) (lf 100066027552796) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279119913) (lf 9298167936022699835476) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101321431) (lf 7674584206371291693076) (lf 15101321431) (lf 15101321431)) (lf 3416479)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (node (lf 15638012103) (lf 698140415546802196) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 9076770976141740277840) (lf 16577781959) (lf 16577781959)) (lf 3342663)) (node (node (lf 123155906789520) (lf 8265096193911231774748) (lf 123155906789520) (lf 123155906789520)) (node (lf 5436416017) (lf 108862053597240) (lf 5436416017) (lf 5436416017)) (lf 7986896979) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 7379454313390888255504) (lf 13355786375) (lf 13355786375)) (node (lf 1949866) (lf 9298122875837170237480) (lf 1949866) (lf 1949866)) (node (lf 761939) (lf 972852292208754696) (lf 761939) (lf 761939)) (lf 16712130777)) (node (node (lf 43432789811215) (lf 10603839518) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074909) (lf 137997836550152) (lf 4094074909) (lf 4094074909)) (node (lf 1843417) (lf 90163711885348) (lf 1843417) (lf 1843417)) (lf 3244303)) (node (node (lf 1237015) (lf 16912449614) (lf 1237015) (lf 1237015)) (node (lf 128107132035209) (lf 85222217941014) (lf 128107132035209) (lf 128107132035209)) (lf 9150634525732254580904) (lf 3490139)) (node (node (lf 99517145063557) (lf 9297915704756752678942) (lf 99517145063557) (lf 99517145063557)) (node (lf 64327403610133) (lf 972886381565771846) (lf 64327403610133) (lf 64327403610133)) (lf 112434528969722038816768052) (lf 16912449571))) (node (node (node (lf 110510650499205) (lf 9371756716550672252944) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929043885775664726162) (lf 9150593961442522431532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056395) (lf 7969633027961332547596) (lf 2056395) (lf 2056395)) (lf 14020088513050675216444)) (node (node (lf 44531361898505) (lf 138549740404776) (lf 44531361898505) (lf 44531361898505)) (node (lf 15369609349) (lf 698136016963354636) (lf 15369609349) (lf 15369609349)) (node (lf 1876069) (lf 8560226089090658467876) (lf 1876069) (lf 1876069)) (lf 3440927)) (node (node (lf 963870386419851410) (lf 139654889193596) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 130305886871693) (lf 891802896575283236) (lf 130305886871693) (lf 130305886871693)) (lf 68726792233005) (lf 3342697)) (node (node (lf 31338833174565) (lf 9150503881753393463326) (lf 31338833174565) (lf 31338833174565)) (node (lf 48934106488855) (lf 1062963871671484496) (lf 48934106488855) (lf 48934106488855)) (lf 9298262528114529304756) (lf 954857689941966892))))) (node (node (node (node (node (lf 155655) (lf 1135006073083625524) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 1116979577060179998) (lf 7046766631) (lf 7046766631)) (node (lf 65426780905495) (lf 1130538760359821392) (lf 65426780905495) (lf 65426780905495)) (lf 66528440148023)) (node (node (lf 7379454313395251101828) (lf 8264961079325340647440) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64324987297813) (lf 8265096207105371308084) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 7969732107153134878732) (lf 8389402717) (lf 8389402717)) (lf 1139548161054703836)) (node (node (lf 5435957257) (lf 112161729380396) (lf 5435957257) (lf 5435957257)) (node (lf 125358554316932) (lf 1130493675819008012) (lf 125358554316932) (lf 125358554316932)) (node (lf 7315693605) (lf 8560262117887677497380) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 1286299) (lf 7822131141761518780444) (lf 1286299) (lf 1286299)) (node (lf 15906611405) (lf 1130522264732368932) (lf 15906611405) (lf 15906611405)) (lf 139104127590573) (lf 3178869))) (node (node (node (lf 2483101701) (lf 9664315408) (lf 2483101701) (lf 2483101701)) (node (lf 15570641060) (lf 7895981175048344272936) (lf 15570641060) (lf 15570641060)) (node (lf 9076770979996205891734) (lf 1130538761970434152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204310192311)) (node (node (lf 42334217707533) (lf 9371900831738748370960) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258007) (lf 9150548943038434689100) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826911) (lf 8560027918612425900046) (lf 1826911) (lf 1826911)) (lf 2040033)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (node (lf 44535120453641) (lf 738675560569667598) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 1044953867785797688) (lf 7047274535) (lf 7047274535)) (lf 3277113)) (node (node (lf 10671546511) (lf 7822239228152575868956) (lf 10671546511) (lf 10671546511)) (node (lf 53331750412361) (lf 118757658394662) (lf 53331750412361) (lf 53331750412361)) (lf 7449976937) (lf 3539325))) (node (node (node (lf 1543577607) (lf 6346391609265000529936) (lf 1543577607) (lf 1543577607)) (node (lf 95119232770189) (lf 9298059825442386935848) (lf 95119232770189) (lf 95119232770189)) (node (lf 136903762043093) (lf 738665108229881864) (lf 136903762043093) (lf 136903762043093)) (lf 66528306077753)) (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (node (lf 516123) (lf 1130480481410842632) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 9003074038853966594068) (lf 1843297) (lf 1843297)) (lf 3383707)) (node (node (lf 117108525670547) (lf 13690847308) (lf 117108525670547) (lf 117108525670547)) (node (lf 128107668906183) (lf 85222083723284) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121032745) (lf 8781713142954398154832) (lf 8121032745) (lf 8121032745)) (lf 3457359)) (node (node (lf 1351843) (lf 9150593952646429409308) (lf 1351843) (lf 1351843)) (node (lf 123159329734800) (lf 138003205521464) (lf 123159329734800) (lf 123159329734800)) (lf 16577880243) (lf 12080144436))) (node (node (node (lf 1122313) (lf 9297915697060171284496) (lf 1122313) (lf 1122313)) (node (lf 368657) (lf 9372080988917983051816) (lf 368657) (lf 368657)) (node (lf 1827037) (lf 7969930263337716285448) (lf 1827037) (lf 1827037)) (lf 16712016089)) (node (node (lf 9961593097067841052678) (lf 138549069316126) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 4228309023) (lf 972862740790706184) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 891802890870915108) (lf 1892581) (lf 1892581)) (lf 3326229)) (node (node (lf 10256777031044682629126) (lf 138552693194836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15772262603) (lf 1130522263792844822) (lf 15772262603) (lf 15772262603)) (lf 15906726091) (lf 3440993)) (node (node (lf 6641602578041397330052) (lf 7896017198347805163550) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564368595) (lf 1130533262130511942) (lf 14564368595) (lf 14564368595)) (lf 139104933028053) (lf 774711505823563816)))) (node (node (node (node (lf 1204357) (lf 1117009266760155220) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 9371900839435329765406) (lf 3825541157) (lf 3825541157)) (node (lf 135804653084887) (lf 1130533263338471512) (lf 135804653084887) (lf 135804653084887)) (lf 140204444672243)) (node (node (lf 1006739467) (lf 9150485859658302554128) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 9298167918430513791028) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369933) (lf 7969930265536739541004) (lf 8389369933) (lf 8389369933)) (lf 14093884496544365527102)) (node (node (lf 114908697059469) (lf 123156845821996) (lf 114908697059469) (lf 114908697059469)) (node (lf 98531217785703672605851654) (lf 936833944040112140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908965) (lf 9076861023945032040484) (lf 1908965) (lf 1908965)) (lf 3211559)) (node (node (lf 1286173) (lf 6715371533333206204444) (lf 1286173) (lf 1286173)) (node (lf 61028331806791) (lf 1130533259848810532) (lf 61028331806791) (lf 61028331806791)) (lf 1135037413930598572) (lf 3342711))) (node (node (node (lf 9463472261) (lf 136349106503696) (lf 9463472261) (lf 9463472261)) (node (lf 127554691563656) (lf 6715425583125804515368) (lf 127554691563656) (lf 127554691563656)) (node (lf 53332287348821) (lf 1130537662861443182) (lf 53332287348821) (lf 53332287348821)) (lf 9372063017957968232630)) (node (node (lf 80999653353768227677749252) (lf 9298275985030361579536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282380438) (lf 1008923970718318670) (lf 12282380438) (lf 12282380438)) (node (lf 6510338079) (lf 9076536752677232869390) (lf 6510338079) (lf 6510338079)) (lf 3219847)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (node (lf 57730333810761) (lf 1130512367651176462) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 8560226107782356140102) (lf 7986798631) (lf 7986798631)) (lf 3350935)) (node (node (lf 1302685) (lf 7822338307344378200092) (lf 1302685) (lf 1302685)) (node (lf 5436465169) (lf 129752774836262) (lf 5436465169) (lf 5436465169)) (lf 909393) (lf 3441023))) (node (node (node (lf 2617368583) (lf 7822131135164449013776) (lf 2617368583) (lf 2617368583)) (node (lf 95119165653132) (lf 1008898681950814248) (lf 95119165653132) (lf 95119165653132)) (node (lf 136904298930389) (lf 8560027915313891016712) (lf 136904298930389) (lf 136904298930389)) (lf 13872496543863466164280)) (node (node (lf 6346382602072256233604) (lf 139648446742556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466523) (lf 698140414741495816) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 7305649325995941199894) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260681)) (node (node (lf 117110136348821) (lf 136353133035596) (lf 117110136348821) (lf 117110136348821)) (node (lf 15638077641) (lf 1130531059751780372) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 9076870070726705397868) (lf 136904835899593) (lf 136904835899593)) (lf 3359063)) (node (node (lf 29140078370853) (lf 6346436652957855711262) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430150867) (lf 138004682096696) (lf 14430150867) (lf 14430150867)) (lf 68727597867123) (lf 13690830915))) (node (node (node (lf 79791760605864921497911300) (lf 9297933711458680799248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 9371765739143089799212) (lf 3691421747) (lf 3691421747)) (node (lf 1827027) (lf 8707836055084459556872) (lf 1827027) (lf 1827027)) (lf 2072827)) (node (node (lf 10671480971) (lf 100066832859176) (lf 10671480971) (lf 10671480971)) (node (lf 614467) (lf 1062934733338279944) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 7674737337554715590692) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (node (lf 59928820162573) (lf 1130534358420930582) (lf 59928820162573) (lf 59928820162573)) (lf 9224444023324234301610) (lf 3539297)) (node (node (lf 10846928731713944436742) (lf 7822239229252087496734) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564368533) (lf 1130537660177088582) (lf 14564368533) (lf 14564368533)) (lf 139104664461525) (lf 1134999476013858856)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 9371909846634584522782) (lf 57728185999397) (lf 57728185999397)) (node (lf 135804116164807) (lf 1108004265991782488) (lf 135804116164807) (lf 135804116164807)) (lf 136905775440087)) (node (node (lf 7453250302387237781643) (lf 9298077826646756917264) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152566751396) (lf 1135007169977630774) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101305037) (lf 6051198666989325418510) (lf 15101305037) (lf 15101305037)) (lf 17114718431)) (node (node (lf 9731940489) (lf 100067638165556) (lf 9731940489) (lf 9731940489)) (node (lf 126458200129735) (lf 1044920335097200652) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906676901) (lf 972891874627551270) (lf 15906676901) (lf 15906676901)) (lf 3326247)) (node (node (lf 10537312397) (lf 7895963154052764991516) (lf 10537312397) (lf 10537312397)) (node (lf 61028197523471) (lf 1107975678689460260) (lf 61028197523471) (lf 61028197523471)) (lf 1135037413527748780) (lf 3187075))) (node (node (node (lf 10000375941) (lf 6641530507245635469328) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 7896026211044618059816) (lf 15772000427) (lf 15772000427)) (node (lf 66526426882121) (lf 5239505895649074839560) (lf 66526426882121) (lf 66526426882121)) (lf 2039929)) (node (node (lf 112709673787531) (lf 92369446043676) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772813353) (lf 1144050653250650190) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523604047) (lf 7969930266636251168782) (lf 8523604047) (lf 8523604047)) (lf 3293443)) (node (node (lf 29139004465171) (lf 139650191573046) (lf 29139004465171) (lf 29139004465171)) (node (lf 12101532535098593320968) (lf 1062934733740933134) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15638257863) (lf 8707836094666878156880) (lf 15638257863) (lf 15638257863)) (lf 3227975)) (node (node (lf 1286289) (lf 9371864809538799108124) (lf 1286289) (lf 1286289)) (node (lf 5436448785) (lf 134150821412902) (lf 5436448785) (lf 5436448785)) (lf 1657385143260479568) (lf 9664225296))) (node (node (node (lf 4765048839) (lf 9371657637358869921808) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 7896161319033439420456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1117015867454570696) (lf 1044909887320277000) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16712130805)) (node (node (lf 7527046286980775231620) (lf 100066161770526) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2056347) (lf 85221278269448) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 7969930271034297679894) (lf 1843423) (lf 1843423)) (lf 3244301)) (node (node (lf 954862087519248530) (lf 14362001486) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 15638012041) (lf 738675561106538518) (lf 15638012041) (lf 15638012041)) (lf 1117020816129425608) (lf 3277145)) (node (node (lf 99517413531813) (lf 7895963155152276619294) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430134419) (lf 138005219033144) (lf 14430134419) (lf 14430134419)) (lf 66528306044981) (lf 15033172003))) (node (node (node (lf 92918464454791) (lf 810727102998806544) (lf 92918464454791) (lf 92918464454791)) (node (lf 12282388627) (lf 9371900847131911159852) (lf 12282388627) (lf 12282388627)) (node (lf 1728715) (lf 9076861008551869251592) (lf 1728715) (lf 1728715)) (lf 2072701)) (node (node (lf 9346855575561) (lf 116559507521576) (lf 9346855575561) (lf 9346855575561)) (node (lf 13758963845) (lf 1098963530357309448) (lf 13758963845) (lf 13758963845)) (node (lf 1925283) (lf 8781541981979301953572) (lf 1925283) (lf 1925283)) (lf 3522845)) (node (node (lf 118209782145159) (lf 139653010145376) (lf 118209782145159) (lf 118209782145159)) (node (lf 114912724082829) (lf 137999715450916) (lf 114912724082829) (lf 114912724082829)) (lf 8389501005) (lf 3211625)) (node (node (lf 10847144912192639614982) (lf 9371765731446508404766) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9003002018649834406036) (lf 1130522267685158992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298276040563618513108) (lf 900814494413422636)))) (node (node (node (node (lf 729663413244969092) (lf 98965710602256) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7046766601) (lf 6715389554328785485864) (lf 7046766601) (lf 7046766601)) (node (lf 135804116066455) (lf 1071984265065775208) (lf 135804116066455) (lf 135804116066455)) (lf 140204310421687)) (node (node (lf 42333143932939) (lf 1116971880478785552) (lf 42333143932939) (lf 42333143932939)) (node (lf 1499191) (lf 9372062992111659581512) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 738668407972724750) (lf 16980353229) (lf 16980353229)) (lf 2089209)) (node (node (lf 936828446616682632) (lf 123157382692916) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 126458200121478) (lf 1071941932861472780) (lf 126458200121478) (lf 126458200121478)) (node (lf 1892455) (lf 1044949469739221048) (lf 1892455) (lf 1892455)) (lf 3522869)) (node (node (lf 10551960965571011592206) (lf 7379472334386467536924) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1712209) (lf 108862053597222) (lf 1712209) (lf 1712209)) (lf 8523735119) (lf 3416479))) (node (node (node (lf 1220741) (lf 8264843985735028801552) (lf 1220741) (lf 1220741)) (node (lf 3020201997) (lf 9371765736944066543656) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769417) (lf 7674485120582419595272) (lf 66526963769417) (lf 66526963769417)) (lf 66528440295513)) (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (node (lf 11511308765289750364200) (lf 9372081013107238862932) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 17114587351) (lf 8560027921910960783380) (lf 17114587351) (lf 17114587351)) (lf 3449251)) (node (node (lf 10182981059645553156114) (lf 123158724870216) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 13490512009) (lf 738675560972320788) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 8707908152260916215888) (lf 1908841) (lf 1908841)) (lf 3375433)) (node (node (lf 303139) (lf 9298113862040845713436) (lf 303139) (lf 303139)) (node (lf 6510223377) (lf 138001997414456) (lf 6510223377) (lf 6510223377)) (lf 16577896691) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 756683907470262288) (lf 10134610055) (lf 10134610055)) (node (lf 15973302414) (lf 9371909852132142661672) (lf 15973302414) (lf 15973302414)) (node (lf 778323) (lf 1044909887320424456) (lf 778323) (lf 778323)) (lf 136905775456473)) (node (node (lf 43432789794827) (lf 116558836432926) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107765) (lf 891797947497889800) (lf 8389107765) (lf 8389107765)) (node (lf 1843409) (lf 891802890870767652) (lf 1843409) (lf 1843409)) (lf 3457297)) (node (node (lf 30238650327059) (lf 17046683726) (lf 30238650327059) (lf 30238650327059)) (node (lf 128107668906121) (lf 137998776074262) (lf 128107668906121) (lf 128107668906121)) (lf 1117020816129196200) (lf 3539291)) (node (node (lf 125906229469349) (lf 9371702681051725103134) (lf 125906229469349) (lf 125906229469349)) (node (lf 12544308438262711230546) (lf 1130522267014070342) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 136905641320629) (lf 16912449603))) (node (node (node (lf 110512261111941) (lf 7379517363785671557136) (lf 110512261111941) (lf 110512261111941)) (node (lf 1482805) (lf 9298276000423524368428) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 7969669056758351577100) (lf 1663131) (lf 1663131)) (lf 14020088513050138345532)) (node (node (lf 5435957263) (lf 139649252048936) (lf 5435957263) (lf 5435957263)) (node (lf 125358554317000) (lf 698139315498287116) (lf 125358554317000) (lf 125358554317000)) (node (lf 7315726437) (lf 8707800041680603316260) (lf 7315726437) (lf 7315726437)) (lf 3473695)) (node (node (lf 963870385950048390) (lf 6198817663272125448220) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14832771277) (lf 1130512369127571492) (lf 14832771277) (lf 14832771277)) (lf 139104127639757) (lf 3285391)) (node (node (lf 22542605918217) (lf 9298077834343338311710) (lf 22542605918217) (lf 22542605918217)) (node (lf 65426915254295) (lf 1130533262801600592) (lf 65426915254295) (lf 65426915254295)) (lf 2023543) (lf 1116987276527599660))))))
set_option maxRecDepth 524288 in
private def p27565 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa40fa4e8d807e3a3274ac1c10a6207d2749c1c10a6207ca748c021004a32f41f78e8f8a1e3a361a983048da3070415081f51d1a1c32318c6370096190c32480731a0a340c36986d10a6a16fc39787610e7a1c5467082ed038214c40fa8311053e0fe43184e8983823a22746c7970d9201ca745ccef19c214c40e0804b00e63a2636887610e2a07ca743c197006e0362742c2ed0a5a0fec1884e838a7e089a71cc1c11c71392e1508647050a37b47254e81801614641f683049cff338473ec1c103e539e60cb8e789cf708ac4784e79801600541f781549cef137422b4e658ec21c52208c4ff0a911036208840d090110760128cbd024e39a40108b83170203d40cb815507d60fcc17980d10126120420e8e649ceb163c27a85f6861b0bb40ce87390d9e0c34038807301ba39a407a8e2b1945381e44f859f116110a619f8e06884f109c23784289ce70f3c2124e718a320fb47044e6f806e39b60cb8e2e9cd70aa47254e69804e008c642416785da0c440b38e450e71399e2968407062139960d48e349cc738ec025877b00e239863b086d09cbf016c0444e5d8a7a017418e4633805e042c3194def837e37ba725c1c11c95396e0e081f301c639663888e578f161b7272ac4150639394e007800b02f13946005817a9c9f070410481f31c9b38640384e4b8a4e014c0fa4e498382048c15081f51c8f05a43898e458efe1baa721c061063539060ee8151053938fe0c2866d095a0bac34687a9034138f61a781818a1e155a0bec181002a05f22cbc12702a5164e2cb84e90b2538ee29285489c731c340f94e378a3a07b2718c091019d350e2df85f89a47348c7188d431a6938d6093817a9c63348c68f4d438c92350a6cac72f0ef934ee28a8d9483a706fc015824503a5348e6918d3b0c8e3472691c64b0c8a348a3dac5bf1c611e560a782988c670244069462f8c5e13c4319472d8f6a0b2c398872c8e431e543904e338c0e180449b4e318a721a4c3164e2f81220342716c18d030e03423c4c3d10b951cd639a87990f1138ae04880f29c2b012c70a4e29854607d2713c01709f53896298830f85da0c3a711c2ed00ae0c42710c27105b1387e31e863b1a4d3876169824e9c3700fc0aa4e199abe1b22701c3271c0521e670c887b0ba621e270cc5d50bb2229270bc06f0e0b1c143cc86ca8e331e2c38c4e0f9abe1dd2701ce031c1e01ba70ac2ed061e384e0378e118e66383e3cb86c89bab00546ea4e0d86660c945704e0b8466096a42fc3ab077e217a5a9cbd305022d4a704c3551c0f00d41824e0589f619cc2e284809c070bb40e0870d0e6607d430383109c030d4c2ab479d8a66156235ec79d0d7a37fe3b284ca8f271e8432886bf8d7e1e4a33cc4870cf137f63cb87329bf70a8c5184df9837e074a33dc66b0cf537de02d80849beb20ac4108165103137ce29985569be319cc2e084809bdf0a04281802d03a937b615f870d0f2e1c9206cc12702a9035606a800d01b137ae2f785e109f537a633686010d15379e171857d0cfd056e20587510df9055e0ab800f02b50236046800b0115379601f83008d5f002435786ac9bc715ac1b54de1899a1a3c6efc6f50ec5377628782fe9bb7140c0e94dd9834e375e0bd8dd5803203ca6e9c27905b1374624c838c9b9f17b43344d458a6e0c72692c27105611d5e3ab8d1d1a3e18fc69247578eae34d43218d448eaf192c3208d3c8d6b1ad43ab84408337061c0cd4dcd824e05fa34cc6710d311c9e3bf87269b97071c020801e9b930f3c2404b3b867a36f238ec233049d001e00380010e391b8e3cc86e296732cec59c84809b8f370c3bb4dc58a3a0104181471d82821c742204dc38f321c126e0c41506820c626dfc3431b7b14dc18d4dbb82520b626d8c03d05260562373c1a71b611aee35d86e6812f063404b4db98efe1d5a6cdc09501e51be66cd86f89b6f14ec12e4db5851e146c2e185fc9b5336a437c4db38b32097a37fc6c10dfd1b1e36386f88cf319ac33c4db181e600640bc4daf8aca16926d6c12d02f136ae09381788e8b1d146d4c7ab0ec5369e0a68147003d3696119825e9b4706d40dc88b49b43367426646d78f161b5a6cfc7ab0e891b963bf86e48e3f16fc2fb471d8e3a1b8a362c6c50e3d1d3e3d5874e8e8f1bbc3b246c18d821d1a363c6c70ec613326cecd570ec9366e3d5879a8ea31afc3a8475591d206bc467471d8f321d52378c71d0f2a1bc26ccc189031a03ca6cbc5d505be19f26cac5650b1d364e38e87950f413646119825c9b1f14d42ab4561846616240ed82508abf157c27385609b1b13c427a85a49b17139c27485a49b131b0c3d24d87813236162b88d7c8f071b043c14d6d85c235b26c1c6f50f35360633684b70b3e1a2a6bcc2dd1af135fe0e481cb05b135f611982549af719bc2c586869ac719ac6b14d798cd6124c2ea867c8ddf1e7c3774d7783ae093a38dc79f0e3535d621883cb07c135ce1e5840a9ae30bec00f4d6f826a17341fb4d6d892615e433f4d6b84e235a611982d89acf060c24981929acb09bc1554d63892619f26b0c5190609357e3cb870c9abb03746a94d5b824e007a6acc3cf07ed355e3cf879c9aa719b46a94d558f561be26a9c4b9030a167c175868f03461ea63d987018eda1c0237ac7ab0f511b0e36186f489a30eac267c4ab0999116e268845b099d) (q (ReplayFast.packedGroup 6 0x164651805b19a2010c1768cfd19d2080c18687170e5e1cf416085330a6a34046828397080e0c4a1f3c08b19c2016c668800b19de021c1908cfd0a1e3b3418242c1811607cc6258ce100b6334467482a119de14c402c8ca300860bb467e8203061a1c5c397873d0f1e0f9c682840706260e5c68082c10a1a362c68186890b7618f430543e799fa0b042858cff0b5234043498d8a8583021c190855719f907ce0458043001633bc043832119fa2e0c5c0832b19f6143c7468303060a32f424c83e71da2147c299853519c2340468281c1040a0b040f98cd10e22017c3c58ca30dba03ec1cb80e5011e32141bd84d29bdb0a1431e87248117022c6778ded19f633f4674863719c2015c29882031c8e34141fd82a300ea1c5c397878f0c1a16ec7144e478cb633f26f6c08b0cce33f2392c209054637b403a46d98f2e1b62160c04b02460b02269c40d09a61202160c2a9080e391c74a408b99de022c6748ce119f633f410180571da214d46828643054601d438687970e4a0b02768c08719fa143c19085569d9b080c298805705420ff41868e490e1a32f43cb83f50e4a340c32482c08117022c6774e9180620222746c50f1d19022e67e850f011538060d3817a811738046258ce119d2080c29880570382021c1908cfd0116328c0f987110f161b7476685570a6634041cb80e5011e3a42045ce011896022c043832102220214006863a9d9f0444042408b99fa143c670805719d2080c668830d0e2e1cbc39e8e01189614c41768087064233f47678d05080e39241898cbd0116044465183971be63402767c0870642363c67e4ecd81f23a467458c849c03021c1908cfd00ce0894287855d0a6a38046824e8d87de3a32700ce0109ba1162394c7ab0e520b2a700cce907de0fb465e829d1a060a1431e89208c63143c7004087810e18c40308ca300ba312c03180431d213b2e29b83169d93154427d4e9199c233a41048cd105423a42375c5370dd53a460e080fb000238640f74631810e18c467e4e4d9c9a249e0e0820503e5223e2df862a90eb223c761463199de18c4670853119d2016c66882ed0086249c67d83fd10e9393e101830c924f016402d835f19c233a466882a11d76249a318cce919de312c7488cfb19c208241c48d050cb6010c6748c4b1d2233ec6708dd719a2002c009863101ea393c0128e69197a3a1c0cb83f501a2340c17986491281375e1fe8dd68c6333a46258e9119f633841048631044a23ea748cce9008633847488e4f8a62393a763c50b00e53b0e2948397061d375e17682090a623a94186c2a11d29021e67e830d18963b0c043408b80620212043c30d189633f40438cef19d2022c66880f519c2375c732c3570109375e2988057038203d4007802f190a03e465181a702f2375c14f8e650e75022e07a8ec706ae022a763c05505da03d40fc8ce10a620a8474a87170e5e1cf418883fd19f60d7c762c0350109021e1868c4b19fa021c761c53706960c6a760ce5901c93a9e03a85bb0c1a3a9c38b4e9b8c360ad2043c30d189633f404383571d353ab601880828d5b3ab464281110d5a328a74dccef19d233845188ce90cce33ec0fc8e9b0713015c1c44875854221d275fc61b084d021e67e830d010e312a356c2030d593a9675b8310911f039472b8736810f33a46778ea5010e3344447855f06be33ec75f8ce09ccb39940fb4ebf840623ec32486431a0634142868eb38a6a1562518c20311e1223e6708357190a208c0fc86ad0222328a356c53100ae0704176808f03e6396c3878717033a1e6439786ad0e7a0c441fc8e3502f632f409080290011021e6748cef05da057402a8eb319c214c4150808706be33ec1fe887586221cec3b0871504063a52043cce91462021c42e888f10fe00c415e88751d7b09c414a4a3199c233a4088820314623aee1578eb5859a096a129c23304a53ace02a8ce905da07e467081c10a620a840fa87170e5e1cf418883f907fa33ec1af8e769d5b00bc08b80829d4b0d5c08b88229d1700bc08b8084861b33f41868e8a9d430a840fa4e5580763ab21c4ce851d6e01d2186cea5061901d60e08074861b0e24186865b1a0a33a40808c8501f6328c07a804b1d663384750873a861b3a9418647538a6e0d1c72a463b834e03ca186c38900960c346828ce11d72334475a8021004a39a47488cbd19f6065c74283fb01b21ccc1ed83f50f2e340c3a9863b08813ad675a8ce09baf0bb418883f91bad3ae617682a91cce3a5475bce650e753ad61868d05009601c42968e889c731e5c71c4eb385da399c6688eb1834e38aa757c50b00760cf4756c38b060539b60808c85004a32f41c58e6c9d470dec24046eb8a1e3a8a186c30d07132cec677430d99c20e2467d8ce9061a14c420ec0491c9d0c36001830d083a3342186c53100920a841fe816902ce1bac3bf830c883b009465e8e69032e008420e80d912820fd43248d02871304046428b831702143c1a9803b06060c141c4837b07ce120420784d389a6115a736c03701ea03ec7368ca29d57012c7424ea98d06163a745cea51d153a9e397878e9d4b08146704e298cc2340a03ac52f1c5101ce2b28590800301cc00080749d470cf42ab4ea185461d8438a8e949d3f0fe414f817e9d3b16fc34185f69d1733f459d8e8a9d37196c6824e9984760b6274bc1c10a5e) (ReplayFast.packedGroup 6 0x3926142891a9c8f33446718e378a6238a66f38cfe9a1716d42d98d0a99eb094c67a824312091b6e6508cdf1976320c0e0804f0052023c07286db1cae1c440f78e7d053e138c0bf81210d5d38966f08e1f8a62379a701cd8b1be537be6c6862a9bd30e441c78caa99e3039472c8e7c924f249c67883251a0d379e39e86ad1cf9376e10e820319c9375e2da8cf29b2f199c3184d6d853e05f267ec6e50011249e197832319e514be2978e0282cf01540b347ab809e396a3cfc32d1cc51b4610486d08f33149c67e472580921c923cbc0571bad1b9e02f86e68c1b0ca4306478f808a18f23c2c049124d1dce02b8eb88ee30bb4733430d80ae0c323b6c6391c3d1dae0df8dda8ec319ac6f3475f896637a20c9c1830325068e0c281a28d0319ac34041d1837e07420eac1bf03a906560c181948323060c0c841a5830a06920d0c1850341067e0c2819e83ef07040fb41ef838207ba188c2ed062107c60e081f08d2319b4348468d8cda1a32345c66d0d151d763358d6c8eb719ac6cb467d8cd619f233fc66b0cfd1a3e336868e8e63195c3c747238e621c8a37bc7310ded1b8639886e08e571db4395472f8eda1daa35cc72f0d711b4e39786d28d6f1d8435b473b8ec21cea3a1c7850e851b7e3c286de8d671e7c35942cb8f3e0b2a3a0c79f0e811d263d587488dab1e6436a46ab8f2e1aaa272c77309c91d663b884e488cb1d7c23247498eb21192395c75d08c91ace3ad8464879b1d241e642cb8e560b2a004c6b300111ac635880088d571aac00446b78d6e002235cc6b9001137b634185131ce9378629880571b830e441874d7b80a23b0a6b1c0571d2934161958eaa9a07071c71b47898ce61e220e9c50703a533fe02b8e2499f7085c6f74cef80c63702099c18b0265172e33985ca83db071c0f641eb838e07aa0f4c1c703d115be33a856e84fb072c13e41e7838e079a0d6c18903591a1e337868699d30b946b143138a7a0c4a670c49f1af5334602880571939197e1c1830283eb0b341584087810e33bc0fa805719c1021e043833f0639021e18e805d0636197c0434c4b86920174399c53b06351c5e1a484131cb91c3628a8e5483eb021c0fa8de119f6192c67446ad8e5e1c5a305c20b189507d66778de119f61ab467081f5010e0ca42928ce904160e24682860b1c721dd2305c0870652149471d860d082213f46818cff07ea3a720facce1010e33bc6f08cfb065214941768ce9041607d466883fd1d4a312a0facce919de378467d80870652338410583891a0a0c74356852500b6049c0fa87970eea183430541f583820bb4386873303ea3a7c1884de18d5a0fbc18e8e090a2a33fc2d880868c5714e43154dd9806a0d5472f4d958e6e395c0734cbd897e1a62356ccef1b2a33ec6748cbd010e1494670820b0d5a33441fe8e488d5b0c740438cfb065233a4670803500b6376404180f50d59376674180869b2b32f4674831d010e39c46818285053a14fc670820b044e23b2680c91d0616246a67ec20b0c8201d470785489947016c0888dd88e971e7c3a546dd85da1b72642c1c103e9312e0e085271d4118ae349862a970703dc037478f8a263a723c6c03f003d1df60cb81528c1b14043228e3a863b312c18e877d010e0cd410f8ce10f1a1834386478d810e149c10f8e7e8f17009403846dd87fa0c42305c6571a050c763c5860b19f61b746258087043e33a418e8413082a341466882a51d3623ba18ec78b0c1633ec625878f197a0cec674878d1706018c18e478d8a7a341467080491bda1e325c1cce9010e087c6688ce11c961e325c0c53b06391e3e3058cfb06760fbc01f830509ce0c5a3c5c60b19f61b74625878b06421e3c2098d05010e087c47d86391a0613741f684588f1f33ec3c583211ced1e2e3058cfb0dba312c043821f067623c232fc53b0cbd1df60248ce08c7b149c493431f80c20c7a305ccfb0c16312c677863d0c6e021c196821f004a398c280878c8c7b33ec6258cef0c1618f4668804b010e0cb410f8cbd0cba34141f78e87190a39a4080806f0da61cbc3be878b0f1b198c681463d8096021c19682ed0c7a399c32e8d048c17182c674478b8a0218e471d460b98961b74043821f010e23ec32386411a06341428c83ed1d3a182a3bfc5650d2616923a9c56709011b76043853f045119966ca86d28cbf16b4680463d810e0cb410f87330c1b1e5c3648071000239b4305c5b119fd157670c806a89a71c5c272872f0ee5106e0318752882f03ec035431380c6107c18e408b89320fda043c08b19fa14dc043832106260f9e02e831a86273384674808b010e0c8467e8c4b0092082426983130016018c66882a1082e3414297866719f60ffc1f38e491a0632f428783f50609105e18980170016134c67e808b0a6e021c1908b831702143c18283030932157420b841b0c2212041b384fa8abb022c67e808706423b2a269c4d30a1e33f2269c08b19fa14dc0438321044a15721f3c209009214bc31e8ea68627022c04383211b7a33f2160c4ad1bc107ce21c8964811733a41608c4b01160f9c67d408b81160b046258ce100b633441508cef0a6207cc31b804319fa197c3328d051a06101c2dd860d0f1a1dfc3898e4e858307cc045804319de021c67e832b19f6197c3328e8d19d234146818cbd1bda33820f9ccef011607cc6258ce10a62))) (q (q (ReplayFast.packedGroup 6 0x320c6878033069604746a485b51a9a088c655c51103d132960888cb899070d2c6528c83039a0d2c6a5839f022e3254129823f195602044754cab992a08fc0e68253195535161c88ca8995735246558904995f045c64a4ca5823a35221a5c035069632946a6805b1cc9329601a805b010a0d446504c8383f6346a44dc5ad195d0d2e6418c95005e226c699805d194a35341a58084994b226c699805d190632540178ca5010933d61d08826997f0e0c6a4489b99b633d465c8c83192a352c18484271136346c1fe804d005e14c465f8d4d1a8a1cf43568e7d03f202326a2ccbb19f33524287865e997f14c419482071a89226e65f8cdb07fa32e41c880ff113533d66418c95005e01640418cdb1a9633e468d832119ea014c0fc8d6d87fa14c46a2cde7062133e66418c9500b200bc0424cbb87fa0c8c1884c83990632e465d8cf89a0300cc0424cf980b23b1267ac33f1a6533562d68d4e997732ec0828cbf86a2352265dccdb1a3634ac15082b51041320e65d80f919b6352c19f8d33084e320a65dc0f91a9632ec66d8e77190634ca65dc42700ba3b1239cc51d03d11ad635a873883cf00cc0f3460b9d8a182c02d8cda995f1ccc6a74cab865e0c8c6a68ca99a6601746de4ca78066020a384c05901091b963728708994b0d14650c5b51a911e2e024820d0f15327e3498dee993b14c402b838f1c51325e13f81568dbb015436e4c898ec6132a43ac4cb0d661d9239bc05110e907de0cb829c836708ec27d40e784060c32072c0e5010e06cc0738ca506be32fa073c0e5193a021c0d98cbb01ce328419085b50b6616bc6538ca9195633d432d8c9f195e080c1c440e7869632fa072c1b3010e03941ab8cd481cb06cc1ab81b3064234040438de10e7a1ab439b8e570a6201441c8830901fe326407280e703ee33e4103808f192e32240b28117105533e667c80e69a03021c0d9833f06ae375a67fcd8b0f3933e60ce8d6d03ed33d6299850b0ab133ce26381bc99cf0bcc0aa4cdf80b638d2667c0530c15332e3a486ec997706cc1ab81b303f20c840438c81194e339464c833f19e532660278e2499070ff44154c818b6a021a520c435105528c616682ae90ff0a941ff892e8db716fc32b862a8d3b052409943938a02191c2a441b38db606cc64083930d3a32745188c9e8d3b39d46508c9d0a62326402981f9193e0c3438a873b06220ff472743938db6021c6f4808703661b6c640869d011a39d41c98c811cea06cc04386db0d3a392c520469d83f21a741c88ccb127a0ff465d8e468d3b39d46678cdf10fe03fc64183938726045c34e4c83809a07e467382a103de1c4472b80e5011e045c6414c818db6320464e8ca7040e089c4784ccd990a3adc1884cad87de0c12640c6db0366021c73b8cad199a0e4464088f0999b325c04680f51482320466a893d009a35146f08d950e7a059435681f6995b39dc36d81b3010e392407f8c97009a07e44468117195a24f46668cd58b6a3392666ccd102ca3652656ccf319be320c293808f19e11eae04787aa992f333c1c88cd48db7333404386db19ea39d47468c971ce232b46508c9f053a0a146804cf599f2329c02e8b810b5632aa358c6b101c9334e01a850f060533366668cbb0db5333673b81b3010e33d467f808d19a6376c72c80f51a8a013408b8ccc99eb39dc0438cd3036639640fc8cf4999b33340478e3699eb013472e808f19ea333272ecd4501fe38de1d48cf09a8b149c2988cf299a7337c1928ce4999b32241928c828db7021c66686db194a39d41918ca0999b021c0d98ccd19a639740268e6701fe351408b8e6d011e38dc191839119c63b041864e37811e03fc0268cdf054207bc3888e57075203926a2c0ff19a6397471b83231a8a338a71bccdf1a8b0a8475d8820999b00d402e8d45044e022243fcce7199e337c15080ff1d7621fa665c051199a332c1018e3699ab332c0278ccf19aa081c71b4e9584e604ca743c5350cb2223a741cddb19da081c66e46b19cae1ac273fc303060214641fb4cf7811e1aba1c9c393072233da6b0c3f51ac139de02e83189ceb01746a24e6d99060c8c6434e679cba392c191820319c5398e26181ac9cbb339c1918cea99a7334c1918cce9cb70da404b4b7f96fa2dfc2404e5999aa0c946674e558d6e1c520d9c0350365393e65d8ca49c97337c1018ce69c930e446eb4d9580a236546f04c8199e6081c66f41b380b6021c0d983190112016c0fc8cdd193e339c07f8531009e0e446404de9872224e2640ce7d0e22395c072808f010a045c6404d0d886a24f2685c04f0a4e39f267fcced064a339a67ccca7064a328267ac70d1a151b6e652832f194d06ce04381b319761b6a668ccff1d6e358a65dc4dd0cce115a36dc0870366016c18c8085011203d408b81f919a21b6c49c83911bd2329464e8533071232bc2d98ca90cb6142c2ab46db8632328436d839319ee1a762998cbb0a1615942d2855707561a7449f4cd1810e33d41918cd1194a321c6718391011e14c46784cf5810e0ea436dcca11906023c66f804f0db603940938e5702fe1c4414f81ee836706cc02d83191272375c1c88cbf8b6a329a65dccf5190506ce02d8319010a06cc1d48cba8367249c71a81b307de114a65dc05b0632249c65d8325197e39c414e8e491a1932ee02d8319124e32ec738829d19f2) (ReplayFast.packedGroup 6 0x32e419a80fb06030c0473a43eb819a055a180cd1b005a31dc65c86c91abe0c043c78d4c86031b3c6dc86c91bfa075464a855d007e346c65c8ca90a66143c6a78d491c4a3784699833d060a0f6c18b83f9088218dc6f941d58aba00fc68d8cb9005a31dc1f58d4d041a149c6ec8d611aa214040ea8d4b066a19145c186650a9107561f58d4d0aba00fc6ec8d611aa2140468d8527005a31dc1068cb901ee023c1f78305060214741b68d0f03aa1c3c3c241d5805a31dc01186d51b8602c40ea818f192d37661908d1b005a31dc65c83eb1a9a149c1068dc19706376436443eb997200b463b80f70046157468d80451d1a352c1f58d330a620cac752834f1a9213646e04ea58aba3a346a5802d18ee0fac699832b1a3614c42878ca90a6632e4022855b03f20fce7448b8287d7143c2ae8e8d195214cc01f833d060a0fac1f984711b7a0c5c031842487e71574287803f067a0c141f98ca5195214cc65c802d18ee03dc0118099008a0e342ad81f900d61b246af8ea71a55157668d802d18ee32e40228cc9004a34ac104855d01ea01ac67d8cdb1d5614c42938d331d4a3532755ccb9005a31dc0228d1b1992009469582091d71191e01c81e88abb33240168c771a56346c1048025197201142ae8d4901fa01ac3648d5f1cfa32e40168c77008a346c66480251a5608242ae8d4901fa01ac67d8cdb0a62149c6998d4d0836352c198864699f71b246af82a103dd191e3238d4d005a31dc66480251a3634ac1048cb9008a15746a480fd00d61b246fe8de11a660cf44114647805a31dc66480251a3634ac1048cb9008a15746a480fd00d61b3c39386c91bfa1b2c6e18eab066633ec6f08d0f1a6614740208d0304fe0b0c323864b1aa2352c1f6833b06093aae755823d199200b463b8d2b1a3608240128cb9008a03f403586cd1d831c641354eb98aba352407e8e8900d53ac614081d09d5715746a44ea79a3600b463b820919720114753455d999200b463b8d2b1a3608240128cb9008a03ec2ae806b1a9a1b246af8ea79cfa07bc29882a11a66336c1a18cf89c9f1474727455d9a3600b463b820d004a32e402280fb0aba342a752c06316753a862e1827c9b8300b463b804506420cf46e08d329a8b35143854e9f807a146c14981ea9137226c2da8e9d86723522656c33b195939d6016800118ed39b62818e369ccf147402083069bc7024c6f14e6586423976287855a9cb313d427485fa9707008c0228b829caf04040004e4f80820c121b9c37309011b9637281d49c9704347584e49805a041c63b4cd58672197a654cca919aa3532654c02d18ee32a408381011a92353c64a4e4780be18ea6a7c50f069e197a654c60b1a9e00b463b8ca91a66012c72388ef1c921b246af8de91a3539260168c77192a008c0354e479a9e32a46998529005a31dc025860b0a1e346c64e8e7d1a921c541a78e610cbe01bc0118c949c8700fc6b0465f8076197a31dc1150c7538960168c7706623a346a54de98a5639f2654cd4f1bd232a47124df7832e04347184de9997200b463b80fb0c16353c6fb8c951bd2008401380251a1e33242888e8d1a96390c364800106420cc432f8d489c8700b463b8d5f1a3614ac3c24cf1850633c2714c50d0cc2155a712c5af1a9137de0168c77004637a60168c7701f601143058d4f00d6346c364852b1bb3357c3c24d459cc201aa67cc0631b7932a629b8ca899e314240ea456f86ce15ba372c6e5028123be01d88ee995f3a240374ca98686390a652c33d0605312e26c830e91df00b463b8321064e33e2305c02d18ee081468d44d99c2201b21a5c11d011900b60168d2a809f0444046402d869613641af804f0c1600b466d80351bed00b60ae802d1a9223bc64a8105009e13641118d0f04a6346c15a823f054221a2477c04f069613641af802f1a36182c1118df719b60ad41508e711d1a3544664829d050a245a305c60b0696376468d82b519b6148615088ee809f346c65280f50c1600b46a4834b09b20d7c2908d45009e33c40478cae8c17080c68d402d9896353c3058d1b04060d2c26c835f0a4200b431b855f079203d408c811300ee325465c8dbf011e013c699839719e1312e3058d1b04060d2c26c835f0a4200b431b85330abe0f242ab82230232044c27e8d0f192a32e471b804f1c51182e26d834a89b335346f48d4d069616d46a484d906b60f22290c34b0c16353429085251a9e312c699460b9a360d2c1af8ca8805b0d2c68d860b1a9a0d7c0168ca98a6232a2016ce25005938de015823f1bf138961a58e371a1e14247124e378c16353468d82030696088c7238cdb056a0a84724402d8c16353468d8203069638dc66d82b5054232143878dc3005a343c1118e498cce28ea016c60b1a9a346c101834b1ce23a346a88cc9050a00b271bc60b1a9a346c101834b083634cc02b8e7d0e1e370c71b4e4786be00cc1118e5e9c6f182c6a68d1b04060d2c7388e8d1bb235446648223050a343c016c02d03a938a671c8702990b014c1508c848c170d2c3058d3300ba0d2444d460b86960d5430583251a920474641c4d90791182e1a58e711aa214041aa8d1b00ae149c10185490eea357c641860a9c4b39c46a84de9823a32826f3c51b03d5376e13882b29baf00cc0444c839a1632921a5cc83022e0d2a641cd7d19053656299855a9907)) (q (ReplayFast.packedGroup 6 0x288c1e18e5c9e2b0b4c12e4f0f808200d45694ed5895e3b52782c36f120d3bf60c5818d1b951fe63fc8efd16351fe611f8243171915d6782818b031a15d412082430ff22c12785c5b3161d3c0e169825a8f1f1e3c6cc4eff9c3201ba3fcc1c7003d15d678282d304aa11fc0c5818708da06346e5801f09e61fec3f28f0b1e1e0e343fc8f130fce3c0c2ba80810f720e940528b0e8aeb0c840c387e50aea0e8c5878ae3010e2f640558efe9e273c341ab8f119e2207ec1088ad69e232dd41028ad29e1f0d3c1a882290fce3c367868213040e2dd2786cb8903f62eaa785c18d0316007c276847f08da0c0c1c682d304b63c2608a8d989e0b0b4c12a818b031a2c6c5d7801f038e13b42798b8d047e07ec3f38f0317ca1fec7828f010e1e370c7368e37183614242ab866118553c160e38b1b05a6095423f846d1e0a1fe41c6834f1e0f0d441144f05830e1f940e380a50f720204114834f07462ff2781c31b067e0cf41144f018a62015c73e4eff8096226a77ec24116091dee3bd8e611df706340c48001012203d40798afc8d6b0fec35a8e849df302b40ca4ef78982186c0ba84249deb19d42b584809de7072412d4ef182da05cc00f4eef895a19b40c184890d653bb6213842b079e1162765c2931d953bae11c825e9dd312141b84ee78bc617c427d4ee5895a32546ef84ca9dc713c427385fa9dc312247684c9585d2325276fc4891da23b763a384ca9db70eb42558ed989123b4476bc74709991dbe06e83ad034636a422d46e18dc21dba064c0c903353b560d18ed39b52132a768c2e101460652766cde309013b2e28d81ec8ec312146a587609d8707d412e440b8c02102a75cc4870eb53aae1eb81328d1f0bac25d868e9d4f145c0f44d51826a3542752c12902b13a76247867e8e5b19b4301826f0e5a1a3273ac5c707d51e4e3c98ce89b67036c6d94d939b260a22732c69305613926241843b099138f609a83e0992b12b464a4e398dea3282712c48f0ec10dc61b2837088170f2c218840a9bcb15c43434dd989663762650c4b71bc931de16f85db0cf902fe25a82eb0c0231dc66440b5817e02d23a6c4b905d6379205ac0b5003d1c86238838c8d8b1b143a646fd89763282155c3f708ee0e320d2c2e7096a059430381a505561c8437e4e178dea1a3a708c0eb04b5380637b874c9bcb167c3474dd98c021a326d8c24f1b57145c0f54d6183ae0a5a6adc3cf084535462e682989a9b0d941ce4d4b8f4a1cbc2644d49886a116a699c2eb0d1a34ae3d481a29a371eb4687cd570eb5336e1668250999b122c2e9867c9993174c6744cbf9b0619f265cc72b0f6532a6304868c99430ba464ac6030d1931de6c1868c91df03b412f46f38e861bca3c2c7a10d7e19522aec36b0901105e3d1874306e10ace0ae85ff05650afe031831883ab0124195853100e238441884091808a105a016cca903aa15743328d33057e14cc0168c7701220cac1938d4b1a9210763338e3c812334ac0168c77195207542ae86651a66346c298841d195207542ae86651a660afc0168c770042009c01280231a1e332464a8d2b038e3a3404888ef1a36352c3cb8cdb0c17017c6ad455d8f0a0afc1a78d490642182c016855d18ed1e1615f833d1a661e14364489b9c6e040470b46ad867a199215fc02d18ee353415f80430096226c69942bf9a9a0afc69981d500c2226a2aece4900010fae094827c857f00b463b8d4d065a149415f83110e7a1ab465042bf83aa00b463b855d0046325404882bf1a1e14740128cc9004235341968525038e182c65c801f024e336c1fe8d4b07de0c14733834d1a92041c1f582931cea34ac6a88e610ef60e4a1f5c3eb03d932e60168c770aba00946648d4d065a149415f8d0f0c16075400a805f1a36336c31e83fd1abe352c3ba83ef1b6235441c98d2a8abb35340168c77065a15743648d5f194318f468d4c9780be38022aec60b005a01c463b4301804e040470b8e6c857f00b40e68229060200b463b8ca903aa346c024860b057e343c0138c9700de1b246af855d0cca18f419e8d4c992f32a40ea855d0cca392474e478f81ea32ba389c50d0e2515766998301005a31dc15f8d0f004e15723c2cd1b0a6200b463b80490c1638e2389c5330cc21562180c1d5195200b463b83210cca34cc19683011a9919960308732860332a42998e64857f32a40168c77057e0c0419087331a660cb46a685330a22156a180c2bf060234cc6548733067a226c6a64301805a31dc1808cc9004a157668d8531083a34aa180c2bf1a360c040938531005a31dc024860b03aa069c7008dab07f20a7c66645218a3a01040f542bf857e353465081d51a3601846998531005a31dc024860b00be336c15f8d4d065a148438a8e7c8a43182c0168c771cc21cec03886dd0046352c64a830d8a3a0d3432f43019a36336c3058d2b056a148215fcca903aa346c0308d3300be336c005860b0a2207ac13f8d2b061a0a843898727057e18dc3ce41d58aba346c0168c77197201140ea8c950c160c046a58e8d07de35343328d0f004e1b3c3c2806f06420ccc65f8de48f0b00b407d8c768d9f1b246af878e8ccb346c2ae803f0c160c046a583ef03aa325465c851d1cce32b418283831a660c8464c8d488603075464a855d197200b463b86651a9a353c6a480fd1c4a0c02332c02d18ee) (ReplayFast.packedGroup 6 0x1b545a5813d00021c140e846d58422008c025889b00de13843658dc303a21e3c09e8b4289b3008c209877b045211fc23a846d08f63bf45bf804b09b21b52036c0230452062c0c6823f00da1b246fe8dcb0dab11fc23a846d08f62dfc0258f1116ea3784298878f164d01b6114806d00962c8a036c02308261dec03646ad8316063458b86ad047e1b52356cb1715d62fe45f0877b0316063435686d59b962e22356cb2900960c9c011821100de226c36584e10daa1ab4599878f17552ca602583270046062c0c68dcb1712084444d84e1074638523bbc5af15e51cce0378e191bd108a659d830908260014169818b031a2c5c5758bf91756008c0808205009216bc60f8dcb049e2e24114823f10b2047c534889b09c21e3a209c41305a61cca39bcb0917662e7c39b8b288e673c2412f470b830e06240de47078a523852209c0af082601ca2cac02700462c12281c03d1d95104e169818b031a372c127431b8096384c682429b8a661692015c5330635001605782d30316063478a80051b96093c0394005815e3c542b2800506420b4c0c582cf08f6063428a8dcb049e0a6c5628ad315c608fc01582131cda0c9419781050e0e2b7c57386d70a7619945c08ac9023e104c35687b906da13ec17f85950bc2172a14dc18d031600146e58f150642087c199832d161e39a40438bd91cda19943858b311cc20242035c6cb00d500160c5818d1b960012023c5ad17d1001602380af05a6093c2d68005163e01ce28a8072800b16b40238503043e001429f829b172e012c1808b85069a39ea14dc21f08fe11d4236847b0e660a6c3bb8b910602011408a8b388e671ccc5c24047808e16d45874047831606346e585030ef6087c0028bb7172e320473687330e1639840234bb78046087c292804b1c2a0c040438391164e1e3c5ba4b97843e11fc23a846d08f62dfc1808b2380922e7a399c21f060201245d34047804601bc02480470e662d623bdc10702022c3a3bbcd9905a6097a39bc08f01f20e5c39b47318a721dfa281c0af05a6062c0c68dcb049e16b457985650a2a16441c080b38b6a2b8a002c0af05a6062c0c68005158a14546e5824f15a6084c73685ad1b862bcc3bb8565016619147548af6816706340c58dcb15a6084c2818e3b0b6a2b7c5ee8ae2800b1cc410f80af05a6062c0c68dcb049e001458280270ef602ca2cbc03f0b2d02ce0c6818b1b962c1428185ad1c7616d458f8b0d17ba2c3a002c515043e2c8c0598004964706340c58dcb0a2a16b42da8b91010e01ce1c080728167140c7368dc70ff100160808023043e08fc73683010b5a1c1c38580050096012436b8e6101660db42c88c310aca2fa2398c21f015e0b4c0c5818d0c8a18fc6e5824f172e1cc45918b93060201245db4b97843e2c945cb830100922ee2398c7310d0614540c5818d0b1e164c27b8d709caf2ecc29c8bb89863395c29d853d1861395e5dc877f1cad3ac60c58187007a055272bce57163d397608e8e3789be06f26cbc11d0109351628a841c8ff3148c31f85488e67062c0c4841502f518ee0f0824e8aeb14541a6841d87020c0a18dc6670aad04e61518a2e815f15d4057813885370d043994139963600840208035007e1fe45c68aef16a20844080813900d601245d741d3808e01aa09cc2110d96370c7588bca815f15d401a80af0aea3c5418d863b027200fc14d836d08da11ec6ee8e5d07ed04e618d8575083a074c12180211e1e04e438386d70d5a3c2456446ad811e03e4059463b8aea0c6c20e81d3069e0a6e2d88aea83a7090c1698255037f11fc23681be815f0b4c12a857506361074121847f08da00d405781bf871a3c1457140af85a609542ba8f15063600d420e824300423c3c0e681bf007e04e41a6873315be0bb40e98f091592023c07c80ae83a706340288055159218ec5674139839a3c440e940af95960b3c38187070d561b5c0578139026e242c48083ed0535141e0c38189023a136e26d81bc883b00d4562431b9e2a15d401086ad083a2c3429d8507162e13fc10f8efd1b2e1c2c18d8e6106423bea283c6ad083a2c346df8f0a883b1ab478a85751a8a2bf42d88b170a6638dc283832706562c3c20e8b128a0f008407d804b00de1b2c6e18efd160a141c6cb4e37840a2c226a2c0211e122c3c1938d449b2f1fe46fc8b049a8b012c5848205144714c43c746ad9e2a15d43568a231b2e012c08080210b6201045c482111a8a074a6cbcbdd0b622f825eec53b06720c6a534c321066619945f04a238d5a16cc2d88bf88d5b040478a85750042288c28382111c6e1c2c7308a6917ba08442838e370e16398438386d70202090c01086ad064201ac002804501660dbc78b46ad8422141c71b870b1cc21c1c36b81010486226c5c1800501660dbc59886ad17b129a65118f150aea36fc78c82110a0e38dc3858e610a6604040108a6917bb012c0354a6984860b4c12a8d9717da073423682cf08f62f7401f829b16960fdc14383dd14d13c6610885071c6e1c2c73087070dae040412180211e3202cc002806a97eb2fd45ec833117b92fd6193832b17e93c66108850700420dbc72e8321069e0cf444d804b17b13c5e598866517b139762998e289447062c0c68a231b96019c1124a238202090c0338f1505a6095477e8f1110b21c4c299846d0d0e28ac2d98577010e)))) (q (q (q (ReplayFast.packedGroup 6 0xccc5ec8073008d1b96196832b0aea302236cc3391a890c0618080048daf2eac2d68bb28d9b0ce41354595864209aa284cda10cfd09ae1c08dc481c701c407181f90a12138c13580e689c700e4271450981c63c42283c71915d62b5c1058ada89c7145c12681e887e70e1471640e381c60d2e005802f0009038e07181f90b2a3c4c04440fd80b2096a071c1f90a2e07a412686ac815f190c35a407181fa2ff40388b1b02361b62038c0fd17fa02bc1a88aef069e306c10f80fd17fa02bc1a88aef00460ce45f2804b069e306c292832100e23a245d740af81fa2ff4057800b01c62ebc3c68b3700c2016402f8be515de2dac196832b183630346a7850f1d1a3a0458d830516a230ac1a5802307b6048c5c681ff0a120a1c372434b9d1a353c16982cf04aa0a6468140e38a0e2bbc05780fd17fa038c59b811500c21b6458d802309c5038e5d7850715de0d2c057804301fa2ff40718b6b00c62f9429886cd0db20fcc58d46cd81fa2ff408d8dc11635038e5d7850715de0d2c057804301fa2ff436680f502362c6c01180e28d9b141c577834b015e010c07e8bfd0db22c6c01180f701c72e0c04780e28a0f0d2c057804301fa2ff402e805b0a0e2ebc5f28b6b1ada30321a5c0fd17fa07e4366834b15dd1b3610f8c1b015e002c07e8bfd1a9e07e41698255042232ac5c644e3975e2bbc5f28205008614c47264091840a0a840488e1903dd02c605886d70d9902be05780fd17fa046c27146d980760e0c71644e381fa2ff41c1810385a6061c0c680d101aa00e412840fd9e0603f40818b1b05a60944086841b830e063401d80ce81fb062c0c68dcb05a6096c02c8aef175e0c045f28531008603f408382051d120002180c0611e0503f65d78103163600e41908efd0086138c577832706660cc420d8be5183630345b580611d1a3a0459b8b5101fa009418081f903a633ec5e543018a220b3c18044e39dfa0c840818b1b00720b3c02e8be5064a0c8c60d8c0d044614447468e8106030a640f541bf821a38b2081cbaf10d62bbc081804906021e3459b839f031606346e5806100be06fa180c86b15de2e342718c1b066608645d780490601138e5d78b8d0db221ac57781ff09c51b664358aef01321b62271c86b15de0124287802302060e7c23f846d01320e3403786c91abe267c2718302933f0cf47498be490d71e3459b809910d51b661cf847f08da0e34193833317ca306c2878ca509c7002c05740e381c61b2220dc32706660cc45f28c1b08363032071c1c10db2357c73e81ef01c6138c0af86aa913712ec0d1486b80b202ba3fec32714d11fee65587188fef30046f48ba283ab2fa45b68bb303aa30423bdc49305ca19fa3bbc1650c122dc238cc205043e2eaa388c6f70f4e19fa135c20504362e6a0dfcbaf16d62f945e58bfd0a620c9c36840e7800a1e345648ad700be2b3c56d82a1158a039c577824305a6095416782af0daa21a408a8ac515de090c0df40e785a6097456b80e704062b6a073c26b000a1e3456486d50a66142c02f8acf15ae0b3c56d82af054203ac42d82250e3208f402f8acf00c22b7c56b8adb01ce3b043884719802e159427d800b059e11ec2c7877703d909ae002878d0daa2b145648aeb045a2b5c103804300c22b7c2988e7d0e221c642d88aef00161dec13547e599fa05023dcc38104a91e5e0598aea8ef708f43bd478d81b63c0a3bdc23f1d4e2b4a3bbcee70efe172a36ac6ad0daa03e407d8ac48dab1ab407a80050daa2b1457e877b00c2017c5868b0916062c2c26d8b1306561e5a26dc1870312136a0eac3fd03a91b5635680f5030e062408281011c6e2b8a356c0050b2b0164781455b830e062471b441d8a2a00d41a8841c8a5b16b458f44d9847e021a209cb751e1a342c5c44005845200141d8c2d300d908a66cc8f0280db044412d400585a60974209806d15c6062c0c680050422372c0434005800a104c114806d15c62f6402584d905a6096c5118ba2800b104c114806d15c6001435680af064200ac5fa41d1840a14c470a406d80da074426c83a3076113660c5818d1b9616521d8c1d104520ec4586832708261dec05784d90a3e14a42968b1f0efe2c9226cc04b18950ec60e8802308261dec036836d000a08a435680af05a6062c0c68dcb049e3b1c2d783b117222fa4108804b1c2a138444d41d180da0db4002841304521ab405782d3031606346e5824f1d8e1dda036c18b031a01b40e88dcb15a5074616981cd049e01b4562823f015e001420982290d5a142c0c5818709b22b2c2ad85331d8e00fc67381d08ab72b7c0c5818d15e60e3c3fd878c89b31ddc16981cd049e2b1411f80af000a104c11486ad0a16062c0c685650a663b1c2c781d105e60d4c17b8ae7003e1ff41ee868315ed0746112855a8057142c015406d815e001420982290d5a142c0368321064e2fd42d7802b17d101b6209877b0452062c0c6806d161a074410884d883a3062c0c681d109b3372c58241d18096009c03786c91bfa2c246f085310f1e2bf2036c06d09b20b4c0e6824f120e0b4c0e6824f08261dec057800504521ab4285818b030e06340e8801f09ee1ee43f287f7023e0bcc3fe858f10d6055436a486b8422008c5cf80490d06226c2848bec83a30b4c0e6824f0422008c209877b0452061c01f82f705f621ac4cf8a71023e) (ReplayFast.packedGroup 6 0x19b41604549893a1522031c53100c51dbe255876e86370cac18d45238bda148a0eac4a903a900ae280802a8ed70e8477441d3804a074a39cc4bb1a651cde19a878a8e6710fc68643cd85e20f32306c2e10c19138625d84e087fb0ba41fe40e385ca038a38cc48b18ed1c1e01f8cac8e0b081c68546e580aa1dc236bc0410e711b3e1ab8cd28d97010468146ad8e9a377c268468d82ba109231ec5a31b21183e24283b3099918362488ef88b2b3714386824e8a93138c28b81eb0a5b05340cd452384e21e52270c2eb0d19136e17284930dde355c0c98d5119d10ff62598ca887e712ec6aa86f503420a9434640b3892202ca1d8c4a90912132a1c3cb15162612020adc15b03410de604780290fc90d2e257866d099a0b043b185991aaa369406d81a28683132c18ecddf0d1907562178d72837f0b340eb8250821f075c66d8d6081c7124c0ca40b3814a0652048c379070e1202039c10d1cdd01c602d8dcc80c71b7475b8c84808b062c0c680728087159429d85a48057148c31c854880430e042c64001800200ac03180e700e200847578ade804300ac000804515c6010c564802115ce038c1918c9915ad018e01580010f2e0116000802b00e2039c01d80448087000401580e700e2018c0058043021e0fca021c0010056018c0308adf00422b9c02f8acf15ae14c402180e315c6387c65d4063800200ac07381891c560004015810d01cd00ae1d8834b00e200ac0318004805700ac1a580e300e201e440d86d500c70e2c716402b80c61ab2010c021005601741a4809080df03142c64021805600040108341068e1e5a015c00100de039c015811b09b500ae0378001016600ac0008aeb00df01bc16980fd01233a2c002406f86aa0c8400080e300e2039c56f834d15c600ec1c58ad71c5a32640868ac880570d4c015807080430004038870d01cd0006038802109c200040378091064200ae0158f14812314b45fa406f85a601bc180800480df000419080638e1a01c2000c07100421384296800109c201c41c581bf1e050006000800500de010c5ec8b0f00c601840118ba316ca2cc40488bc080df0014169806f03aa0c06030825a83ab0014000802100e218340ea406f800a010c36a80010042038c038833d161a008c03786c91abe07542998f0300be2e7c5b0877f1d2e2fc20eac5af17d10006270802101c601c402581d50046009429683010daa2bfc5878e8d162600043648dfd1d0a2c9429a85af0efe2c7a180c071004213840ea852d004e038c1808087071638b4086859519322dd2180c07109c2061c0c6830083ab3c540ea80710042142c2b2831d0716163218ec1d505a6096c03884e1021a061c0c680d10b16033a0eac00500e200840ea8f0300be14cc2b2804b01c61b5403786c91bfa357c2d28e9316b21dc43498bb883ab0c74071802105a6097c02586d500de1b246fe8d5f000a017c307863d062207541c78de917462d641ac83fd174d0756002805f06120d4c0ea463d8a5214c45d9431d8096038c36a806f0d92357c002802100e21834365863d00be1fdc18e8dfd1abe012c0c48bb316da14c46b1831102ca2362365c07100421384296463d86123a4c39b460f83a238542948bb28c1b005c28585650a6613ec2ab85a5059e11ec3078e290b9514b61a78d4489c3002c01d800488270434715431d871e1c1a06bc58d0196163a023c81f027a205a010c071008e0084190870c808b046c1f94021808e00840224073838e00e400f404581c601c40c3818d00760e2c06b8e2d047a09345c48bab004e03d4024806f0d961b246e18d5f1bf2138473e4021808e019c0388187031a01142da80730042009c1c580d70a5a093418e40738b6a01140238073082514b628a8cd480e701c4071800b0086018436c80731745104e2968ba30092104a296c2d30a5a096a209c527082501ce59880fb00e5104e07182d30f1e096a022c04700e201140108027004a18f42da806701c601c40c3818d07161b3c06b824d063a2cfc28a83070aea0fd45c28b930826383c306404580e2061c0c6803b008a03d41c580d0808b16d401d80e300e2061c0c68045009601bc3658dc30716035c36b823d0ed61b3a36bc0e3009601bc3648d5f0d96370c0388187031a035c11e824d0ed6104a022c0e300e2061c0c68bd9070a0fcc08780d7165a08f4126804516fa01bc382876a8da3002c6cc46cf8716061c0c6859501a2035c087824d010d18f623f818708ea11b423d818d06022dfa2cac187031a0c04593452d821e3662180c38b049a035a039c6cf00dd011e31e86d701c618f40388301008e01cc2ca80230a59165600280430daa038c3c64073800a010c36a8b171756307c0118732808f001400580470b2a01cc5f04595865a165231ec301000a002c03887190c7a011c372859517c118f6002830100861b54071886b0c7a2c343fe8b9e8c7b038c36a800500860c04781805f10d6149431e8b0316121b44585463d81c6008c03786c91abe37f44cf863d16b1267e3b8863d0b3201c472b877f177121ae4cf8be08e333c0c18080e30e3221ac5f085b517b121ae00280430daa21ac4cfcb171756008c2988cae90d7001402186d50b6a2c3c5d187fd80461e3677f863c8e331ff45fc832d17b11656199859517b1011e70e80050016011c19680738dca0c9c5fc404797c2)) (q (ReplayFast.packedGroup 6 0x1382272c5d10bae139270cc13d0bb20a2a70ac53709f50a262e682889c27036c5e04e0f84b637e61308de7859a39926f2c0571caa3c026f0c555045937366e687010f66138434785ff0b323b0a6e6c2eb0976226c0d080db02ba3aea6e5c5cd17b937260cf815d056a0abc3498b1a9aa30b946a84dc783ea0ad40d3825a9b8704dc09d86b89b8308cc6be8251007214440f54db39aaa1bd415982cd167536861198b330f5a1bec59d4289839a0a226ccc3c9010d361e1438ce89ae70b74246813d03252cce1728b3296770bac59d4d7196fe36243f247fd85ce1ff268dc5d5164d1bf62498d1b0df935b61748ca09ac7166412e4d618dde064a6a8c6ef1aae359c1428ce89a9f14342fc46f18de20a2a6a2c25504a200e46f342118422317a699c039006e0a52564c5a1159134ae00581549a1b2f943434d0b81b2311a681cee719fb0a6401e829699f70a6c1164cdb8062089266ac267121d334e0cb8646997712ec17581a0995b17cc24d868687e70bac1f9489b85d6226a655cc4700660a5221ec97312c610f449f4ca9847202ec72d4ca58b32326606d826082e305c41574c858a26163a0f2c1e505393206157805f04c131de565814f0c8d312e34782eb097634aa623c29517da07a2618c5990d1530ae13885eb0f19307e33a8e98949f1bd4527866d05ce06146aa86f511360a9c06d8729183708c412f4c1182e205ac00f410f84ce043a569c2e715a50a9e17484bb09c20a9c0d04c0d89323722064c4a1019130263778ed098030f5c2404b5982962d625fec5f30f292fa62f6849d17d1191e5f6864705290ace25d82eb1aaa1bd41594bed852a146c14c4be9829e2f725f2c2970a2e2c225f0c1df052d2f762238d5897b301640414bcb898206b2087c10f121d2f06260817503592e9e29e862c964f2c9c3cb421798a2311c10b8c568c9f14cc5d344b58c0e0f2c0adc4b502b50f7632783dd0ca52ebe166828f04a1043e0878baf03ae08cc6bb82510b161a0c14e807380e6096a5dbc227044a15340424bb3860e399c01d824e975f09a447c4b9183c22e425c2cead006200540aa4b7f85ca02ca5a8c21b043e081468a4a4f8b321a3a51cc2e51acd27661ea86110bbe2c2a309c6610d51122e17584bb16a21a3a11ac6710d5107de1748e38821f043c07a81f703ae08941138235037907de087848b01ea3644119825b0c2625d435486710b42168c4ec818716c2078c128824f0a2607da4ecc23304b6017c57780591b2203d44ec8a390f3a141c57f4a398016004c0f18251049e162406849d993b228e44cc8a4f05ce0b945698b330df5184e35482330ce23664715824f03c62d82245c0f50d3e184c245897696070bac5c2448b9262122c471461384e20ac43098aee89170b9c5c2410f9b2208cc07a848b03ae08941138251035e142c0878b030d51122e119825b034e122c577c271055d122e0d781891b2225d424586a904d219c4119899916c22bbc0f1858904a1122e0d7869f126225dc17488c912b238e42454ad780b62b5a59cc2e509262ce25bec02f01052cc656e821d15d908d65be81d716fe358414a86610a1a065c0a781451aee17dc0e4823509e22cc25bfcb7d03ae072c1668273037e35dc28580cd032e02e42c6829d09de1984598c01f00f2155a087cb7d03ae15542a585510cc202146b0810f161e004c00b82751aee2dfc068461384e22cc430c861b0c26195c14c8e35037a389c0c382368917124c17286ed0f36359c071848b0cfe04d404c82990ae20b3412a4bab8f3a15645d3c5350d312df60eb8031005e2df23fbc49d0fed2e8e29a862c973f0f642404b3f896a0bac1fe816516a12bbe172818f15de362459f4b97851a0b625c9c05b02fd2e46017824e970b08cc12d8d9101b616645c2889a971b016c02c81ac971300c414e4b858f521a3a5c0c3dd0cf92dfe2c184fa96fb35dc5b6c2cd05292b2e24e8aca96d7123c1b7867e855712641554b658c4e1a62236c46d1bca00025b0c5a30b422bfa552c3b715492d660ee82948287168c12e413f8d060a72001c143000604fa5a8c7a903410ace27082b303412d2e0e58b04967f1f945254b3b8d1e36cc44d4b398cfe2cde6c480e29667355c377849301c6361c33f472188ce1c8211bc675046e0b62598c1e30bd60a5a57ec0cd15f92cb60c582731ad12ca624982e5164e064a2a7c54f0bd619a2586c0f1161903260a580c88e471c8c3d34b279b1233a2592c199019a3b32591c5f705312c7e0a2814b003d2c6e166825c8ca317343284b17859a0a341274b15859a0b4c0d94b1380f208aa587c2cd052d2c36077801e961709d42e54b09852e0a6401e81e8937b0d341c6448b8b9a17b433e8ce9091626f2582c273003d2c0e2d085a30ce2062457fcd691afe09d427d471185c6124c388879695fb12840cd4ac58c4a2b1257bc0f104c1106e236847f08360e32579c6710c4a187c0d9cd7f03660b62577ca4b0166266256fc03b060d2b6e00c817e8b8b171427d4ad780b2398a569c0dd0972068a567c4c30d312b2e0a7819a9593168c27d4ac58c3e13ea538c3a506e129a611b856e9447033412a499f8b4215ba435c0cd1af91ff60b284b503411fde0a780cd03351f962bb8e9c8f2f124c768478f8eba124c6c48ed08f1b0ac43c5c6130c3213ea3bfc1df044d1dc611982508583) (ReplayFast.packedGroup 6 0x14e293805316be044c5b981f1854607c2089c7171e022d8a029c52700a3014c73e402d85a200ac15780751bfa00cc339867116b60e4c0168ba10dba01543728ba906220c3c5dd83f90c6a14e46bd8bb516560e3c02c8ba502260d6c042402b8056147c292402b83f201d46af80511cfa014403a8dfd00562e8418883f905aa158a015cb9d03f200ac3bc8db90eea2eec320852509ce0cfc21483db057e0fe420a844117511dd629e852480a3014416a825d0a7219d4382c6710b49014603a8d5f07261dd43828ba100a22caa382c70500ae2cba3bac2d105620444373473b977e015c5ce4715974a015c5ed453185aa096a1c8c6410c7e2f1a03ac775044600cc0fc82d100562f245d6839317c6015c3fc85ff07121dcc15180750562302c5b48cd10e2a1cec29883f902fa069c59a839117f60d6c6cb47f9844607e43ba802b184e1b6429c85248db30b5412e45639946096a292c6750ce6071c28e84fa89a7158c26943938cea0b5433981c70a3a36dc27d402b806619d433981c70056147427d853b0b6216b42da8c290db2300a015c02b1e9500b62928527174100ae01986750ce6071c28e84fb0a3e14e401585b1176210742da8ba4805700ac1c985b10b6a00b41c48be7083a2f6a016c02d083a301a1c9cbd70ff213fc2da8bcc80570e4c5e38bd71ce200ac5e943938b620e4c7a685b51e913d361aa8e71060630b41c085b518093d2e2d685b1185210742da8c02979b2f3420e8bc29e93303c20e8bf69af737f46af8705176a35ec5d04c878482321a7a3c3b30aee142244bc57b0af2225a7a2c28d07d53d0e17185790a112d863388b609e8312bc2438ea69c4712bc2844d9780b6365a298c5311c45022602e80889ab30ba418ec4ad063934ae00a8d2a91eb234447a881b1aba23fa24ac495088635623a9c4930992367467445158a2a163433a875287bf10ec2e9848f079612a472487650e960f7a79fc5e90d0d3cf624488168adf15fc2b745ef8b0a17bc3434dd985d6376279dc4a9086a132a79cc2dd032512ce25684b28f6b195c3da499f8476267a79bc2d3000215c412a434b85d60d2a297c0570a5d1426243850884f7062c13d4e17895a385c2654f35928a10cc4b8443991ee10e44784f33992a23a20f9c43f03e53cc614b8e4305293cbe171867c9e5b0b840ca4f2b895a12bc4ef49f1992a27c2794c4ad095e12a450b4f278a320c1a792c3ed0531215e25684af10ad37fe2578dfe9b1336247124f2384ea17942e54f2181f603e407f8c3a9e3f1d942664c37820e041461b4c7d8026002c0674c4998921332620c97b087e251261ecc3d1882040463e4adf87162b7a78acf1510453b067608f1f020e310278fcec1196d30f607c80fb187911a623b846907ed0c7618e84cc9c2f385c3b1412b8256055278bc1c71e2d3c7625186869e3711441b04f19801e09cc0a48c469df33be4411469d87a61a72765c2751d952cc6598821b043e2f2278bc1c904a13c56219882a9e2715c40004893890a120c4494f0f848208fc6484d279a4e086c10e8c6c9a4f317410f8d269e1b143428882969e17120c7724f098a1e0c12782c03f05393c0e4b3842f12dd26be2448485090626ba4cac4890906265277fc4851dc9315e772883898a33b9c3434341895a0d025a8cb5118ae081c10e8c5098af2d4462b820318bd2e7e13982d104ea2e7a77ecb4b05320a5c0e38b1e9df7071c11246c7895e1b1c0cf4ef9887e20ba060c0c1003d1a76139869c9da712bc769819e9dd317d414b4ecd890e122424289b49d9717943c44ced890e121444b4a41948220ba4dfc4870912120c4df4ce58dde065266ec6ef0c19319e6968d35065a319a56fc51515bd313e30f8e64989336a40d04961895e3b4c0d042198876231210bcecb086a10ec4b042118ce23882100c211189e31241008219042d313e10882210416085a624cc49041a3372108cc4f042207f410a8216989f33b46728209189d3b2e4b6842f12c93b1e02f8aee93ff121c24289fe960b35fc58282d89d8303ec07f8c669d6f13c427385f69d5f239421d88de9d5310ec47b4ea7899a36a40d14ea3922210d448647338e6625b421989409d3b0a642df8b2397da2c8a59dc72f08b52b6e0098ada957b1bd46aa823316751bc62ec86f0951f360c33f4a87950e2af45474a878baa2a1a096c51703d903ce156812c801b003400580f28b8b1714240412d825a171e2e3827c9313060c0c289888a5b1274063852c8dff066c74f824e874b1bfc1d24e99898239ca543c5d3150d05ee30d817a9d2f00f41274e9384ee0aba269c1c109a607c2702c53d1c091a0616f86809cdb0b6c396428b8df61c6c1454d8783b239b26b3cd871acd3a2624c8e8107193a1e28b858c8de30b743788d72812b02541b54e8185e60f22737c4991d452af62ec8abc8b87170c2fc4d7185ca35c2736c0cb049d39a62e483d704f935162c58d4519c1399613c82b084f719cc13d82d89cc3006400780d09caf355437a8b3a9cab003c71744b3896612dc5574e4d8dda1bd465089589c773a1c1164dcb9ace33a409a8dca9c730b7c3f24e2d9ae6362438c4e29838e089a1d2c365074a0e72378c13d0de1094e0ec80cb04a5387e01780d08e5b180c3964de585da3792396c2e9030a12ec39c872d01b608c412d429b845a0a6c1304e1d8f5a))) (q (q (ReplayFast.packedGroup 6 0x8366c4860c84171e0c2db41f181ba226a0e8c5d30ea504662e681351651044e26c8c8e815f15942b4825e80eb139c277859080af065c08b803518fa033c042801919cd014e29a865b0aad01261718579090e19fa016c6570a261a0c6a1402b9b8a031436b4025841e347a010c3810a260bfc1f883e90d06145426a83c4800f071c01580530a3a1484292827f005a015c0038bf7004a2f0c01083db082a2fec33a847d05ae11cc2358ba5009210a47028ae50e4a301a024cba5043a2f6c1c485ad180e14e46014021800e00b45e1805717ee1494029802117f61c1c29a80488043001c0168bc300ae2fdc29280530042300c29d853900932f6c38a80af180d00860168007178600ac01285250a3e148413f851d00a6166410e80210ef21c9c161402580ae00b40038bf70a4a2f0c321864b180e14d45fd4007800e18dc26f830e800f001c1c08542800f07c400381130056148402486d705aa00942ba8e668097043c43140258bda23ec110820b15b1001e01586d70232044c015852104fe149428e80530cea11f416b847308d6071c00380250e0e38145768bad0e4a309a012cae117c60d3c10f400780561b5c16a804b02260094015852100923a7c292827f00a60f6c03a834f169e001c0e88c2682270094015852500a607c456e811317921c1c29a834f043e2f5c39d8e4f07b61ad20f8c02b0dae04661a8841d0231044e01585210092014c56e8113177e0ce45ce8e4f041a17b452241138056012474f8b4915ba00940898bd71a0a1cf436987371739044e0f88524804b137c024802b0a4200942f6830e804b015c015852100922f1c74f86730cde0b447278e6716460d441a7833907060e0431b8ae918162f7c607802504421b92024c02b0dae0b54024804b9cce0e0c3dc404980ae1494015852104fe014c1ed807506a20d3c19c811315ba2f245e38bd3177e1914280804b00922f5c0f8c5390ff1044e292811303a314e436c411380ea0ce41a783510056148402b8dcf0226014459888fa822711cc23c84211846302c5f18c270c920fec4b640758056147436b82d504d601d202bc02b0a420b4402b834d0821015e089802d00ae2fea089c02b0a420b441a98e8d0ac5015e01686dd180a14040168bc30a4a00ac290805305a2173414c81f117b616b46018539174a015c60340518722044c60c402d8b6a00b2024c5bb1d0a1cd42ee402d805a01441ab8355181601245f1852500a62f245d6820307123274613853918410146028802c80930cfc1f6402d809214942da802d17c614cc27f40498a4a147402487750b5e2bb42998af4809316cc29280530056041c2da85af009230846148bb508a214d427186391866008c0e8831b0a5e0eac6098353089e393a024c5250a3e014c0158533183a2eb42718b190046012231ccc9d164116ae211862e88a308145da421f977e0b4429a8bf3043e2e82024c20502020124657410b82162df2227c451148a113c521445188a2113453045a78b6a30722a1c6750cde3a1a220c7ad1b01001e1fd8007015d0c36103821d1739087e15882091bf5015e02b87988233023416a811880a70c846e283211c9e1104186802b007a14440f48053043e0c8416a8e8d0a8609ac2bac38304a9150e2a18ae117b60cc45ef4441861a0c8401584410abd150e2a18ae506462ba22a1c32706562fda220c02b0a420b442f68298861b150c029821f15da2f8c195832708820c345fd4543843e014c2a0854315c20ca41868ae88a87087c0298541065a0cd41868bde8a833834572832d17b5046608c82548a4f0b5407e44ff8b5e2faa186c02b061a1b5a0e0c1c11bc913f6197832317c5087e190821f0b560fb60158b00843f087c016c707005600b436b421f86420ccc19a84fd09fe087c1f644ff8a4a13fc320863889ff11cc0e3846b0cea11f416b851d1c0a00ac36b8c19061a301a1f6c309005619d423e82d708e611ac0e3851d0a4214947278e0504fe14ec1ed84ff0b5a300c6098c3307da30bc2dd85dd0f0e357c7358cef16dd13fe29385a7176913f618483210cea11f416b847308d6071c27e854309fe1504702852700560b442908e4f0aea17b41f682b1178e30641518a3a8b57149429d8af506421c1c57685ab15ca00ac36b851d05aa1b3403a4b0180ba375a383c1c70a221c1a208ce4f07de3c92010c6750cde10442da85ad1806008461447f98b5a2f3a3cfc6730ce22e9a3bac6750cde16d42d88ae500422bc238bcae5065e2ba2186c04105aa0c322bac4ff0a0230b460286cd17dd0c36186857504a900b6292853b18421c5c58c824d00591c5e292853b18420b5404c82550d9a16bc5fd47078cea19cc70a46e589fe1e7a012c023004a2c0236ec51d0ce619bc1f686630bed18fe29b822c8c7319bc31b863907222f4c1f68eb68ac73c947274527974a2e843668bb08883302c1968ae8805700ac11684158a4a14cc36c439385460aa45af438f8cde19c426e86a886232f1c1948bbe861f19bc11a42bf87ea19a20f8c51d0e0d044e31f864b17ad01d632f8254805700ac029c32100a300cc16a825b00b23b3a015c223005601441c98be280a300ac11181f900ea357c7808bac805b16a460e402b80ea357c0fc82d100560abc016852700a6014433984730ce211e45af81f116e61dd45b1842300ae18d46f4853916dd) (ReplayFast.packedGroup 6 0x8cc07e824f03c200dc6be85171aee35fc596858315fe382c6c88b0d16c214cc5a8806e80e708cc01b8073162e3cdc16c4073806e08cc0cb825d0a4a09440f181d7051a0b640c48073018a11b43ce86a7037911b6119852504a200dc14682d9008a0c0403980c50312065c71b82330a4a094401b828d05b201140398e79018a03f40eb829308da065c1b0870b0d4214645fa8ae315ce0cbc5754519846603f40c48b510a3101ce11980728a3314644e9452584660e2c03945199492291c6d0899080df234458188fe806f0b5400380370852093c56f82d1000e0a541fa8296806f0b440038295052e19cc33780370d4e01bc1fa85f680df0b440038519052d00de1688007052a0b5401b806f05a2001c14b85cd052a19d433786710d52184c64285ed0dba14c429281af0a62001c16a867104b616ec06d8a2d139e354c5124531800e089a292c1350cde14945c28b308a4b28ac594898c81a3089c2dd87e680df06ec0db80d1000e19d416a866f0a4a10a4037824e8a4b0b440038295026a0a5c33a82d50cde321429286dd006f00dc12d45258b9a19bc45c8b29122503461688007052e19bc33885eb0d51004e009800b01a112d60b282b90c0e0b9c6b24431886212d227ec58b144513be11d856e88fb143438f441d895208fa1f0c3d702da10921c9c6230c3a13ea1c3c4ad09061af438c43798dde355c6e5432d8b2e0fda18cc6ef1aae28e46b7867c8493123409e83e081ef092416c40b1811e03dc0588b82862713bc13884e70f190c46030831885af239c06e895c84af1b2c04342459e820b14284423f8906132a049ca3906f2038a036c56701260daa027c3930d9e2e72017c00717ae2e641418c34804314c4036802f0a7e001c1138021009e150433286d8804314c408a8c83004101b6017853f000e089c036802e8457121c2568524806f00dc6fb4139890e1ab202bc6cd17ad0146093877c804f137c6024021805e14fc00382d505ae0b4418680510456015c38a8139047e009c1888ad515f2146472180210cbe0a545668af1158e095c1224311800e0b5423e82d708e611ac1688479066a2e1c60a85191c86008432f8295169a303c12b8387048b0a041228a1c847f2f1c19a8adc82732b6419a8ba8804f001c16885cd052e14fc115830d004e2b545748283065208fc5708313055e2b441508a2e804f001c16885cd052e0c3419a832d170e2f7c013871719e204e438183131abe333c5b340899b061382036c30d11e1015e017830d0a7e001c73d8051805e14fc00382d5061a089c37280511442099c036885c80a300d416886d3055e001c29f8227061a11cc23c80510b56015c044842280af0b4401a86e5055e19d4339846b0cde19c423c863509ce14e418283030b1e0fdc20e847d08d6015c1c640518a7e11cc337867108f2014421283110cd21aa451d8a6514b616d430484df180d0c4623c8473084a00d4372853f000e19d433782d11c86321414a87071cee0c4439286dd0706145427e89268e4b19c450f8a2d144e287430486cc8b5711cc33884790cae1e7c2d546d3800e14fc11386d28e2f2f1c1418c148d9f0a945ad413985a20ac45e38ba90272306211fcafb000e2b5456e82d115b20ac409cc1fd027100be11f802f0d9e143c33986750e2e365436c47179df61c5a367c007044a157a1c7c6611a9d0a16003838f16f62e541428b40871f2d4c141828716910906285858e805f08fc017838f05a20904158865b0db2149e2878df28483016c2398479048233e4210817d02fe06c40078084871f199c1c7402f805e01640888ec4841f083c0fd8b9c805f11cc0d6802f08d6149c0cd8e5d0d9d149e16a8007005e093c0188527010a0474367c50f08fa0b54003824f0cea11ac33786ce8a4f19d423e846b0cde149c08e850f0d9f1b3c2c7838c8a4f005c33a847d0ce611ac3378671011a149c38bc54b1d91149e28786cf0b1e1aa426f838c805f00bc08b852701091b360038b9905022d52120c65b0d9908fe0038227000e2e2c5e4820f05a20904798823e8483001c5c582830502308c7218b4e847f001c5c586e5143a090411f8b190e1a307220ec5ad0b62107461447158e2e0ccc19a8bf68427084c0fd8bac89fb145412084fd181d1c1e23584791cfd145628a8bfe8dbb001c38386dd171d1c1e120823f16391b9600382d5049e1c3421446dd84862c1a369c0351cbd1b3633986711745133e1d684ce8d6b08cc1388d6b165a063479b8d33003e3b1c12d40c1816e0302325cc5918be0c9462d4649801e3942322cc4f159119061df845a8c730b140ca4355895a0d5231bc34d1929177660487648b773a0c107821303f634522bacc951bbe39222b1c75b086a352a2a1cd470b5a34fa297c7651aae0122292c6bd0cfd14560038241010d1406003824e89ff03b45e044e3895a1a2a26cc2e9058113560f5825089932a3c3474451821a0012227cce50ec910a600382d504a1105666e876488230e842664025842600921f8c59907390fb6687876487d312342ec8d7487c335cc70083e086e30e8c1b840c381862b2a1e2c27105310ede30683918e8e116a1c4c0db033d0d5e3b28d570e310d561da84cc869b377c264433f876e324219cc21303f6346218dc11d07910bfe1018d16858708fc649426b96761e92110c4bf0901087e25782e71891)) (q (ReplayFast.packedGroup 6 0x13e6ab8eb8806f04d424a402f8946066a013c4af003b0b8c7a3401b85c615e41dc8508802f005c00d830f004e00dc27680170cde006c27b80210b1e007426f85b30a29007627684f90cde17e42358479185a0784226801d07ed009e01b84ed09f2005c337801b0bf213dc0df802f0b1e30b42d98026805f005c3378235003700dc02b80170cde19c427b84ed0b1e00bc0688e2900361fbc3f887ed095a15e42d38f42805f13dc276866f0b1e008400884f903960e3c32d85550562071c36e82650fd21fac142802f00a2013a0e3c1c70fe61f9c3fa82b7041e2dea01bc037002d03460e3830d04262e2a00dc1c701a1005e0fd81c9002e072c16c8187000a004400d8117019d07ee0e481cb05b2071c7888efb0f8107860f08815100e176440841e183c2200c2e9880483c7338c1038d0683c317542ed880e83a3330c6638283198105ee0e481cb1e2e3c4c16c401d802200740dc815280af1f140dc81b502f6015c3e441798bce2f7202bc057003a00440e8815302f2071c6bf8b7b173a0a1433081fb1c521f0202bc01d002207440a981791afe078c3e2828503c20a8c32b805683c7007400881530f8a2d141518b550cae0a120f0c1c90396071c1408b7705b105e6008801d030e07440a981e30f8a007400b818903c205e40e3824d17362de45ae8b4705520a1c5ea865717a109360e3824d05022d5c1508b74849b2d0c1508b3c83c71f240f0c18902f7005c00e81cb02f50746008801d0396071c14b82950bda05520dfc7ff0fe61754400417b855e05ec158411b8746353206bc537063d01ce1dc83ab111901be7908c37187e040463d4069912e21b42bb886e8097062c0c6801f08a23bca015c23300563cdc08d802b1e6e00dc11982cf04ba01cc14c829503ae1c4c02280fd0602071c35a87b501ae141c5f68187031206fc034869b0d421a7c564804b0bca01bc43089d7132e297452d8a57095e0efc21d81d080df12a40378a3d131e216c51d8a35077e10d40e8406f8c0e21944ed8a5114b20b9c217876e80d31ed42cc818708ea0b3c23d818900d201bc4ef8a3f14be1ff430386fb14ca136c3518a66837f11d423d842109ba1c2a037c7b508ea11ec0c4806f13a2180c30489db13ae198c21040d7800216c4612406f8b3211d423d848b0d1e05743d9842b0e0201bc3bb885b03e228ca037c86103e22932034c99d12fe263c2458b3f02ba10ac4cb402b806e2cb41198d7f1ad235ac03780990056035c12881bf175e078c01c825d0b322d8403480c5019a338409f81e1049a113c4ce82691089113e126844f090e3cf44dd8d5d1315113e26c834b13090936244824d095a0b0426682d7858a113a126c48905ae1d941268b3315350b5e26684af10ae133c505424d8ec61d946aa8b33143622cc5698ab883c308cc586825a827f0efc1d5882680d300ac034813987560ecc4a34069846600dc6b5806f01ae094401c813f03c609745b08599005601a40db8139195a0c1a0ccc75711f504e67668139033225f4474895305ca12bc7a3419985820d2c17488d68273233c45a86ad118501a6119803700de35a406b81bf04a200e409f81e304ba2d845d7802b00d2066434388f5027223744af895d090e0d2a09cc13904d220ca09cc269106204e440c413f836206bc03440d780e601bc11980370056131c12d825d021a093414e85130d0635fc596856501ae163458680cd037900ae037807300560784126813e83c300ac03780371ad208cc1288baf195a078c01c8ce1060d00ae03780371ad208cc2b78251037e078c01585190d4e0b5c08dc10d04b500ae119856f04a2078c0378037165a09745b08d7f0056078435482d7018a045c08d80b506023c6c5d942d7821e20b20f0c06f0466094401c8037037606e426e84df00d202f458280fd06020d82034ce2f04b500ae119856f04a2078c0378037007209745b085991ad22ebc0df8d6b00e6197c6e28e4f0056033405e8b0501fa0c042da86a7036a137424a806903c214fc16b826913b90b5e34787a905ad14fe4338891115e18d445442d785ae226a0f0ca1b15722a6c45980dd0a7d01a601b8d6b046601bc128825d0d4e06d46b48baf00e612540be84dd03c62d842cc81bf0132078432580e30dee1e9c3bd86131162299455b8a19153e0374034464b933a26b44e589c50c6b10dc69341e1836a078440b8da30d1e1ecc38081f1118507866d08b3301c61eb437b87a719d207846c08d6d0eda27ca309c5b31a4516d608788ab110e22b444e883f0b5735b42cbcb330f5915be037838b00e601bc126829d0a261506119858d0aca097229fc97d0e722cfc3018ac08a630eac284452596661d92236c58b0d510786426826913a901be119824f006e35f403785171b2215942998afe80df08cc1278d7703c200dc6b4846d1696096c0748ca700dd01a6292806904d222c2292c26910a501a6693873911361c043d9868f1c0e01a4325821d10fe3112037c0371afe08cc12781e1165a35dc12d8b0d1afa145c6c88b5116c201ba236c233049e078401b8d691afa35fc0398b2d1b22382c2b28b0d01d614fc298846d0a4914c60398d7d0466093c28b84dd0a621634342819b037914c626e85308a7f137c1e3853195fa06f2292c233060203f46be824f0a2e35dc6e283610a321a8c2c68565163514663ce8d9088db) (ReplayFast.packedGroup 6 0x1e3c48647558372231c0da88e11b421a844b8475395322b4c559473b84ee145238bc4cf0e2d0e3e1c7896a8e4b12ac4ab438f92de0e3c415872512ae3b6c2358525121911a6179845708d11cae17987328e4b06bc463471f85be3d1a38bc4cd095a2aca1c7c96b071e20ac4b788e112e212bc243869f12da0efc22784cd121a1d946ab875b00562472374c5991b211b4e70780db1b910e3e415838f14223574557438f8dd206f441582330da60e3c72b87630e2d0e3e11984ad0e2e0efc3b28d57071e0b7c01589e6871f1f941c789fa8e2f121c25683bf09991ba64b584ad10561ba4227890c8dd320ac369ca151aba2ac2367c2331b22096c2cc80db02351af66668d9d00a119fe1d58f428c27367420842a785d619b40c28d550dea0a9c39444b7846613f2232c7630c1d105620a860e86df06740de42f1855617540268d7916521e94091813b0d8605a40718cf70dd10bbe37d87ad09c232ec2ff815d1bb50bb617c82fb06ce0da41c9873485570dbc3df86cf0fbe19ac17686bd0912060c3e884ab0c261d9420886cf0fbe0bb417286bd0912060c17782f10cd61f44255872b0f4a19fc2b884b70556119437b80e301321b4c09a842d19d2173423486130eca13341cf8dd108d61d4a25bc6bd05da122417882ef0d9e1f7c335818310ea1af425587d086df0bb435e84890d9e0dbc25b87168e0b189c6ed436f86de0aaa25bc66b0fbd0dbe1b7866b0e090dbe176818305de0bc435e8489095e1cac3d284b706de173467487058d9e1f7a25bc6bd095e1b3c09a86d30fbd0dbe17686cf096e10b4176818305de0bc435e8489095e1cac3d286cf06de15c43bd870510160bcc0458809079e10cc409470585da060c17782f10d7a1224257872b0f4a15c43bd86130eca1b3c382436f85da1af424484af05de0bc40c184650dee065404c842d08d2184c3b284cd073e1cac3d286cf1ba20dbc3bd880b0e0b1044406436f85da1af424484af05de0bc40c184650dee06543098765099a0dbc3e742ab85561af438f873a8d9f0aac38244b785ca1f7a155c6bd05da0aac2448183096e1f42155c76d0eaa1bdc17686bd09120bc4177866d030612b443a82c505d60ba43df87cb05561f4c3928d7302ea186c36742ab85da1af424487550dee065404c8193026a1db425682f105de3bbc3b284cd073e19b40c18875085a1cac3d286a30fbe33a433f8b6b0b9a15c415587ce8edb0bb435e848905e20bbc3368183095a21d477787650e761f6c21f87cd05e61f4420887ce8eab0bb435e848903060bc4177866d095a11923a9c1b10f75184630b861102f51b4e176818305e20bbc369456f99fa15ba39ec3d516151bc613782b90de11c9e56783cf0986398c393842485db0bb435e4737898213ec0d642ed85da1ef2392c7370fa51c0e286850b1e390bb6392873d05da1c0a3a3c4850f661cbc20842ed8fa21d342cf83ab0f621b04176473d8e0a1f7a39dc7d308761f6a39bc42f0fa91c9638184af0cd6121c0c282ef05e21d243b181b70f6e11ac3e8470d8e4a32b43868aca8e6b12fc1e784fb159e06b474c872788561114332472589460f3c2f9814f088a0fda38fc69f0fc51af635e87d885db0bb417784ab07311c5e17882ef030a12bc43a471587ae05b40a28e948e0f12ac1cd47058d361f8a381c1af0f7d06fe24381bf0eb51b9639786408dbb120c64446d39472124c66546bd8da606d435e87be8db305dc15a40379aae1bbc51c803719d10fa625e83e88d9f376c3e343ff87fe13822ecc021090112de33682f105de12dc36742498bb20922369c6a10fc51af60dd86bc8d9f32e465046cd8aee1dea35ec7d11aba1eda0adc60705ce05940ad43e58982356a1f1c3e308ba0f9219cc1971d2e05620f1c33903c51ad628a81ac8d632b2c0a78c77048e0a5233ac18f0ea9197e1d6895c8c9703740cf8da91a91191610486358e8e02ca309c2ef05e21aca305c2e50a1117e65438a8d1576176c5614355855e0ad416685ff18620972104c48506a907fe29085ed1c9d07f60fe8c5d03fe33aa0fec1fd0412313210acce3042a344a105c20b0f450df61df8ed8802f005c1be4301802e0c02103c017040d0e4e00b83928627005c18940c1802e03022f7c0170c89179e00b860a8b8b005c62845b5802e17122d3c017163d15be00b8c108a7f005c6154519802e2b2228ac0171619144e00b8ac48a0f005c3c544fb802e3bc227cc0171dcd13de00b8da6816b005c05a44f3802e37aa0bdc01709f5007e00f801782f6005a276c487087e12ac1d38d4b0eb51256257844e88d7121c267444f877e3d0a226c4871a961c62218ccbf1bb10fa61e7844308490f8624f8686871f288c2b8850886fb03c4077801f18223a4a18fc22d0066089a047c04d011e1ac2186c00f001605fa180c18b016a3cda16ac4ab09522932012c025010d03de00380f681a30b9c06842b7827a0fa2154c1891ad105e624d8178850b13041f04283893e17ba036c37d00d90a062c18a68849b061c592423585ba359a109c2cf173d00460088d02841f0b5458a4207897e1a64277839283f7099c47541e19a92377c6ec41cb890e23f20e4c66f05b105ee27b84f31b221c140bd41c7895a3b5a059c2dd016500de2e6803680af355437a8056837f367479d40d182ca10c202bc89b194a1a3a028c43b047d))))) (q (q (q (ReplayFast.packedGroup 6 0x35f201dc02b0466162434f84c11c1600ec0d384cf0a42032c28a828504f6185c12e87331b161352290c2331afa076c2c18611084e109418a879e899f382c01d80db02521a8c2c487c704661a7c2aa822d00ce01fc28a828504f6185c3998d7d013204fc08486df0ed2133426784ad12bd00ee70580ef04661a8c094803b1c3e35f40ed85408077382c09487eb0a4200ec7174521805608cc290824e8fd737842c447db8ad21f6a2d8c1a70379162609484c70056382c119870b037a13040d381590b1116a61198d7d03b602bc2c645438a8616a42d88d408fd3062c6dd47e78e6e06f23f2c1d7161e35da3eccdbd084d16262118ebf08f104a63518128887323b447b88ff11fa10e41c342038406314a28bc1fd18a904a6015812883b7095428b824e8253061c34f87d9019a2bf41198d7d049e160c2c4803d01ee36ac30881290672111c3f282ab1d86076c29982be8fcb36446c68f448fc70aac39947d9835e1a7c3ec861b0fbe159470547df82ee3a6a3ecc2471b2216643ec87df05d6172c16047df895e1f6e4be89250e3e254a3ecc7d913fe1f4a3ecca01143627ac50584ab0e3d1f5625688e88acb08cc715824f04aa145c2c685651d8511e623c8e6905b11f4e25682c109b20b144f68f4713e91f46215865d084508de30885c7046d1a066c986808cab193415286548f9f315c420445f9ca60362028c45f00a11f3624f85c4874312ac1b283a107351f2e28c82068f93332421d826a8f8f26fc1798ecc8f8b0f3c2238ef68f83111c2628e988f7b2a4c55f8d7313991eee2888556807300e471747b7914e211443e8e2d11651ea60c58c008f3f0f543994047808e20a23cec4af095621323ccc6711ad1081662d82051a211e2e255811a8f0f13ac13e8d688ad712bc75340958ad602523bac17702de007a309c881110a21cc44186130e311db6427871910911d4e67a88248e2f1c5c41447338b12160c0bd4717887620ba381c487090622920edc1db02f6160c51146ff8c52188471346739dca28ca332c6630531176e0038b968b97121c24289508aeb1c644b445698956257a281cef50501131617c861087eb1b9c12d43d98856109422581598cca364205cc159003e02e4017429187aa172a123c3ad048d031e05c80c6851b25ec21d896884f3256c21d8954848f0ed44a341ed875a0ed45504169876622520a6c5d50bb625920a5c4c7022606f20a3c38f0d4a25ac4158113071e1a6c0a388c7121a0efc76c84ad12e1051e015838f0d461a6c3528113105606f4385896b0466051c1558dc70c5636420a3c1470b1635f404c879d118e12244b887170ec61d9437a86ef032a1e7a0a3c8c712e205a43b181470dea2a9c64a8a94828f1d8c3b286f50dde02cc3cf8a8a828b325c39882b4822706e4415896b077e06bc1c7869b105606e43dd896b1e52044c01781870cde051478e8147029a00e428d81ed019a091c3db82d90ec61bd46cf814b1cae2aa43678ab282973ca450b814b04b60d5413b8c96829b06e434d896b029a1dc43c58dcd0aea1ecc397845b0497099c751414d8ee21e620a3c82b071e06bc08987bb03721a6c4b58145030e32b43d4845b0ec6355437a8147059a1bd4470896d12e23254159892e828f19bc7108672828b1a6c0178f29028a051c3b186f50f161e646e68574828f0e2c3db41458d361a0c01781b9030e033412581c9098a09dc1ec4113832e0e3c251882b0226051437f8786828b044c1c7882b1e3a1e1c0cb82330056093c2a481448227044c415838f035e06e40cb87bd0f761a0c6be8503028e0fd41464147830e19bc14882d9183e08e425185c50b4e089411380590a660982089c7bb0f7a065c0dc81af030e0e3c4158f1d02262b2c0a3814d098a04b42b4822519be0abc15a82cd04f218ac12e456992d61e7478e8acb029a04b43a987331e3a0bcc1ec82390ad213dc2c8870316251d4e22d87631aaa1bd4339c14b0ce61d4a2bac78b04ce1dd427044c599c208cc3b683d91b22096c1558c970c560ad21ecc96b1e521edc3b186f50296395c4b84113871e1eec3de81b9035e20ac0898145051b0f643ce828c87b30f6411682250e0600f40f643d999be00c475282ae851b0f644b5414b942e27c45094145830e08cc19c81290391044e0dc87bb0f5211541c787bd032e061c337882b021e05140a5802b02260a3416c82391dfa13141df83d8898b0abc763805b18790f661338574822700ac1c78f1d035e128c0c3866f10560a5c13a827107b2131424087bf0f3a044c2ba47bf86ea0f1a37fc2330dfd1ef634d838e8f771a8c1c747b9991e03e465b47b782d213342428aa88f53085c4b5479d877e1e721d2c0dd097207c42cf83a48f3f2a2464a8a8282d308244a540c7818e007a004c1691c8a00223cec3af155d161e2c3858102f51e6613389e48f1b363413e478b84ce29ea3c3c26904ce289a3beca3714b6180c52f419585ba06523bcc21305b115d653c8a7514f629ac25685748edf12bc3b743ed87da133a3bbc487099a3674712477594f2180c535476f8956280a3b6c3bf15490e3e1c7896e8ce707c44ab42ab8ce6374a047c2ab011d024e155809289a70aac26944e5855613923acc2ab1b85002615580088d730aac35c46ab85561aaa3aac2ab0eb11ade15586b68d5f0aac357438f871e20ac0dc88c70eaa) (q (ReplayFast.packedGroup 6 0x6243cc81af046603cc65e85c7001e39840ed830281e7111434d8233028619c40c486930e4e05cc0b686e70f0e16a42ab8e8b0ab900b61e380f3035e369465e86e7007200b41f286eb1a4620ba079c1890f320f1c26086930e4e03cc3ab882e81ef02e41e78233098e1a8c22380f70c363bdc3ef870b037a0aac24e852d1c16104c2b28d7d099e066c399854b057d03de34f84c702b20814119870b037a2bf40668a231b22093c6c68f4501ed08160ac869f006a1e743398753099a1d8c35182331b2216642a0883282b313040c480b9079e056424c85031c1613141024159806a06bc79e86a30d3e1d4c41087db104e167c26c41038002040c79b40b980560564140869b0172338472c8ee30b4a364205cc44d098e06f401a8159089a0a0434d84790466061c70582ab001a375405c80c700be160c2c344798e2e08cc23c883309fa1d4c449873a850300d4226879d02b21c5c11984c70d52209c25f83ab0502061c3cc859502b200d438b844d104e20bc1d588790f7e138e06d8e0a889b00d40ac87170466131c0c4844d0d3606bc0e4847917820aac13b85810a2a361c6a244799e7a1d1425684cb0ec61d9437a86ef0d8e35b443988851ae620e2226c717104e12ac1d581af05031c0c26587650dde011c2268b330bf5056611980350d3e1a8c3818833104e056436c84d082b305640f5c61b0acd00ee01d8d7c82b313040c480350d3e1a8c4198703046611e40d780470c26382c37382050fa217fc32e815903d614842b080990c220a042cc84e30f5a1ecc377872f0322134441d4613895a1c0c3a98613099a13643b2859f0dde228451c883a8e770d2c39d46d98ec61d9472b8d570db11efe381845b0eca355c36c856b058a0b9c3c6c67d11111db64178ee510411d1e42988491d7221523a2c8b1114e21f442286f1111514de29b84208e77214c772884a806300cc01846ff971a0a7236cc76d10a9184e3818613111100c60188b6d17211b1e44f8899110620ec37888768d0b131c1e38753040519ce3518cec889b20dc421844d1079185e02d8eec8bf73ce443d43ef8c360fba2aecdc5045d150672b87d28a371f1c47d44a78ec61bd46c044398a82109a13dc79f0ab1010e495895b192a257a01dc0cb04661c2c21c81bd0e760b6201ac043098e00ec01a846d1afa032c1198a2304a210e40de802b01e2069c260851504f60822126ca510ce62952104c2330d5233846a2851b0bf60bcc0ac80851dda014c1164043898e00ec01a824d0fd608cc1558581037a00ac35483c7048e19bc0e484a304ee382c06d800d018e1a0c2c386290b0636440ae805f012a010c29980b9081a0f3c2108d23094e15741048b030d8e12145554209943227f436787450411031e2638233055616040de86a91c16072413b84a3005635f478e825104ba031c715851b0bf60ab437f83cf1dea129c30b86851606254c24286cf0e8a1042342c8e911b61d1c1aa461791ba2c0c4af4581835e2f040ba80390b06185a126c24d1b2115765508ab7140e0d1e242834a849b0d1c01587eb006a00ec263824d1c1637543c645499aba24e21a3c7eb046600ac23c80350076131c26081af068e3694077824d05a200e41a486a8807308cc01c43498d0a16042ae4347835e13043f58233005611e401a803b098e382c04a824d05a212043548d8d0d0a1fc2126c23303921aa201ac4c7097e093401a8b650c4e168c19cc2330e16159c15581bd0e66288a01ac24d0ce208cc01d84c70e1600ac3cc8479068e06f443584a115fa033411087e91cea0ce412787bf197a0bcc2a4803504290d1e263870b046600ac23c869b035e382c0d3825d097e1a4c215842502b20d241a3842d16a208b41df845b11fa149445b424d897e08cc26387eb0f3209342cacb650c4e0aac13b851903b6031e2b381bd0db2031a2b3c17505690dae02f8dac849b1fac3cc869b097e19c411984c7005611e41b581bd094a375413e85c709d613d465e858d049a35f2252cda5049a16a21b5c7eb046600ac23c8799048e131c1e3869b007606bc2ca87e701de069c3f78445094a08841b584f50ace1fc613e8e551af91fbe3f58233005611e425f84250fdb1a4c6c847e7846606bc01584790f3212fc6d285a9035a378c0b682211d42129422280f31a461f9a2cac1af04661fac0158799098e12fc01d8e0b02b2069c77685c7001e38bc2ca8d7c8fd7000436a81038ae2040a110c6710441193e32785590a2207f23f3c94f119635c44bc47c7916e23f466488f68f773aa447d479f862a14d421342ff85fe347238eccb301f2322a14ecead194e0a72370c4bf16c918fe1dd89388c5b32cc07d8c5a8c2f161c354458988b61b8408445838c520ad22a0c3d50c590fbe31386a8806b160c01a83ef15f900d601a85410109160e25f846d0e41150602d805d1ab503ce1e780f30dd6108228bc62102f510e606580bd019a1f9a1ecc63f046f08b43dd8224842b08b411285111be5081637383d8807335f401c825083d708cc015818908f2130434f8e0b0dce0f64211825d1b16010c11b8251001e07aa101c2050436080a0fec51703fa08520ecccf9084100ee34f86a30076111c22586670056076404684391c9e08020ecc2330896150407e80851d16076438e45418cce08b2094c059045900ee09484c7007606f2267c2331b62) (ReplayFast.packedGroup 6 0x1c442fd433f874a17d42c981bb037215dc06a80a71672137c19f8816814f184c05380a51171184e40b80ad103917d61d285f50c2606d446d46138d42254c6d085fb837223022fac3a5037617d40da8da31ae220622fac233074a17d46d08e570f3638e40dc802b117517d60dd83a50d4220cc6b881b9119d0e96350897d12a206ec41881b511ce0e944ae40938246024a2f0cd5d12b90fa60ae83e88bbb25f459f8934855b0ab457945cf875a192a2cac49b0be634322b3c2df0a1115062ed85018472007a24ec1b7022511f664085a6851309441448686829702c40a5446184e22ff2200c2330a020aa21f5c6bf0ca10ce62ff8388858f19b41b2859f1b0232841cc8401058e1aca178c4a909562aca058c0b105e2254c19c8015120e1a6c4a882bf128d0ce609c81b701620ce448382f10362236c25789531e8611f219cc0b105e2127446081b111b612bc4a98139099a1d94599847c85e302c425682f1002a209448383bf1db223040d788db1aba251a178c0b108da06c424480b111b61ab44a341c79af21e6c6aa8cbb05e2226a027c04f0ec9040e2ee845a81ef241c4128ed9118102c619c846101620fac07b8103035e12ac34d8540820702c41f58339104e029c081869b12b902c61f5833901ee071c25580b10eca1bbc0d7860d09ef099c40b41c7802a06bc0e343eb8672005407b84851212134425587630eca1bd46cf8d5709ee24540d7869b07d513de2cf8d6d0f16384c4814339836203da0e3c48512be071c19c441d82ea2bba1f9c1dd045d03de1f9841d01ee005440c88d309ee029c1d9810289ef1a6c47340f7883a1a6c1f9841d0d3e06dc45a88dd076623941fc80f6883b10741f9801511a6099c40c441d87e623a420e83f311a60fcc25684150acd1076474841d1c16036c27b859f11b9159e0db88b487e7159c1f9869b090a0ecc25784cd0ec635542be85950eee171e13388308b2b12bc26687631aaa005440e890315a624222bec6270711159e1f98139095e159c34d8485099a1d946ab857c8acf1a6c2578139036e171c0158485095e13343b286ef0ace24d4466892305ce06542ca856a8b8f121409c84cd0eca1bbc3b18d9f0dc200ac2cc8567119a25744918365073a06542cac0db013216a22b3cb330e3e22ea2aec9110c1a232a252c0570ec50fce2578485094a00541d984cd07e61d9441989150e8215ec053855c87e7129400a84af090a131c2668763078e0fcc3518485095e13343b186f50e9a373402143f38dea164c3a683e51b6634841f9892a894b12bc2b3860f0eca1bbc25284af0ace160630787631b3e0ecc70580db12be0d94374839c8acf04e42b387630eca355c37785810d46395c11986f51aaa226c65d80f5036e138424285950c1a232c3018dcd1179165627085ff02ba1f0c05e88b90e9a376c48081951e7204ec09b808e8b03395c11984af0afb06dc1f5c54107d5159e25784850acb04e4266455d94e2257a2a0c485099a1ddc3b28cdd119914b612d8261047607d431485a487130ad4158815d07123ad2295cead1955107624283b30839148635586c889fb03ac13044f78ec6367c3c588dc89e335b44e844d393de3b94506401182ee05bc008801e899f0ecc3b044c58f0a1d6a1a6c4ad069a1a2a252c9150c1a06dc467449d89123b3434d89b688fb1a6c4a8426b877e09ac024447985c61af2236c1b7118111861da875282071214081444d835e239a222c9110876242a20ec7d5099903de07b88e6882f3894484441191ce3894469440d8dea010a1fac8e5087e23620f2c5f502a207921f5c8b90d9a244a1f2c5770af6244a1bcc9ab0c1a29ba1a4c4f916150ce6461860d121107ce48a8edb12bd07b60f98941087624ea0b4c1ed02d102c624284108047008c0584159877e0562039c3bf00e50cde1238752860710bc20e42bf895619fa140c2cd0d61091600a81468217016408542098cb211f2102c05f1c950726172837882b312bc12241418a56134a092c135188d040e3bb8e250afa118420b40f78cd6060c1b284ab090a1f2420887630eca1d243778d5701c628e43ad8ce9015604940a085cf0d760f32079c545066d031e2568636817b244464a89028173169c0174095844e3404116403b820608cc1558580806b189c15a4015805602e426380f7012a1aa424d866f002a00ec11980350e1606f415584fd1c160f1c3a980db018e02f434185870b0636440798533081a348a04ac015098e12fc5b286270b460ce400a869b006a131c05c80f700761e743a98ced099a1d8c3b28d551aae1b4c3a3403b846606240d782ab005a1aa42c0866f0b1600ea016c1750c4e1c9a00ac0f70466131c00a802d012a1aa427e81bc812b00b400a80f70172131c24c83cf04661c2c0de8799044214b457e80cd06d20fac26784f709e20bcc07e8236805b00d400a8753098e02e40168094817b22c44298d53113d025640c8825068e20ca016c69b097e19c41e7870b037a1e6424e84a50442375404a85c71979005607b80b90466131c0c484c1005a0564354846d1a8a07246708d7d0ee2094c2f08ea11c1602f427d80150411056611987ed07ea1c9a016c4c1017206bc0c480f7079e131c01686a90cde126c24080f31b4a03bc1a4803881e70254705402d806a1d4c26380b901ee00b422280f3011a1a1440d40f3888a))) (q (q (ReplayFast.packedGroup 6 0x36c2608d35043a07ec3b8822d061201fc383801f06c61ea20b3c189098216142638459085a091414783590cde107424f869b027e116c3b1840d1b3e12ac1c2835f06a60c8407880ef01b613040ce822d00fe007c09087a906c60e6c1ce852902ce16b466c435f83f60e5c1af8202872f07ec36b8024870b091414781a706b306242608bcb02e6107434d81af098e0d641c2858503da01cc3b08cb708b6103404a8cf91a5a0e5c7018d388b0b19bc2c24761811a157c12d82cd079616546858d3303da1ee46478d271a6e090c42c43858cde13040c4858508b10d6617b83458e6e08e412d428f898e0f241a78245035e0d145e583591e0e127c337818903ba1cdc11c8e5b05b20e14147868686b30bcc12d82cd05ee342a1a2c4c707920bcc34d824506b206bc21c841d068910e638b844504f23b6c10c4345898203c426383c901de391c21c834503f6349c65385ba868b130407884c7079210e43b883450ec11dc6260842307ae0c7c28a44398f3e36fc1adc43908450d6626383c906b60d643b0440d881a1d8a3b0c22d16a207ea3abc26904ca20720fdc1fb10351d4e13288708e8f099c45c403d826a00f410089950e8b22dc0c982e111d51d0e12d8d8d1b1614ec107473f815e321231dc2330c751cee587825a8e6b0eac4af47278472396a10cc2191195123e1df848e8e2b1c54064851519521cda267c4a912a617d426789148d931b24469472586060ec4462465f9e76183c4a743df91ce136c45a42478996116c243865e8237239440c88e70236237c46d824707bd1be637c88de8cbf197c418471b8b961c6c79d81688cbb25e432e882e8e3712a46a484cd090e25e208dc4a911ca206447383bf086a121c227845b11a61d943fb8afd0e96046c46f470d92522cfc4a946f9925a2cfc4b446f38c1e2522373cedd0c191b6617989388a5f121c257852f09951b3676a856b075609e223cc853108e213c3ce847884d7213413589e28d93237415f88e68d8f01244ee46c5890e122446646bd8912120c4c346bb930201244c5459b8b36270a358c3ab077227e2355c48709062ab2345c3bf07562132049c04d0126064a1c5ccad07162b2a304c6291a4911a623484808b9318043048a8484fb172413e41e78b76079c5a8412d844e0c7c09646858eca0c0a33fc1df1dd10e4633f89130722233233fc65d0cca19cc1df87c88ce71e3c485466584d622e232ec9110f1e232a28dc7651aae146a328cb510b762b5c653464b93723b7c5394491886a124220bc417128d031e24180c68c6f012440e46139086012441a460392262dfc4834391877e0e4477045fb8f1e20ca2fac42f12d116a61798944869b0e3c2548f031dbe20c2097c4350c020d32045c69d029204bc045459d874e3c7a2cdc435118d1636306890c8b0b32b41e780908a431cbc26888c28a2712a439242ed85da3032272c36705f20e4c17d873487a717b41e981490cca022a271c48709122692259c7170e1a2902248c60106810c76304831c891f0eac451448d841e0972194cc6918ce0ca463043dd824e386a079c0f300120dc6062858b1af90aee6c5825c841b03a477541618182123a0afc2711e1a156429a8d2481e706c448788e30d4612cc1ee8491001206dc498897311920b8452786ed0e7e1e043c889590b3e03cc65682f30ae2083449f40f392e6180c39c80df09c21ecc3808cbb01b60b844b1848d1e5a064c04c80a901e623e415d837081e7057c4b987d701ea07e40b0811f127e10f41d480f2823f02041e1811e89670f7434d8977123e24c416d872d0d4625ca248c69b12ed0e8e13885f3195a0f1467e8731024e32041d18260841b0ea410643dd8d3637344bb43a5893e34941ee83a50d0d10c617d8b04874b17c421842b7856e1b141d2448f871a0bec1b4801e840f081c2bf85850f960e4c2f1873c840f127c343899f0f9a17c42d182068863349434984ef0a250f762bf85850a250b2e2c287cc85131c6c165823105110f2e3418be4874b0b7470c43a381d2007a1b8c54707b901ae357806a867f16742cd84e483a71be43fe41c587261cf20b0c1610a42074a0e1c1c3038a1ca218cc5d505be10c218bc60912650b8e17282e311710c4616f82e5117508362a285b68237174c1e58e3c8233141c73240ad85ca0c62055ccfd0255027e0eb8d770fca04645b64055801a1c2201dc055062d002600486a3013e253400480ab105a043c48f869b12ee02b458188e3007624c417481af11923934059403b813e00244a6897301561a6c4bb80ad1606238c01d896b096618044ac8d810b3e1ec436084e3023502b604f80ab19aa20b2055c1b1013e00244a688e3036e23244ac80ab121e1a6c5818976815712442bd80ad0c1a1bcc1b8409f8d4a0022036c06d023d0156188853b04c1002619f894d12ea0024487820d119206dc133882c80130cfc4ba894d00120154416810f123e38e43cd809f12ee06bc55e88e2813f0cfc4a68055105a25d42bb810f123e38e43d18743091e027c04c8a7112b1027e6be823303b616342d08d9080ab06dc004c33f11920cfc4ba894d1ae220b40d888e30d9a1e943618a390f36367c6aa8577167202ac04f8099030619ac24787d70b5200ac4ac80db123e0d941d184b9033e0e6c09b87490346015420182e700110cfe1d285f5067e241c2bc81bb104a) (ReplayFast.packedGroup 6 0x2f2c0b681730e2a0644042865703810aee5e5816d02e601bc33181908553393c11741ff8cc20252042c25b03220b340ff83dd052900ce04280331711064612d8191054b0b3467e429d97c21842147c41f08320a3c03f8344851f08bc1b0800706fe0dca109c189045e057c0038db5036507062258285179605cc17b81908357105c4ae41a99c660c5c4bd419d8aba253a0c8c50104b505ae69e8cd7080e34b20b3c2e10912064a050c13f08b602843b241519a4a37bc130412b8a9a154c0bd40f98e860982057c9791e8e253a050c0af0142035633288cc815f355c3778f3d06b6184a050c7650dde1d8c37a84891da2038c53683fd150101d641983fd104101be0d780a100de131c0b383f9005606c406a833700ea069c1e38aef015e1a6c38d85930cba1d9421a86ef1aae0c2434e851503ba021c78788b90c062072057c4c7078e0cdc354862f015e17cc34e8e410a2902be06a84c708aa085c68e8c8f1a7a335c05382a5125101d603780a103620cdc015816707f201d434d871b0cba1d9421a8d5706123ad433f8261013714641e8841c80eb131c35481b10056131c1e3809b195a02bc03a85910b4a19fc166825e813703542638455042e026a050c1af02ce01bc05080ed02561c6c3b28d57098e1aa407880ef0056197407c843516960c240f28154825701bc050816701da131c1e3813901e200ac0fd812b0be60a74101412b87f2131c22a821705fd0286263830f01423ad415481af03621a6c07cc06f02ce1c6c3b284c302d5028626386a900de00ac0508cad0b2a02bc2c882cd05750286015806f036206bc06a816707f2131c22a8217066e0f1c04dc7b9191e029c412406f80de026c26380a101f21a7428a815103ba39040f282950be6055435440f980de06bc01580ed02ce12a41fc821706b2059c1fc8217098e115403780a1035606bc0158189061e026c57780ed01b612a4354862f027e127c22d8763081a367c09580f905b104ae24f81f901e203b406d8189059a08ec0bf85151c6206443438299025612041b183750736345c66b8d3d06161dca0c8c49f1bda17c427c819102660a4c5db419188ee0e34182835102bd05fe0ee8cdb16d9055616682750a320972050c06f01362bbc050869d05f61452090c1fb04d21d4c1fe826510d102860b383f9042e131c22a806f01da0284261869b035e04fc015828f0ca20bfc1ae855e8143059c1fc84c70d52085c22a806f01e203b4254802b027e06ac22d8763081a367c0fd849f01b60fe417f83c901420b3407cc21304ba0d8c1f840a185fe14ac1a78b508137069c037c1b102ce0fe40ce84c700de07e401581af02fe398c0d68ebb0d5218bc237809b0d3a17cc65682831c822c2c395857f02f6096c28f823904c2007c0678533045a01e422b831b00e61ee468b8cb70f56323a04dc17f00de06bc0158eb5035a11cc0b38e630312307c16c823907f2085c75d813f08b61d9437784c708aa1aa40fc82610b321694299853b063e08b406781a90d060a6409a815502420284244819301360b1417082c110e102861fc821708b61d8c37a843913561d7c4d4409b8912064407c809b014232d40e08cb083531c841a883c882ff01bc0d7802b02ce0fe40c484c708160c3456d8eb50352033c60f867f02fe1a6c2c78e8908ee098420ecc9f1e4614620bfc67f03121aa4317866f0be60b6414c8789029201c4107817f02be085457b440b84e2371c12d826104721b6c2b741a982ce0fe410b815d035e00ac25481a906b31a6c4df8359099506a60b383f9042e12a409f845b0ec610343a7841d035220a4417840b106510761fc821708b61d8c3a786f50952107421cc3fd119d10764d389ab081626a20d4c3f9042e116c3b1874f09523b6c4858915081624420afc54d045901be0af84c7005601bc73186a91d6a1652037c02b02be0624263806f04e216543548df9042101be20e816707f200ac0af8f1902fe06bc63e8b930952131c037825b0352290479e82cd099616543b286a902d705ac1cb8650883b057c2638e80872f3c345d5416b86be136c0b5886686bf266c4c982bf131905ae377835e82bf05ac577816b1cc6057c0b383f9042e131c22a862f027e34f466b841d080e00ec696416b80560e5c0d7816b1c361b5c75e439782ce0fe401581af072d057e1cf84c702be398c1e4841d835e00ac17b841d01062e1407e82cd188d10760d784c70056059c1fc821708b61d94377845504b60984166823919fe311c0678d27026a30f479e874482bf059c01583f9042e131c22a81af072e09c40af81711a1614ac6998d27187a206a1cbc30d1d6a342a1c8c6ef1dc2136c489435f9dc2136c51541e38dae078a1adc0e31e5a21ba110c6d70401059e0d881670162051a0b3c147048a131c0b3835b06be03bc35483cf03121264272822086b7059c263835b0d5212641e7818904420da417d8736870b1464567435b82ce06bc122835a86bf06bc1adc439027e0d6a1aec65106ba193a147c439051d0d6e22d83598eca355c184c3911062197441482e319990a3e28d845a843b0da439b416783121304122828f06b203c42c2841d0d3606bc21c813f08b61d8c2068d9f02ce069c184821d1b7a109c29a835a843b34740788d35043a02540fd4309834e130424f866f06121e7c375835a861334740d380f101de)) (q (ReplayFast.packedGroup 6 0x3ee2d38efd003e066c2e68eab0132057407d879d0e0603f408440fb82e203ec257845b0b121d8c3b280dd1aaa355c35581a1043e0b1433e8a9682e3099c469416d898e1164090c3530459046e38180fd899625843b282c505ce355c3c640fb81fe0eb43558ed2810b1a2c07e810908b618b425587631b3e0e7404280fb18d60a8c62940ef898e00840de80c90e16016c08d80ef0e2e1eec1318444823709c41088c470472379c23e410b8042046a077c05b0d361d5c077410988f2215207ec26b141103be010885f08b61d8c3b28d551aae031c257881b01de068c1738a1f009228f2077c0dd144a14bc52940c78d8e273a02dc4c7061e031c02d8021037a1c2c06481511baa03ba063c05b098e00840de80c7022503c66ea801f1b3608e43bc40c79e52085c37c81a90dba010e6aa86f5008603c46c0810880b7008426386a901fa031c010805b098e03f40c3830f0192375407780db027e116c3b18d550dea010c07881091136237c4728f0b11ad04264748ad3126d03be76385011c41031e75784b3051a357413c40a193aa13c44ef408d9cae23fa02dc021098e016c0de80c919521dd4577405b84c203f465480c9098e1aa42cc810b01de096c11d8cfb011a0f8477e807900ba016c050408d80ce131c35480210be2178c3da808d027e016c22d80b90ec61da404c86f50dbe010c078810901ba237c04288e5018e23a2077c4c70d5203f42cc810b019203ba085c0211d5e12cc146868f0f6609e438081f081df131c354849f01de3ad468640ef898e1aa401085f10e2607a409f845b0ec6355437a80430b7603ba07ec02119e503c640c874d106503be468881b03e223fa050c4590e62109a046c25b03ba0b3410782270a760a4c2138eab08b2007c045c07903ba08b2042c26713c10086015802080cb01dc032407189121214460406f9ac21d92018c4ad05e100860d88085004202c419b85cb071e12a426687651aae06bc03881aa804306bc03780310bda0284077806f0062028426382fb0042023434f80850115028613983d281170bec28a8eb505f617b40c4867f183e0a6414b858f0bb608e4067801f1d122bdc23885a50d6a2e4c07840218bda0624260844705e6022c0108515043a3032046c03101420232077c18904e205c41e2829719fa1502050c2cd1e320bec28a825a811b01bc01885ed05f22c22042c6a300dd01c62e584cd0eca1d0407b80a707ca1daa019c033122900c60d880308067254c3bb897c806300c4019823303ae35dc56f8250806701bc34f8031021600cc19b80b10a2601c4046812101fa131c1e380a101de18cc77e80f7014e2c4404240a180e2096a046c031006601bc2e685e90b9613343b187650dea355c050825b1a4a005c32c831e80e3042c01980b10a26131c1e3833700de00c411d816d161e077c1118591011a1a7c038408d84b2150a038c23b006600c403783370162144c0b68b0f03be16440858223059a0a6411c84c704c21694189853900e219a40d6842d08a6119c22d80791e7e1d942d3808c82db08ec019806f0b9a17a429f85cb099a1d8c3b286f51aae02860b9803301620e3c2e580751e5e06bc0e0408580660cdc058806f031206bc3518e21028e03dc04280a70141042e03780330062042c2aa8ddc8217399c11740f18a9608b2018c033066e02c4263828f01de03c41e3851300622f645a58f271dfa38bc20081fb01ee029c645821b187500c601980b1051e144c26383c701e20cdc037829d0216329c018816d010e17342f485cb0b2613347878765120e244c6ab83e50cf10a76019829d1cce3c1214ec03301620a3c28984c7078e0cdc03785e90b9613343b187651b3e355c01586610b2606ac2a180db0b321e2c5a888f2851f00cc037828f1e4e0a7412f83070d3e362a14ece67161d0a3e14782a504b50a3e01980b1098e01bc28983c7066e06242f485cb071e13343b186f5051e09c460f853e851f17a4186825b1cc60b3411980751a661cfc7878e67010d084e1938d30840731d4621840718c507fe11682270102393a03dc07b07e50776130825b0a66083a0e0c34d119905ce2f585df0cae0e120b6cca7171100ce0d88032812b1bd41fe892c806701bc01981af04e2062460f853f078a33f406c8aee80eb240c1fe89148047310c64d802318fd00ce037869f035e0254263803307f2114c254806f00561a8c04282470ec61d9437a808d04e63ad40d38515007604fc1e48d2d19ae101c03a8d3d03f6195c32d822d024307745c440d584461cea04ac1af006612a4037802b0d46021412387630eca1bd404682731d6a1454090855500fe08b2046c08d102e136c418408d87220352042c3f9085e3c0c4628673105101d61348074806701bc2638245028e00cc07881a7027e02141e4808d02da196c04a416d81e2025433387d8811b07ec0468202810b03c407784c10312021432b865b02da08b403f8b4b183e0a720b6c1fb0dfe2d42042c44b050a0bdc28a403380de051c5e58173057602140b681c10cae00cc0378147057602145e5817302da070432d82a8838327640ff86690a9615440c8c20f04b505b60378147057602145e584c1031215541478147027e01bc12282bb010a155438a86a3137e27642a78669042601fc39b8eeb0b3205b425684d912063d0c49a416d92fa24542fd88ce810b) (ReplayFast.packedGroup 6 0x8b416c8c1f0482096439086991d3a04d40468ed5058a0b9c0c988bc811b00841ef4045807a000c02b81550042004434d81b7137e01e43b282610b4607fc2ab811f0132011404688cb117a231406888c6811b1bbc26d8f2d122501e6392876f0995015e0108003007a131c008869b036e115402b808d0222143c03c408d802200f4263802100061a6c0db805708aa098412d8697059a0e5c5f682f51a5602ec7488d2680af0084263845502aa2c242e68eb70ab2015c03ccd270175015e65581e300ad00f600181b70022008401e80791a4a2bbc0a8864901b2328c71d83c480f309c457786491a1501b63248c46807b131c3548073000600f403c808d02220204036408d807a004431784c70d52000c0db830f00f6393c112407b80e6127c033815f09de05ec27c8275069202ac14c4079807a131c3548073000601ec1168081060900f62638003036e00440108455007a33fc13080db022201e436b81fd03521df201ec03d002218bc263845503c623dc241824d0756066201ec011098e1aa40398003036e0e7c1e1811d022a00f4116806d9be6098201ec45b0eca1bbc3b186f5098e008422a855f1a4e02840468e4f060a00f45b640459aae1bbc35d80e311cd0046263830f0006004403686e10e0a379c0b78177008a3882036c011098e010c001802100da035c22c8181008606dc25f820700f608b40888077022e0f9c3938b4b003e0f5c210842308be3a7206bc06d0022000c040822d0aa605540368003098e0c3c0088207010208b42a98043097e032430e83d501ae0cf421040d780da000c0408120819317dc0d98b231d620a5a036c011098e081c00181b7004201b422c855f03c602ee4df88d1095e146c265406d85ea00842638011000606dc01d8043097e022c65e851907aa1094036845881171a4c30e848c80db008401d84bf197a14641ea8425067610aa02bc35f026a2ca447e40438b46188c65e4011898e1aa40398003061e010c00880570a5a182408885570459015e1388073093e343402b85e3022a34943148190802309c4039849f0786015c033860915de0834277801080af09c4039849f036e0f2c68685e31a4a18a40d9818b08fe0e3470d8646808b03040024043808a131c35480730086015c0368df304ba05fc182406d898e000c022804300ae1aa4039807b0609015e010855f03c63cac47b823f0ec61bd4050805711fd010e26386a900e6127c00181b7061e0084021808102be019c27784f902f61cf42ff8c9900f1019e040815f078636346d785a5041e0d9c1c682f7021a02dc045804b1609010e02284c70d5201cc00181b7004200ec0218067084e3acc36b85ba80cf0c542ac81e2808b000c263845907861aa4039849f036e0c3c01080670102057c02284ef0b8a13e40bd857104ea0a44000840f0b6a18842ff806d01b601e603c80bb0e7225a205dc6bd09a6283a03cc48300f21ce476a808585ce24da03cc7d5047e1d8c20686f500f23ccc6c089f680f3360450c40458102057c6c68daf0b4a083c1b389bd0c620bdc08680b7045e022c0228b0480cf131c22c86a900e6000c0338271036e0bdc6858aee80e7139c27482ca80cf131c22c80431c120d4c11040438042131c354849f1e5623dc11f87630eca1bd43a580a1011a0b3468685cd05ee04941f1403b9ca6342c166836b04b5008e02187628007008c2638021037a2b2c385830f07161aa403381470952000c5208ea3086a113c4bc400384fe008c26380210e1606f4565814f061e0e2c3548067017603240c783db010a07e406b8079079201cc22b803b1a5a345c6628f010e1e1b8c00140d7803e104c34e8e0f02f901e603c822d02be154c0aa81b30bca1e52042c023098e008438581bd15960c3c1c586a900ce0a0412e82f90135019e1e784bf1cdd016e28c8cbc8047016c263870b00421a6c0de80c900a6008c02ec44504ce1c5a029c2711c1e08446928aef0472179c74e40238042019c26380ef037a0324250805b004600846ea84c70e1619c40298059003e03c411c869704b9014e01084c70d36051c06d808502fa115438581bd0ce208b411280d703be055460f82d90482096407d8053045a131c22a802102fa03ec10481f9025616e402e8c5d18aa31c46218c7318de0a84282814081f7017410140858e0604246fa8ed280bb041c22d87631aaa042c3fe82671205008e2638021037a32a4033817d028e115407780c900b61a6c130825b193e0b34011808500f201741e4807302d5021600f85a71dfa04cc2e08b228047016c13085a10d2e019c64f802102fa051c263845501de07e40de818f0d361c2c1b68215045a0c840958085032e30f46fa8022810b096c16682610b3212a4250802103360a642e68df106c60ddc0428ec10e06132c40e87630eca35546ab87fd1e5e2222033c05b01de131c01081bd01921c2c033816d02e6139c384823680cf03f402d80ef098e00840de80c909421a6c3858ca9097e0084263826104b6168434982cd0236019c07d807900ba185a07dc02101f5046e3498599097e0854116855302560f540e28df1084a10842e6836302ba0d0c0428ec1095e046a07ec05b01de131c385845901fa05ce0b685530efd05b63388155183e0b641c98259197903f62638021037a32a422c80ef0192128402d869b04b60b340b6806700f2)))) (q (q (q (ReplayFast.packedGroup 6 0x25c2ae407992a601e44a740c3886a3cec3b186f51bb2233c061891482431ab448d4097812e030a08dc0b1000606c446d88e111aa12a438f88e702361a6c474411b8362236c05888e10952183c3b287631b3e1bd41d98485058e237208cc10d12a5045e05880f90e3e25ba086c71f12f9042e21a88ca81c31a4c21240df811e0e5407080df0e921ae420285bd079901962498064821307e40f340fd8932058207dc337001103e6058894a81e313ac08c40ef82720022075c1ed087903a62e5800881b304c413e40d7834e382a06ac4a90b9d034e1da8ed716fd034637e81c6815303444574093857209bc1458ad28093012404980a881930b7406440d19db62ad2064c483027a01ba063c0c70486321a063c2c31a11024e049879a80df12bc03784ca818712bc24286e681770d5c181408d876a023205cc26f0572069205bc1c90ec902ae2a2804c815312bc244809b0995013624484af09961d943778167026e3cb404e80a90ece1afc3b4878305ce087c15c856b009a195432987590d6e175c2e88605067e1d542b985b6814303840b18ed281371d8c6aa8cbb0eca1bbc24482e102ce3cb4054812300a735540c2866d05d6070c02940978dda024e6aa86f507fe32ea046c6350999022e76684a9136a158c4d94081877e0202028cd730dde1d9421d8051049102160fb879a81030eac43b407d84de0ae415b407b8f361e946aa86c30342355433581850346070c0494043886a010a03cc2eb092101de1d983b680cb0b943778d571702064a029c6ad1976023c44d404385ce05940ad845d12c100f61d680dd0ad500ce25787d4804f121c24489c8804305941d9821e800700ac001401d8ce22cb4062801d1e6e1e6200ec0c5008a18ec021801e8023238421988d88007000c34f80030066004401080270952019401e80530b9602c403b81b70a460cdc03c821f003901de00180330022008401384a900ca00f42678b3f003a09c4159876306061bca00ec4a90e1a0074481403d8952254401e846480cb236c473801d11a50046001803300a601940088077093a06dc010807b095e09c434f8d250bfe0abc0ae8e3f122a113c419407b890e12bc03c813f1e86087c4814079895e05946fa844f120501de24e81b7095e00f43b1824700e73c0c21982f3128500f66aa87fd126a09c434f82b312f9004602981b700ca00cc001869f17d2004401e406785d60212008c487095e04fc7a184cd122a1d946ab8049002100f64b3897d090600f2032c03300421b22029c0330042000c34f86c50d92014c48a805b8d5a2422029c0210d92014c4be82bf12bd014e36286ad00a60b8c024879b1aae0bbc527892a80a71b1401ec6ad12b900ce35180028023242c48484830d59000e00180110b96008401380230eca355c3b18d55005e1ff401e827109520acc02980330766254a029c0030022172c010802700461d946ab87631aaa00bc3fe803d09521b4a01ec9291206389449a402f8822236a013c0b111c2252c486802712dd008e254865e8023000c058802100221a6c794802f036e01c42b280b11e521d8c3b286ef004636cc4a988cf082a2452017c01104e2000c33780b10042131c0a58337037a1c2c2308e21042e115411c845b0ec61d3c01e82af1a4a2d640ae85ff01a60754017882919be179c61e403d894609c46928cd31a1a02e436d8ec704c1004600180b100421a6c7948011036e00f4307894b0e1a236a01ec7630eca355437a86ef004600ec0d4870d0ffa13841bc403b8162252c2c688c68047236c45a860d11a5004600180b10042131c0de8011049612ca008c0030042052c0d483370046116a001c0030022131c187803b007a09c40298d2515de383c33f82ad00af03ac228405384e2011478c8d250d26187c3128c810182001400f81e5036500f62638003002200ec3548d2507462bba01dc4c70006004401d803d0e55011611c80e906d202dc04b404381d63ad201dc00300220084263804302fa1a7401d804500a601e404d4053841a13f417d801e808b004417c8044809712a43b74045898e00840018011008605f401d869b01360bcc22b855f008a055458440458042030c2e680451a4e0444130404585aa0d7c0e584cb0ec61d946aa8d57018e33a452e87fd147900ee34e830f0d5232b42f9803b0ae2165467e8299052e00042ed8239003e03ac07c80648087131c0018011007b00f417c804301163b2c02d403d861e1aa465685f30ae215fc000803b0b2a33f414c82d9029208e400f80eb00ee0a6a01dccad0ae200041668eb501d203ac2184011802200ec10b803d0c4e349201ec0211d5e3734146403b80420044757844503da085c263830f000600ec040803d040e09e40db8043137e08b42a9804b05ce011416682750a32097c06d86cc808b085c25f80211d5e10b406480450c3a0f54346404b857e24d2022c9bf0756087a01ec1ed0102008475784c7061e1aa414681b7093e01cc033807b0bfe326439c403b83da085c21684c70f7600ec25f82f5175600f201dc6a9036e01cc01d827b007b2d442dd807d03d100460088003004200f40228271074a34945778c9f0c9232040258052808b000c02b804500f3077c11382250a1a044406a404580420044001803d098e015c34d81b7137e01e43b286ef061e055402280db01d60454088810d08a2) (ReplayFast.packedGroup 6 0x13642cf8908815300f405480d9035e00ba066c015015200f400180d901ea09141df80cd1246245c24382e90639033606c80f5048a02a401e84ad077e044c066813105be3614284413181b203d412280a9004e17742264113895a03a426687630dea0ff449a871f1251005606c803d095a02a400a81af0d923574484844f12b900be2f088e6802b00bc06c80f5002a04361198afd019a35f4127800704b636443f48144805f043405480e9007a12b406c80f501f613343b28d57005e03a425680f501f613343b28d571aba06aa086c0d901ea03ec05480e9007a000c086834b0261043611980a901d200f425680d901ea03ec26687631cae06bc473871f11b500be0d7802e815306bc08680a90d46036401e80030272044c46a413981b212dc01e826711a6357449589091cda256a098c1af11a9044e6ae891a821b02a40d780d9096e04c401e40a98d46043406c80f50162044c07d803d035e02a459f81e1126502a646d88e501523bfc46b410d835e036407a80fb007a0434098cdcd02e1043606c80f50162044c01e8233021a236c47284851ac604ba086c1e1068e253a01ec0270cea0364257810d004e25f401e844f122900f60138003124a04344be82df007a03641198a230ae20efc711410d81b2009c01e84b704ce245201ec4af004e000c4928953021a009c06c80f50162044c4a98485095e0ed426687630eca367c24280270d4625ec01e895e81b306dc0138833035e206406c8831090e1ab441340d98d4606dc02780d9104e04c441580b1035e206409f874d0f661cbc22d82f31df104c641780f98c02209c09f84a71a9103664148827035e120c356881881ab173419640d3919a35cc4b340b3848a07ca010c027004219dc058838f0952121c55187b701a62702025c04b1ae502360598027004202c44678953106600c404640b3804e122424289b6815f009c46740a9886a239204bc02712fa249475c897a80f3009c03c4091804e122424189c08103009c474404f804e20ca026c48700e2134436c895480971bbc342404391720144485403d830a12a406e803d01aa0d941d082c908061aca013c02700e206c40db804d018a08cc00e869b04aa15c434f804311aa248c48d84af062214c2021c02700e2013406280811e6e19c411982d904da093c0e682550ae21a6c0db86c50086232c46688bd05720b7c2ea86808087009c03881b7009a1a6c0d880c5046609542b8808100863cdc33882d9003a036416e804b097e0242025c04b12de14c44ab40438952013c09880970c16010a040c63d028d013634d869f009a000c4808923057e246a026c02700e206dc02683b9075624e44ad88c305e601444aa404f875603e2026c02703621b24257804f004e01c40d886c9095e06dc36284cd0ec63554040814112261f744bc895d119a0bcc4a1843f0a8a01342be893481030204486896f057e255a040c0270362012c01381b703621b2436284cd009e1d8c0218d550da6025a013c0a90d3600ac05781af004e02a400a838f0952020427184cd0eca248c59988ba815f000c34d8027015208cc40f80af1246235448d80dd02b215c42bb8a23123102be01380a9010200541c784a909c613343b187651aaa248c59989830ffa1b4c4d040a98d3602a4013814b0006248c480878f035e22ea054c69b004e000c4918901103e125446a40278d36009a045c0a914fd009e34f80af035e055412284a9015e005409c80271d9a0cdc0a487650dde02cc4bc82df1e8e2ccc04540b3837e02cc09840278952050c01383bf099a1d944bc8b331195050e119814303121e64261827f0ce2131c0df83bf1a921d9437786c50262050479c8195093204d404c81db028e170c06c846882ab04e405781af0d8a04cc0a8815512b63b6c48841559af217543d28b270e5e1344484415192263b6c4ae41398d3604e20a7c175006904e634f8139029720740a78830815f1a6c34f814b048a12a40a880e901f613343b18d5502aa0b7c0df80ae82ab12a447380430da624d20a8ccf30296005412280cd009635f409f85710d3e18f40a380970ace010a0a5c69f029605441df804f095e1b22027c4871e861334027891082a320740a7c2bf104d052e2e38912816702cc4a8414989523cec0b484cc828f08cc6be8f370fc504e600a8139071d0506466897900a2259a09cc831037e20ba099c6c5102e233446583ed118504c646681bf11950496001881e82473b446b98a7682371bbc0ca40e58222039208cc13d11ed045e231839881df1cac10b40c3886616a42fa404391ce010c4bc4097926606fc49a40718162046c2578071012e030c23680c300e22544074811b095e03bc2668f430eca2ccc48340c3800601c408d84af0186248c7a381b70621030e010869f036e046c257871f00e203a401187631b3e030c367895c81f3256c0df895c8043046c0108071095e02c404bc003022e2472010c00300e203a408d84af012e246449280210c1e245c6d98762812f01c408d84af023206dc038811b01ea025c4a888c1009236844834097895e025c38f80c3919a10544894097895e08cc72b846480f325f40df897a80e31a6c351811b095e02c403880f912e212943074071823601c403c8953023612bc2c0407180e2046c0118763157a01e2038c1b700e101e60db807100f2030c4bd88cb1222)) (q (ReplayFast.packedGroup 6 0x12bc010801900e20054013803f015e122406484cb0eca25f44b48d570076126404b81c912e100fe257807101ea009c1b880bb09120b74064806f099604d409d81370ec61d9449b87e100ce24544b48d550dde3b544b087fd032a023c4b8817905e61cd44bd80ab1289008600c80f5004212b401f818309120b7426587630eca1bbc0ca8f391ae604ec09b806b00ee06c403cc07111ce08ac2b880430d9101de351801900e20dc407a8021095a00fc0c1848905ba132c3b187650dde06546b98f39027604dc03587690f0606c403ac07111be234c47282f311ba2364358859f0a8a090c2db406b8dea355433682eb113632ec34784e10386037a021c0c51af900a600a8028807f006401080150362373445a4029836222d2010c01901760084014807109321224013897d007625c417984ff12be251401984ed099602dc4bd403b8912009c1d887650dde355c0ca877b0eba02642b88d7d122900a605d80290031008601d8019017600a4038837105ba1224013897109fe257c474803300de132c09a87630ece05e41798d550d7e25ec4a283a70a8a008419c864c8043127c2e68287004100ee00c80bb00e20dc416e8489053e03d401383f909520ec43f0891503621d8c3b288e91aaa1bbc0378195027604dc04e86a30e6a257c05086af04ca1c3c03581ef071237bc13081150222314a014c043004e25a44b880c909fe23a2010c6870d960e040434019804200a40408077095a006424484cb0ec61d9437a86ef1aae00fc065875b00ea0e3c01d8499039202f44174075804e0ff403a8ee1104100fe256848909961d8c37a8831126a3b7c1fe82451225006603b84ad004200a400a8053090e0b7c11584cb0ae21d943778d570cfa173403c8245071e00ec24c808d088e2f74365803f02a600640678015018e22e2046c4ad00a6121c04840798052020403b8053090e12b426587630dea00540984077804200a401380bb0912025403c80cb00ee0e3c05883cf088e126405687650ad2132a040c02900420054263808d0912028c04084ad09961d943778d57032a03340658235014e034c76f890705e61b2c48283bb1b31034e6ab8636819b122425684cb0eca1bbc0ca8099002a131c41886451dbe25444898233028e1864066825a81030084014808d0146122404a80cb00ee0e3c05883cf088e126477b80ad1bfe0202065c2450a4a0ec2051c2dd0912028c03c84ad0456132c2b887650dde355c0ca875b013220bc6be80bd9dbe244203cc079048a009c419897b1a362452051c489012a12b426587630eca1bd43778195106225e40518913048a1ba43af4095804e25f2046c08d05be02ec115804701ae005433240478ae2005426380470aee2302048c4cb0eca355c3ad8015119502360148053802a2332023c429008d00a604684ad00521a8c029848909961d8c3b286f50dde065404c876d1dbe191405e82451afa0ff42c5892880a71a8c0298015117a232c64a86e50f65014e00a8f3d0f9d00a604684ad0042025424482dd09961d9437781951e7200a409b80530c8a12b476f848909961d8c6cf86f50d46126c3378015098e032c1df80d3121a0f3c38581bd09822f0448480910901034e48886011b022422065c489002a131c122804b01f6253c097859f128d014e351882f095a132c3b18d9f093619bc0298819031203e441583cf09822f04240813f0122209a04ac0210d46035c04684ad093619bc00a88cb077e116c3b186f51b3e025446383cf015206242608bc10902230c048c0db06c6024204ac0150c02360446140918b3e0e72046c0bb01221a8c04a8015004e09141d881a9011a24dc4bd876719c20ae41f540918176024404ac489004e20cc48a83bf0205024600a84c70096023203bc027095220cc76f8914809719bc2c58047812206f2010c015004226fc02584ad09961d94377807705ba065479c8d730132034c023822b0f2e15c46be890a80ef0054010804b00ee2312048c189046635f416c80cb04ee14547054077802a26fc25684cb0eca1bbc1c380d28097008405d804301221bdc3d380270aea25f2010c077095a00840258123048a005404a84831e7a269c17486410ec61bd4650864a812b01dc010804b095a048c00a88bd1dca044a025c0d900960ec404a876281b3005406c876302731bd4098c3fd1179036600a83030c8220f2010c077095a008406c8123848a005424484cb0eca1bbc79c8d73008e3b7c48540d98042035c12280d882271a8c46540d7802a205a010c3f900ee12b40108113009620a476f80d71215044e01083f901ae005440b80d9802a1d1a06bc015004e131c11986a319c23b8c12d888f019b16c415a4043804e010a03bc02700ee1bbc3b2848f08b501de03b80bb0123091400a8091004e048c41940bb802a02ba03bc015004e233c021c04b12d1008600a80b1135e010c1c784a909961d94377802101620e3c00a80d30176231441486451291008600a80270f7a02ec0104043807a00544d784ad09961d94377804300770054122803a808700544d7803d095a132c3b186f507fa010c45e88210c8a24a2021c6a301f600544d7803d095a132c3b286ef019a067407b804300ee13da066c015007a26bc25684cb0ec61bd405480d706a902a600a8cf2807b023400ac0cd002a00f425680d9077e02a4243844f1206) (ReplayFast.packedGroup 6 0xa5c12d856d0d52147428340698d26000c30d86a880af09c40d880070376000c64083ef1c69001e0d8802b1a4a001c29c8261022214d4034400784e2349414c85bf17da001c0d9820f00ae096a034c2710c522bbc116806c80c7082c3bd406180be0c94636405f80b2016c197832318c9016e1998331042501661948c67066a0cac697405189261322026c00300dd00de2cf8028806702143ae402380b6073c043401380a215ec2bc803707c20132005c0110061000606d81890002015c00586d51e6e004c034869b0d4a008c0468d530065004e0008f370ae2156c20d400b8016015c368818b030e063400f8c7d05a6004c2b0825d00c2017c0fc8475059e11ec0c481bd0d4a0abc09484dd0d4e1a846f9842306420e3c64f81a9014e305c5b88bb900c62fc2005c057000215c41698187031206f435082290016097402c8d8b0056135202cc1870016016463e86d501ce206c3fd8f10814f2ef45e283fb17a9001e1688007052902961338094813f031404f40a38022022a050c4930631000e00180f2813b000c2fc409b8006262204bc00311c50256001890e8123000c4b1408f800627a2046c00310a1022e001891e810f000c546408180062a4203cc0030fad01de001896a80eb000c4984073800625da038c003119101be001897480d7000c4b9405d800624fa02dc00314f9014e00188f880a3000c514404d8006298a024c0031361011e00189a2807f000c4e3403b8006266201bc003149500ce001889c8063000c416402980062562013c0031409008e00188ac80430bac25d80370f5a1bec27081a10bfe0fa200dc4b10d221ebc3d887510d82045c20440098006002200cc4bf01c1005606e80b88023043c001c003002a06c400c801111aa004400d848902410056010801b002a00a4008878f1201008600c801b002a014401440158022248c00c84ad00360044014802100521a8c00c84ad003612240088015098e0914011804b0b1601ac2e48d7d09960d0404c82d6804712240088023123224843b280a5004d00a60088124804f1bbc31c849080430df4480401b8022005445d4019804e2494008c033005238b4244802100e20064216803b09320bcc00883cf015a1d94026801b095a0ee4266401b804e13444af401180e2009c018801108660ee400d860b007a2432008c03f01ea24f40d8801100923684482403f804e3cd201dc033005238b40108955004e25a4256807107560afc305803d121500a6019802100521224013897d12ba1ab40d888e6806700a40108053004e005446784ad05be01c4019803b117e0ee400d8509117200f62b8804280770bcc0384033890e005446287190a421e92010c0290032008401984ad007600f4244804700b600fc1c7805d09320bcc0e4876508d618fc266405d807e0914716890b1db6255201fc433095a014401f82f30f1e2412028c489095a0efc028405b807a00640148021006600ec0238e2d095a016c1c784891052126417981c910461674413405b87f23c54027c2f31051011e4188047048a0542023c3f900e500f601984ad0052014c06b803d048a005422788b8807b0b7c24384ad002a113c1df8509117213343b18047027100ee01980290076013c322803d01d212b400a80fb01ee014629284cc809f00a4019803b007a12b438f8824807b25443228830807712b400a88cd0e3e2302019c019004e00f405d804f0166009c061402180520064216803b09120084256803300a2016c122838f00ba12641e7808b05e602b477c8765099a11ac1dd8a9c80b70fe40774051807600840198051086a10fc122805b00de0bcc2ea8ef9164e2412037c1511061016e00a81411052242c0a68b26806702c4019838e807700540994033948210d4322894e80531a8c00c802900e200ec037848906e2009c0d8803300ea016c17983f5091203d404d86ad099a0ee449c405b80b6234a03ac02705e63102037c489004e0a340d88eaf0d5a09e201dc015003200a401d807080531a8c014403f885e242c1be882880530064014803f09120084035824500ba12b41228077079e01d424f84890cde10b405481890982120409f836706d213343b286ef1e7204d41fb82fb09e61cdc28a84fb050a14f46ad406b804e0fe421a81a9148224cc1df8d58807f0054085803f00770864465843f05e622fa014c66f003210b401484ad007609140378075093e01dc02e828300d501de415837d1d4501d605880fb10563b64486406f807619bc00c842d002a086424d803f0506166c035c3cf015206240ba84c1090239cc1b386290a2d00fe05888c6807700a42568019002a131c1fc84351482232c322837d129e012c488402980320086013828d18820bcc01e40198032008401d803f0cda12b4014818309120b74265876300de01ac174826f1c2e1ca42cc823111de01e2037c029091200fc25684cb0eca1bbc6b981950ed21e0c3b182dd030619b401d8021003201c41b8806b05d209bc70b87290b3208c447786a300e901ae0d888d6805300ec0148018807f006401d8027036223a201dc021003203d401d806b007e03d403582eb095e005445e86c5119a132c70b8ed505be1d8c2cc80db18360a9a035c4af030a122416e80c900de132c09d81370ec61d94035811a807f006401d802100e20dc400a88bd11720b6c39681128077))) (q (q (ReplayFast.packedGroup 6 0xc200bc07100ae01d400f80170129007e000800500de00cc014401780020014037849305ca015c0038097002e15c401b84c8802f00240008043006100460008040800f00040d88030800300a40008097000e01bc34d8010800f00a40008097000e00466ae8072800f029434f806b047a005c03a8011000d005e00080090146175416f809700522b4c04986fb026a355c57e8d7900e10006000869b002d000600181af014609fc000802f079e002424c807105ba060c03a84c1031200a4039866d05d235b43d68d5704ce0254281801f000200bc1e78009093201c403786a919d2111c06a87c0803f09bc00486a30b160a2415c806a8023000c01280f50d521b841878011035e061c6f385a105b20aac28c803502ee3ad4102800d03b600f4016801f0a1e01a201ec0f507920bd41e3402d81ea00fc3848083025604b4113804b039a16cc12b40258d4a06bc01e400b8a1e363a000c00b000200b400a4001804a1aa40d7802500020052012c00b0f8a0052005c00b03d60052005c1af036201c40058025009e0054037869b0001013e33b809d1651012e64681051a4200241e082671afa0252023c5d50989011659b8cc8807b00f4022869b012e373401340458d361a8c023808b012e025416d802700d61cb403a403d896e0022017c02f00d601c403a80910de2022a017c6a300e202440458e2d00dd005e26186710312002400182ed002e06c40d780710122002c716808a802f06d40374015800606e40da80151186237400b89090d4a2574350801b9b42009a00bc00300be000c00a89570372230c00b895d0eba124c3cd87a50dea1b0c1fe8ed11256003c41340178d4a000a00ac003002a005c0da81b90036017c2bc823d05c6167c133881900a2205a00dc0030d42000c00b81b5004e1a9401740178376000a00ac0030376000c0da81b90012005400b86a5071e1a9c01e8819102e20bc41880bf009e006a01ec003036a06e435386a5071e167c6ae88b511ca239c2cb875e802f20746ae88d2802b017c001c01700ea000c0378015012a01dc2bc803d012e029401881b700e2074c3bd403d8af206bc0d880710e2200c200bc015012a003c0224003802a02540018044802b00a403b8009002a01bc023849f00061a6c2c586a3011601cc035859f0cda016c3af81af0f5a01c40c182dd002e01d4174826f05720a2200bc00900de1a6c039800300b606bc025401580ee005400b803d001e01d201ec009036e01c403983fd0f5a355c01e877a802f00a400a807300b600c433b80090d52018400b826900a5018600a80730052016c0d780710b5601d202dc0311aba025a00ac677047a01dc01480090d12015c033803100160054030810d00e10056344805700d601d430380310012022c2ea82b9002a025c0d7807100fa1e4c04882f300b5019e344805700d601dc0db81b100e2025c0078075003a022c6bc8723096901860c780070d51017e3508026805f00bc41840578d3e009a022c2670061009e013891500ae099c4194027804e15c402288e9001201cc352897d0372233c3bd879b1aaa06ec419895f097203740d18b39033e019c04c815d028e364429c82b480af06ec0394045836a01ca013c0730d4a25f40dc88cf1afa026407186f70f4e33a403986a512fa1a9c015897b0baa249200bce0b00ae005c129831f0a961cca00dc05b008a009c17586010b3e006a013c3a9004d01761de802680b710dc01340598a8a009a02bc4f501e10136249807a809339cc1e781d8808f000c00540458616009a020c1b7006100fe01f8c5b020a30e201fc1070202322a01cc71d01fe041463c401386c2004c013c05d036a017446c8039004e152441140398d422512013c1bb00b90096038808b027a0242003c025012a025c0038e0a804b03d41b7402381420342000c0011781007600e8008800b000c0184001800200142d88a310556009402580390b0e160c011825c804b00142d88a31004a009c00280250b6200043378a311c420424029402799fe0972012c005004a0b3413b825d037a371c3498515063e362c6c7807f00820892012c0050b620aba003c69f029e03b40c485b100462b3c51880068047327c15a401380b2017c02d806118c5003e0dd8004800f0974155862a800b06dc0078073000e1eb40d880050bfe13846c08026800f004c1198e1106020aac0268005000e355c011804705be38e402480430ae21ccc33d86190baa00fa011cb330099004e0d88005001e01342ff8057012d003e00286950d26189c30a800f0026001c0228d910dae014c100811d01ca009401185470b5e34a2022cbab0a16370402240698d96089a02bc071012a01cc044875c8027001c0078013003f022c02982bd00d5004e00381b1012e013400285ff0c2a022c0db807100e6354470e400f8362025c0078dcd00e5003e0028c4f0c4a383c349811104ba08b41128511041d001676181f51c2207d4004801f001e030400282ab0026096a022c0530077099404a4013803e003c02281bb000606c42cc81b7000e045408882b502ba1b2c1128d3b01fa055c17b82fd1b2a17bc2fe8109002600ec02b811903a101160dd81b10b3208cc05a81db1c1617bc06d8097189601ca00fc2b104ee007c022800880af023c2458080800f349400381bb000609c4577812700ae1a4c03486db192e) (ReplayFast.packedGroup 4 0xf3c004801706f6001a00dc0330035001601a804700b20014017401b8036000c461401b804a257400d803f1211006e01180250036257201ac01f0069001e00385d8800300e4000404780ba0002021c0070091003e007805480831ee4000400d801e003201fc78f000100f61338000807709a40004037875e000201ac0350032239201ac01912b600ce00080231aba009a000c023001e00644178015001e007c01380250006205c4188819104e1d343d68d570002003c40b8829199220c2017c0111a6900860178181001614da000c021000100c66d18000805f12f4000402d88860002014c44900010096352800080471a84000401f836a000200ec3c1000100663538000802f125c000401189be0002007c1bb0001001e26b8000800b13740004003837200060088001000a01bc038801700d600740458d790f363554001849305ca19ac0048007012e01e404d80311c5a008c048807305e60f3c02c80290972003c03a826f05720b9c39480470342068c118842d02ba036c00c825e803b000400280170d5209fc0388001000a01bc172801700d6002400380970062007404f80950eba15e43cd87a11672355435f8099001e01d401482e7097206840d1804d01b60f6c2e9811f01d6016432a401d80a60004018801d0075005e00b8001001e)) (q (ReplayFast.packedGroup 3 0x12001c019002a0004014842d0006149c00240038036007c6d2803d11a5000600d80350012000c003800b003e22d4007801d0046009446e802711ce000401b82f30082237c03286430881003e01a801b003e237402c8047000622d4003802511ce008c013859f007a018c6c288d28017007c00d800b00762342005c017001a003c00c801500220f64009800b00863c2200bc01b0012009400f803111ce0bcc01f88df11a638b401588d4800f006c00f800911ba00dc003801711be0bcc01a801908f6002400a805900420e0c5fc40078036007c00388df002f026400d8035000622d4012804511cd001e00482f3002a) (ReplayFast.packedGroup 0 0xf8003001a0054000802d1d1e00540008029085a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27565 : (runProg 6 (evenMask 217) (s27565,get4 s27565 0) p27565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h76 h80 h83 h87 h88 h96 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u87 Z1581 87) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27565 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4362,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,Z5284,Z993,Z993⟩,⟨Z2203,Z6614,Z2203,Z2203⟩,Z3005⟩,⟨⟨Z186,Z4840,Z186,Z186⟩,⟨Z1321,Z5508,Z1321,Z1321⟩,⟨(R u109 Z2328 109),(R Z6948 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3183⟩,⟨⟨(R u24 Z365 24),(R (R Z4953 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6036,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2524 49),Z7542,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨(R Z563 u76 76),Z5058,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u98 Z1962 98),Z6370,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2769,Z3826⟩⟩,⟨⟨⟨Z35,(R (R Z4739 u12 12) u76 76),Z35,Z35⟩,⟨Z1009,Z5317,Z1009,Z1009⟩,⟨Z2236,Z6660,Z2236,Z2236⟩,Z3041⟩,⟨⟨Z258,(R Z4881 u103 103),Z258,Z258⟩,⟨Z1368,(R Z5793 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2364 109),Z7086,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z406,(R (R Z4988 u12 12) u76 76),Z406,Z406⟩,⟨Z1818,Z6088,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z7707 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩,⟨⟨(R Z747 u16 16),Z5115,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2032,(R Z6416 u83 83),Z2032,Z2032⟩,(R u87 Z2828 87),Z3876⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4765,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 Z1108 24),(R Z5374 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2266 u12 12),Z6741,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3061⟩,⟨⟨Z286,(R (R Z4912 u12 12) u76 76),Z286,Z286⟩,⟨(R (R Z1438 u12 12) u32 32),Z5860,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u109 Z2421 109),Z7210,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3335⟩,⟨⟨(R Z483 u12 12),(R (R Z5018 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1849,Z6180,Z1849,Z1849⟩,⟨Z2642,Z7804,Z2642,Z2642⟩,Z3672⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5177,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2067,(R Z6502 u92 92),Z2067,Z2067⟩,(R u113 Z2927 113),(R (R Z4058 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u87 (R Z1199 u83 83) 87) u88 88) u95 95),Z5409,(R (R (R u87 (R Z1199 u83 83) 87) u88 88) u95 95),(R (R (R u87 (R Z1199 u83 83) 87) u88 88) u95 95)⟩,⟨(R u45 Z2303 45),Z6848,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3089 128)⟩,⟨⟨Z318,(R (R Z4931 u12 12) u76 76),Z318,Z318⟩,⟨(R u29 Z1508 29),Z5996,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R Z7493 u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3399⟩,⟨⟨Z529,(R (R Z5036 u12 12) u76 76),Z529,Z529⟩,⟨Z1869,Z6258,Z1869,Z1869⟩,(R Z2680 u120 120),Z3756⟩,⟨⟨Z926,Z5210,Z926,Z926⟩,⟨Z2159,Z6578,Z2159,Z2159⟩,Z2978,(R (R Z4117 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4583,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,(R Z5290 u103 103),Z997,Z997⟩,⟨Z2210,Z6630,Z2210,Z2210⟩,Z3018⟩,⟨⟨(R Z191 u76 76),Z4847,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1329,Z5640,Z1329,Z1329⟩,⟨(R u45 Z2333 45),Z6953,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3211⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4958 u12 12) u76 76) u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1765,(R Z6050 u83 83),Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z7547,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5068,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u98 Z1968 98),Z6378,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2779,Z3843⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4744 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1038 u83 83) u88 88),Z5322,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z2240,Z6676,Z2240,Z2240⟩,Z3045⟩,⟨⟨Z264,Z4892,Z264,Z264⟩,⟨Z1380,Z5806,Z1380,Z1380⟩,⟨(R u45 Z2383 45),Z7090,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z4993 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1826,(R Z6118 u83 83),Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R Z7719 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3589⟩,⟨⟨(R u80 Z757 80),Z5135,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u56 Z2036 56),(R Z6424 u83 83),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u56 (R u24 Z2844 24) 56),Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4771,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,Z5381,Z1128,Z1128⟩,⟨Z2273,(R Z6795 u92 92),Z2273,Z2273⟩,Z3068⟩,⟨⟨Z291,(R (R Z4916 u12 12) u76 76),Z291,Z291⟩,⟨(R u29 Z1476 29),Z5958,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2456 u64 64),Z7285,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3351⟩,⟨⟨Z495,(R (R Z5022 u12 12) u76 76),Z495,Z495⟩,⟨Z1853,(R Z6192 u92 92),Z1853,Z1853⟩,⟨Z2652,Z7810,Z2652,Z2652⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5190,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6512 u92 92),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u113 Z2939 113),(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,Z4801,Z160,Z160⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5436,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u109 Z2315 109),Z6857,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u87 Z329 87),(R (R Z4936 u12 12) u76 76),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u29 Z1566 29),Z6004,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),(R Z7514 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3424⟩,⟨⟨(R Z536 u12 12),(R (R Z5041 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u109 Z1906 109),Z6272,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2714 113),Z3761⟩,⟨⟨Z932,Z5242,Z932,Z932⟩,⟨(R u98 Z2170 98),Z6586,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z2985,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1001 24),Z5298,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2222,Z6638,Z2222,Z2222⟩,Z3028⟩,⟨⟨(R u65 Z221 65),Z4866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z5646,Z1343,Z1343⟩,⟨(R u45 Z2338 45),Z7011,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3237⟩,⟨⟨(R u80 Z384 80),(R (R Z4963 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1789,Z6072,Z1789,Z1789⟩,⟨(R u113 Z2552 113),(R (R Z7580 u83 83) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩,⟨⟨(R Z693 u16 16),Z5078,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1984,Z6386,Z1984,Z1984⟩,(R Z2783 u120 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4749 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z5353,Z1042,Z1042⟩,⟨Z2245,Z6694,Z2245,Z2245⟩,Z3049⟩,⟨⟨Z269,Z4902,Z269,Z269⟩,⟨(R (R (R Z1408 u83 83) u92 92) u95 95),(R Z5826 u103 103),(R (R (R Z1408 u83 83) u92 92) u95 95),(R (R (R Z1408 u83 83) u92 92) u95 95)⟩,⟨(R u45 Z2393 45),(R Z7100 u83 83),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3321⟩,⟨⟨(R u65 Z452 65),(R (R Z4997 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1836,Z6138,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z7776,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z5160,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u56 Z2042 56),(R Z6432 u83 83),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u56 (R u24 Z2853 24) 56),Z3884⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4779,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5394 u103 103),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2282,(R (R Z6807 u83 83) u92 92),Z2282,Z2282⟩,(R Z3075 u64 64)⟩,⟨⟨Z295,(R (R Z4921 u12 12) u76 76),Z295,Z295⟩,⟨(R u93 Z1495 93),Z5968,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7312,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3357⟩,⟨⟨Z505,(R (R Z5027 u12 12) u76 76),Z505,Z505⟩,⟨(R u98 Z1857 98),Z6214,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2669,Z7846,Z2669,Z2669⟩,Z3719⟩,⟨⟨Z904,Z5196,Z904,Z904⟩,⟨(R u109 Z2115 109),(R Z6522 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2950,(R (R (R Z4091 u12 12) u76 76) u103 103)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4812,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1281 93),Z5466,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2319 109),Z6865,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u87 Z343 87),(R (R Z4942 u12 12) u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6012,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z7532,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3454⟩,⟨⟨Z555,(R (R Z5046 u12 12) u76 76),Z555,Z555⟩,⟨Z1948,Z6286,Z1948,Z1948⟩,Z2734,Z3773⟩,⟨⟨(R Z958 u23 23),Z5252,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u98 Z2179 98),Z6594,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z2990,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4734 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z5311,Z1005,Z1005⟩,⟨Z2231,Z6648,Z2231,Z2231⟩,Z3034⟩,⟨⟨Z247,(R Z4876 u103 103),Z247,Z247⟩,⟨(R (R Z1356 u92 92) u94 94),Z5697,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2360 109),Z7054,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3263 u95 95)⟩,⟨⟨Z392,(R (R Z4982 u12 12) u76 76),Z392,Z392⟩,⟨(R (R Z1813 u97 97) u103 103),Z6080,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z7612 u83 83),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3547⟩,⟨⟨(R u80 Z712 80),Z5083,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1998,Z6396,Z1998,Z1998⟩,Z2787,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5358,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2253,(R Z6720 u92 92),Z2253,Z2253⟩,Z3054⟩,⟨⟨Z281,(R (R Z4906 u12 12) u76 76),Z281,Z281⟩,⟨Z1417,(R Z5837 u103 103),Z1417,Z1417⟩,⟨(R u45 Z2397 45),Z7165,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3327⟩,⟨⟨Z466,(R (R (R Z5013 u12 12) u76 76) u103 103),Z466,Z466⟩,⟨(R u98 Z1845 98),Z6154,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2612 113),Z7799,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3647⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R Z5165 u103 103),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u56 Z2047 56),(R Z6442 u83 83),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2893,Z3990⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4784,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1190 87),Z5400,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2294 u76 76),(R Z6830 u92 92),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3080⟩,⟨⟨Z299,(R (R Z4927 u12 12) u76 76),Z299,Z299⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R Z5980 u83 83),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨(R u128 Z2478 128),Z7371,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3382⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5031 u12 12) u76 76) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1861,(R Z6242 u83 83),Z1861,Z1861⟩,(R Z2676 u120 120),Z3733⟩,⟨⟨Z921,Z5203,Z921,Z921⟩,⟨(R Z2133 u97 97),Z6570,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2962,(R (R Z4103 u12 12) u76 76)⟩⟩,⟨⟨⟨Z177,Z4831,Z177,Z177⟩,⟨(R u93 Z1293 93),Z5496,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2323 109),(R Z6890 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u24 Z356 24),(R (R Z4947 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u98 Z1755 98),Z6020,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2519 113),Z7536,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3460⟩,⟨⟨(R Z559 u76 76),(R (R Z5054 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u98 Z1956 98),(R Z6358 u92 92),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u56 Z2749 56),Z3797⟩,⟨⟨Z989,(R Z5269 u103 103),Z989,Z989⟩,⟨Z2189,Z6606,Z2189,Z2189⟩,Z2994,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4442,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z994 24),(R Z5286 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2204,Z6616,Z2204,Z2204⟩,Z3006⟩,⟨⟨(R Z188 u76 76),(R Z4841 u103 103),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1322,Z5592,Z1322,Z1322⟩,⟨(R u45 Z2330 45),Z6950,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z366,(R (R Z4954 u12 12) u76 76),Z366,Z366⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6038,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2526 49),Z7543,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3488⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5060,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u98 Z1963 98),Z6372,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2770,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4741 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,Z5318,Z1031,Z1031⟩,⟨Z2237,Z6664,Z2237,Z2237⟩,Z3042⟩,⟨⟨Z261,(R Z4882 u103 103),Z261,Z261⟩,⟨Z1369,Z5801,Z1369,Z1369⟩,⟨(R u109 Z2365 109),Z7087,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u1 Z408 1),(R (R Z4989 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1823,Z6090,Z1823,Z1823⟩,⟨(R u49 Z2577 49),(R Z7709 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3579⟩,⟨⟨(R Z748 u16 16),Z5122,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u56 Z2033 56),(R Z6418 u83 83),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u87 Z2831 87),Z3877⟩⟩,⟨⟨⟨Z88,Z4766,Z88,Z88⟩,⟨(R u24 Z1111 24),Z5377,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2269,Z6772,Z2269,Z2269⟩,Z3062⟩,⟨⟨Z288,(R (R (R Z4913 u12 12) u76 76) u103 103),Z288,Z288⟩,⟨(R (R Z1439 u12 12) u32 32),Z5866,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u109 Z2424 109),(R Z7243 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3337⟩,⟨⟨(R Z485 u12 12),(R (R Z5019 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1850,(R Z6182 u83 83),Z1850,Z1850⟩,⟨Z2644,Z7805,Z2644,Z2644⟩,Z3675⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5180,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2069,(R Z6504 u92 92),Z2069,Z2069⟩,(R u113 Z2928 113),(R (R Z4061 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1213 24),Z5410,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u45 Z2306 45),Z6849,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3090 128)⟩,⟨⟨(R Z321 u23 23),(R (R Z4932 u12 12) u76 76),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u29 Z1509 29),Z5998,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R Z7494 u83 83),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3413⟩,⟨⟨Z530,(R (R Z5037 u12 12) u76 76),Z530,Z530⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,(R u49 Z2682 49),Z3758⟩,⟨⟨Z927,(R Z5214 u103 103),Z927,Z927⟩,⟨(R Z2160 u34 34),Z6580,(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z2979,(R (R Z4119 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R Z5291 u103 103),Z998,Z998⟩,⟨Z2212,Z6632,Z2212,Z2212⟩,Z3021⟩,⟨⟨(R Z192 u76 76),Z4848,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1330,Z5642,Z1330,Z1330⟩,⟨(R u45 Z2335 45),(R Z6984 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z380,(R (R Z4959 u12 12) u76 76),Z380,Z380⟩,⟨Z1770,(R Z6058 u92 92),Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z7552,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5071,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u98 Z1969 98),Z6380,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2780,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4745 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1039 u83 83) u92 92),Z5325,(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨Z2241,Z6678,Z2241,Z2241⟩,Z3046⟩,⟨⟨Z265,Z4896,Z265,Z265⟩,⟨Z1383,Z5815,Z1383,Z1383⟩,⟨(R u45 Z2384 45),Z7091,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3317⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1827,(R Z6120 u83 83),Z1827,Z1827⟩,⟨(R u49 Z2588 49),(R Z7725 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3591⟩,⟨⟨(R u80 Z759 80),Z5137,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u56 Z2038 56),(R Z6426 u83 83),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u56 Z2846 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4772,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,Z5385,Z1131,Z1131⟩,⟨Z2276,Z6798,Z2276,Z2276⟩,Z3072⟩,⟨⟨Z292,(R (R Z4918 u12 12) u76 76),Z292,Z292⟩,⟨(R u29 Z1483 29),Z5962,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7307 u83 83),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3352⟩,⟨⟨Z502,(R (R Z5023 u12 12) u76 76),Z502,Z502⟩,⟨Z1854,Z6198,Z1854,Z1854⟩,⟨Z2663,Z7825,Z2663,Z2663⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5191,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z2084 45),(R Z6514 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2942,(R (R Z4075 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4803,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R u24 (R Z1222 u23 23) 24) u32 32),Z5448,(R (R u24 (R Z1222 u23 23) 24) u32 32),(R (R u24 (R Z1222 u23 23) 24) u32 32)⟩,⟨(R u109 Z2316 109),Z6861,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u87 Z332 87),(R (R Z4937 u12 12) u76 76),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u29 Z1569 29),Z6006,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R Z7515 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3427⟩,⟨⟨Z550,(R (R Z5042 u12 12) u76 76),Z550,Z550⟩,⟨(R (R Z1920 u97 97) u103 103),Z6274,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2719 113),Z3762⟩,⟨⟨Z933,Z5246,Z933,Z933⟩,⟨(R u98 Z2171 98),Z6588,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z2987,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4687,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1002 24),Z5300,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2223,Z6640,Z2223,Z2223⟩,Z3029⟩,⟨⟨(R u65 Z227 65),Z4869,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,Z5652,Z1353,Z1353⟩,⟨(R u45 Z2339 45),Z7017,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3242 128)⟩,⟨⟨Z386,(R (R Z4964 u12 12) u76 76),Z386,Z386⟩,⟨Z1791,Z6074,Z1791,Z1791⟩,⟨(R u113 Z2553 113),(R (R Z7581 u83 83) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3503⟩,⟨⟨(R Z694 u16 16),(R Z5080 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1987,Z6390,Z1987,Z1987⟩,(R Z2784 u120 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4750 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5355 u103 103),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2247,Z6696,Z2247,Z2247⟩,Z3050⟩,⟨⟨Z270,Z4903,Z270,Z270⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z5827 u103 103),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u45 Z2394 45),(R Z7120 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3323⟩,⟨⟨Z455,(R (R Z4999 u12 12) u76 76),Z455,Z455⟩,⟨Z1837,Z6146,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z7789,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩,⟨⟨(R u80 Z812 80),Z5162,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u56 Z2044 56),(R Z6434 u83 83),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u56 (R u24 Z2856 24) 56),Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4781,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),(R Z5395 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2290 u76 76),(R Z6810 u83 83),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R Z3077 u64 64)⟩,⟨⟨Z296,(R (R Z4922 u12 12) u76 76),Z296,Z296⟩,⟨(R u93 Z1496 93),Z5974,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2468 80),Z7313,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3359⟩,⟨⟨(R Z506 u76 76),(R (R Z5028 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u98 Z1858 98),Z6224,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2670,Z3725⟩,⟨⟨Z906,Z5198,Z906,Z906⟩,⟨(R u109 Z2116 109),(R Z6524 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2958,(R (R Z4095 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4826,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1286 93),(R Z5481 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2320 109),Z6866,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z348 u103 103),(R (R Z4943 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u98 Z1749 98),Z6014,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2514 113),Z7533,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3455⟩,⟨⟨Z556,(R (R Z5048 u12 12) u76 76),Z556,Z556⟩,⟨(R u98 Z1951 98),Z6288,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u56 Z2738 56),Z3774⟩,⟨⟨(R Z959 u23 23),Z5255,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u98 Z2180 98),Z6596,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z2991,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4735 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1006 24),Z5312,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2232,Z6654,Z2232,Z2232⟩,Z3035⟩,⟨⟨Z249,(R Z4877 u103 103),Z249,Z249⟩,⟨(R Z1358 u94 94),Z5707,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2361 109),Z7061,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u80 Z394 80),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6082,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2557 113),(R Z7625 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3564⟩,⟨⟨(R Z722 u94 94),Z5086,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1999,(R (R Z6406 u83 83) u92 92),Z1999,Z1999⟩,(R u56 Z2790 56),Z3873⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4760 u103 103),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5360,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2254,Z6723,Z2254,Z2254⟩,Z3055⟩,⟨⟨Z282,(R (R Z4908 u12 12) u76 76),Z282,Z282⟩,⟨Z1422,Z5844,Z1422,Z1422⟩,⟨(R u45 Z2398 45),Z7206,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3328⟩,⟨⟨Z476,(R (R Z5014 u12 12) u76 76),Z476,Z476⟩,⟨(R u98 Z1846 98),Z6156,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2613 113),Z7800,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3649⟩,⟨⟨(R u96 (R u80 Z823 80) 96),(R Z5170 u103 103),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z2048,(R Z6444 u83 83),Z2048,Z2048⟩,(R u49 Z2895 49),Z4015⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4787,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u87 (R Z1195 u83 83) 87) u88 88) u95 95),Z5405,(R (R (R u87 (R Z1195 u83 83) 87) u88 88) u95 95),(R (R (R u87 (R Z1195 u83 83) 87) u88 88) u95 95)⟩,⟨(R u45 Z2297 45),(R Z6831 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3083 128)⟩,⟨⟨Z300,(R (R Z4928 u12 12) u76 76),Z300,Z300⟩,⟨(R u29 Z1505 29),(R Z5986 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2479 80),Z7390,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3384⟩,⟨⟨(R Z511 u76 76),(R (R (R Z5033 u12 12) u76 76) u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1862,(R Z6244 u83 83),Z1862,Z1862⟩,(R Z2677 u120 120),Z3735⟩,⟨⟨Z922,Z5205,Z922,Z922⟩,⟨Z2136,Z6572,Z2136,Z2136⟩,Z2965,(R (R Z4111 u12 12) u76 76)⟩⟩,⟨⟨⟨Z179,Z4836,Z179,Z179⟩,⟨(R u93 Z1299 93),Z5498,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2324 109),Z6893,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u24 Z359 24),(R (R Z4949 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u98 Z1756 98),Z6024,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7539,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3462⟩,⟨⟨(R Z560 u76 76),(R (R Z5055 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u98 Z1957 98),(R Z6360 u92 92),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u56 Z2750 56),Z3799⟩,⟨⟨(R u24 Z990 24),Z5279,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2197,Z6608,Z2197,Z2197⟩,Z2996,(R Z4338 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4458,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z995 24),(R Z5287 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2205,Z6620,Z2205,Z2205⟩,Z3008⟩,⟨⟨(R Z189 u76 76),Z4842,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1323,Z5595,Z1323,Z1323⟩,⟨(R u45 Z2331 45),Z6951,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u24 Z369 24),(R (R Z4956 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6046,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2527 49),Z7544,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3489⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5061,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1966,Z6374,Z1966,Z1966⟩,Z2777,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4742 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1036 u83 83) u88 88) u92 92),(R Z5319 u103 103),(R (R (R Z1036 u83 83) u88 88) u92 92),(R (R (R Z1036 u83 83) u88 88) u92 92)⟩,⟨Z2238,Z6666,Z2238,Z2238⟩,Z3043⟩,⟨⟨Z262,Z4887,Z262,Z262⟩,⟨Z1370,Z5802,Z1370,Z1370⟩,⟨Z2381,Z7088,Z2381,Z2381⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u1 Z415 1),(R (R Z4990 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1824,Z6094,Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R Z7710 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3581⟩,⟨⟨Z750,Z5125,Z750,Z750⟩,⟨Z2034,(R Z6420 u83 83),Z2034,Z2034⟩,(R (R Z2834 u103 103) u120 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4767,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,Z5379,Z1114,Z1114⟩,⟨Z2270,Z6773,Z2270,Z2270⟩,Z3066⟩,⟨⟨Z289,(R (R Z4914 u12 12) u76 76),Z289,Z289⟩,⟨(R u29 Z1468 29),Z5954,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2433 u103 103),Z7265,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3339⟩,⟨⟨Z491,(R (R Z5020 u12 12) u76 76),Z491,Z491⟩,⟨Z1851,(R Z6184 u83 83),Z1851,Z1851⟩,⟨(R u56 Z2645 56),Z7806,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5182,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6506 u92 92),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u113 Z2933 113),(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4796,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5416,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u45 Z2312 45),Z6850,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3092⟩,⟨⟨(R Z323 u23 23),(R (R Z4934 u12 12) u76 76),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u29 Z1510 29),Z6000,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R Z7495 u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩,⟨⟨Z531,(R (R Z5039 u12 12) u76 76),Z531,Z531⟩,⟨(R u45 Z1873 45),Z6262,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2708 113),Z3759⟩,⟨⟨Z929,Z5216,Z929,Z929⟩,⟨(R Z2162 u34 34),Z6582,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z2982,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4643 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z5295,Z999,Z999⟩,⟨Z2219,Z6634,Z2219,Z2219⟩,Z3023⟩,⟨⟨(R Z193 u76 76),(R Z4860 u103 103),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1341,Z5644,Z1341,Z1341⟩,⟨(R u45 Z2336 45),(R Z6987 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z381 80),(R (R Z4960 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1787,Z6066,Z1787,Z1787⟩,⟨(R u113 Z2550 113),Z7554,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5073,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1974,Z6382,Z1974,Z1974⟩,(R Z2781 u120 120),Z3855⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4746 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1040 u83 83) u88 88) u92 92),Z5326,(R (R (R Z1040 u83 83) u88 88) u92 92),(R (R (R Z1040 u83 83) u88 88) u92 92)⟩,⟨Z2242,Z6680,Z2242,Z2242⟩,Z3047⟩,⟨⟨Z267,Z4897,Z267,Z267⟩,⟨Z1402,(R Z5821 u103 103),Z1402,Z1402⟩,⟨(R u45 Z2385 45),Z7092,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3319⟩,⟨⟨(R u65 Z446 65),(R (R Z4995 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1828,Z6134,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z7769,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3596⟩,⟨⟨(R Z776 u95 95),Z5156,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z2039,(R Z6428 u83 83),Z2039,Z2039⟩,(R u56 (R u24 Z2847 24) 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4776 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R Z5391 u103 103),Z1140,Z1140⟩,⟨Z2279,Z6799,Z2279,Z2279⟩,(R Z3073 u64 64)⟩,⟨⟨Z293,(R (R Z4919 u12 12) u76 76),Z293,Z293⟩,⟨(R u93 Z1493 93),Z5964,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7309 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3353⟩,⟨⟨Z503,(R (R Z5024 u12 12) u76 76),Z503,Z503⟩,⟨(R u98 Z1855 98),Z6208,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2664,Z7835,Z2664,Z2664⟩,Z3715⟩,⟨⟨Z883,Z5192,Z883,Z883⟩,⟨Z2107,(R Z6516 u92 92),Z2107,Z2107⟩,Z2946,(R (R Z4083 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4804,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1254,Z5452,Z1254,Z1254⟩,⟨(R u109 Z2317 109),Z6863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u87 Z334 87),(R (R Z4939 u12 12) u76 76),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6008,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R Z7516 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3451⟩,⟨⟨Z551,(R (R Z5044 u12 12) u76 76),Z551,Z551⟩,⟨Z1924,Z6278,Z1924,Z1924⟩,(R u113 Z2720 113),Z3763⟩,⟨⟨Z934,Z5249,Z934,Z934⟩,⟨(R u98 Z2176 98),Z6590,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z2988,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,Z5301,Z1003,Z1003⟩,⟨Z2224,Z6644,Z2224,Z2224⟩,Z3032⟩,⟨⟨(R u65 Z233 65),Z4873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5674,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2356 109),Z7029,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u80 Z388 80),(R (R Z4965 u12 12) u76 76),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1799,Z6076,Z1799,Z1799⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z7582 u83 83) u92 92),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3505⟩,⟨⟨(R Z695 u16 16),Z5081,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1993,Z6392,Z1993,Z1993⟩,Z2785,Z3861⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4753,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1076 93),Z5356,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2248,Z6704,Z2248,Z2248⟩,Z3051⟩,⟨⟨Z276,(R (R Z4904 u12 12) u76 76),Z276,Z276⟩,⟨(R (R (R Z1411 u83 83) u92 92) u95 95),(R Z5835 u103 103),(R (R (R Z1411 u83 83) u92 92) u95 95),(R (R (R Z1411 u83 83) u92 92) u95 95)⟩,⟨(R u45 Z2395 45),Z7138,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3324⟩,⟨⟨Z459,(R (R Z5000 u12 12) u76 76),Z459,Z459⟩,⟨Z1838,Z6148,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z7797,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3644⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z5163,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z2045,(R Z6436 u83 83),Z2045,Z2045⟩,(R u56 (R u24 Z2859 24) 56),Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4782,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5396 u103 103),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2291 u76 76),(R Z6811 u83 83),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R Z3078 u64 64)⟩,⟨⟨Z297,(R (R Z4924 u12 12) u76 76),Z297,Z297⟩,⟨(R u93 Z1497 93),Z5976,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u128 Z2469 128),Z7314,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3373⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5029 u12 12) u76 76) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u98 Z1859 98),Z6228,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2674,Z3726⟩,⟨⟨Z907,(R Z5200 u103 103),Z907,Z907⟩,⟨(R u109 Z2121 109),(R Z6526 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2959,(R (R Z4099 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4828,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1287 93),Z5488,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),Z6867,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z353,(R (R (R Z4944 u12 12) u76 76) u103 103),Z353,Z353⟩,⟨(R u98 Z1750 98),Z6016,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2515 113),Z7534,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩,⟨⟨Z557,(R (R Z5049 u12 12) u76 76),Z557,Z557⟩,⟨Z1953,(R Z6350 u83 83),Z1953,Z1953⟩,(R u56 Z2746 56),Z3793⟩,⟨⟨Z960,Z5256,Z960,Z960⟩,⟨(R u98 Z2182 98),Z6602,(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z2992,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4736 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1007 24),Z5314,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2234,Z6656,Z2234,Z2234⟩,Z3037⟩,⟨⟨Z255,(R Z4878 u103 103),Z255,Z255⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5765 u103 103),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2362 109),(R Z7082 u83 83),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u128 Z3296 128)⟩,⟨⟨(R u80 Z397 80),(R (R Z4985 u12 12) u76 76),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1815 u97 97),Z6084,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7705 u92 92),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3566⟩,⟨⟨Z724,Z5087,Z724,Z724⟩,⟨Z2001,(R (R Z6408 u83 83) u92 92),Z2001,Z2001⟩,(R u56 Z2793 56),Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5361,Z1095,Z1095⟩,⟨Z2256,Z6724,Z2256,Z2256⟩,Z3056⟩,⟨⟨Z283,(R (R Z4909 u12 12) u76 76),Z283,Z283⟩,⟨Z1428,Z5845,Z1428,Z1428⟩,⟨(R u109 Z2409 109),Z7207,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3331⟩,⟨⟨Z478,(R (R Z5015 u12 12) u76 76),Z478,Z478⟩,⟨(R u98 Z1847 98),Z6170,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2615 113),Z7801,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3651⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z5173,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u56 Z2049 56),(R Z6498 u92 92),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u49 Z2907 49),(R (R Z4051 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R u87 (R Z1196 u83 83) 87) u88 88) u95 95),Z5406,(R (R (R u87 (R Z1196 u83 83) 87) u88 88) u95 95),(R (R (R u87 (R Z1196 u83 83) 87) u88 88) u95 95)⟩,⟨(R u45 Z2298 45),(R Z6832 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 Z3084 128)⟩,⟨⟨Z309,(R (R (R Z4929 u12 12) u76 76) u103 103),Z309,Z309⟩,⟨(R u29 Z1506 29),(R Z5988 u92 92),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z7490 u83 83) u92 92),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3385⟩,⟨⟨Z512,(R (R (R Z5034 u12 12) u76 76) u103 103),Z512,Z512⟩,⟨Z1863,(R Z6250 u92 92),Z1863,Z1863⟩,Z2678,Z3739⟩,⟨⟨Z923,Z5206,Z923,Z923⟩,⟨Z2152,Z6574,Z2152,Z2152⟩,Z2970,(R (R Z4113 u12 12) u76 76)⟩⟩,⟨⟨⟨Z180,Z4837,Z180,Z180⟩,⟨Z1304,Z5500,Z1304,Z1304⟩,⟨(R u109 Z2325 109),Z6894,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z360,(R (R Z4950 u12 12) u76 76),Z360,Z360⟩,⟨(R u98 Z1757 98),Z6030,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2522,Z7540,Z2522,Z2522⟩,Z3463⟩,⟨⟨(R Z561 u76 76),(R (R Z5056 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1960,Z6366,Z1960,Z1960⟩,Z2754,Z3800⟩,⟨⟨Z991,Z5282,Z991,Z991⟩,⟨Z2198,Z6610,Z2198,Z2198⟩,Z2997,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4462,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z996 24),(R Z5289 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2209,Z6624,Z2209,Z2209⟩,Z3009⟩,⟨⟨Z190,Z4844,Z190,Z190⟩,⟨Z1327,Z5633,Z1327,Z1327⟩,⟨(R u45 Z2332 45),Z6952,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u24 Z372 24),(R (R Z4957 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6048,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2529 49),Z7546,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5066,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u98 Z1967 98),Z6376,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2778,Z3842⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4743 u12 12) u76 76) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1037 u83 83) u88 88) u92 92),Z5321,(R (R (R Z1037 u83 83) u88 88) u92 92),(R (R (R Z1037 u83 83) u88 88) u92 92)⟩,⟨Z2239,Z6668,Z2239,Z2239⟩,Z3044⟩,⟨⟨Z263,Z4888,Z263,Z263⟩,⟨Z1376,Z5804,Z1376,Z1376⟩,⟨Z2382,Z7089,Z2382,Z2382⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z4992 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1825,Z6114,Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R Z7712 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3585⟩,⟨⟨(R u80 Z755 80),Z5131,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z2035,(R Z6422 u83 83),Z2035,Z2035⟩,(R u56 Z2841 56),Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4769,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1127,Z5380,Z1127,Z1127⟩,⟨Z2271,(R Z6793 u83 83),Z2271,Z2271⟩,Z3067⟩,⟨⟨Z290,(R (R Z4915 u12 12) u76 76),Z290,Z290⟩,⟨(R u29 Z1475 29),Z5956,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,Z7284,Z2435,Z2435⟩,Z3341⟩,⟨⟨Z492,(R (R (R Z5021 u12 12) u76 76) u103 103),Z492,Z492⟩,⟨Z1852,(R Z6190 u92 92),Z1852,Z1852⟩,⟨(R u56 Z2646 56),Z7808,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5184,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6508 u92 92),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u113 Z2934 113),(R (R Z4071 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4797,Z141,Z141⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5417,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u109 Z2313 109),Z6856,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3095 128)⟩,⟨⟨(R Z325 u23 23),(R (R Z4935 u12 12) u76 76),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u29 Z1565 29),Z6002,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R Z7513 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3420⟩,⟨⟨(R Z534 u12 12),(R (R Z5040 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u109 Z1905 109),Z6268,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2713 113),Z3760⟩,⟨⟨Z930,Z5241,Z930,Z930⟩,⟨(R u98 Z2164 98),Z6584,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z2984,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4662,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1000 24),Z5297,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2221,Z6636,Z2221,Z2221⟩,Z3026⟩,⟨⟨(R u1 Z195 1),Z4865,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,Z5645,Z1342,Z1342⟩,⟨(R u45 Z2337 45),Z7009,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z383,(R (R Z4961 u12 12) u76 76),Z383,Z383⟩,⟨Z1788,Z6070,Z1788,Z1788⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7559,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3500⟩,⟨⟨Z671,Z5076,Z671,Z671⟩,⟨Z1983,Z6384,Z1983,Z1983⟩,(R Z2782 u120 120),Z3857⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4748 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5340,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2243,Z6692,Z2243,Z2243⟩,Z3048⟩,⟨⟨Z268,Z4901,Z268,Z268⟩,⟨(R (R (R Z1407 u83 83) u92 92) u95 95),(R Z5823 u103 103),(R (R (R Z1407 u83 83) u92 92) u95 95),(R (R (R Z1407 u83 83) u92 92) u95 95)⟩,⟨(R u45 Z2386 45),Z7093,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3320⟩,⟨⟨(R u65 Z447 65),(R (R Z4996 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1835,Z6136,Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z7770,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3613⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z5158,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u56 Z2040 56),(R Z6430 u83 83),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u56 (R u24 Z2850 24) 56),Z3883⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4777,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5392 u103 103),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2280,Z6800,Z2280,Z2280⟩,(R Z3074 u64 64)⟩,⟨⟨Z294,(R (R Z4920 u12 12) u76 76),Z294,Z294⟩,⟨(R u93 Z1494 93),Z5966,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7311,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3355⟩,⟨⟨Z504,(R (R Z5026 u12 12) u76 76),Z504,Z504⟩,⟨(R u98 Z1856 98),Z6212,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2668,Z7844,Z2668,Z2668⟩,Z3716⟩,⟨⟨Z894,Z5193,Z894,Z894⟩,⟨(R u109 Z2110 109),(R Z6520 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2947,(R (R Z4087 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,Z4811,Z164,Z164⟩,⟨(R u29 Z1255 29),Z5453,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2318 109),Z6864,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u87 Z340 87),(R (R Z4940 u12 12) u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6010,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z7531,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3452⟩,⟨⟨Z554,(R (R Z5045 u12 12) u76 76),Z554,Z554⟩,⟨Z1940,Z6280,Z1940,Z1940⟩,Z2731,Z3764⟩,⟨⟨(R Z957 u23 23),Z5251,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u98 Z2177 98),Z6592,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z2989,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4733 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z5302,Z1004,Z1004⟩,⟨Z2229,Z6646,Z2229,Z2229⟩,Z3033⟩,⟨⟨Z244,Z4874,Z244,Z244⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5685 u103 103),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2357 109),Z7039,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u80 Z390 80),(R (R Z4979 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6078,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),(R Z7605 u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩,⟨⟨(R u80 Z708 80),Z5082,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1996,Z6394,Z1996,Z1996⟩,(R Z2786 u120 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4755,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z5357,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2250,Z6713,Z2250,Z2250⟩,Z3052⟩,⟨⟨Z277,(R (R Z4905 u12 12) u76 76),Z277,Z277⟩,⟨Z1415,(R Z5836 u103 103),Z1415,Z1415⟩,⟨(R u45 Z2396 45),Z7145,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3325⟩,⟨⟨Z465,(R (R Z5001 u12 12) u76 76),Z465,Z465⟩,⟨(R Z1844 u34 34),Z6150,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2604 113),Z7798,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3645⟩,⟨⟨(R u96 (R u80 Z817 80) 96),Z5164,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u56 Z2046 56),(R Z6438 u83 83),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R (R u56 Z2861 56) u64 64),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4783,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1146 u94 94),Z5397,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2293 u76 76),(R Z6812 u83 83),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u128 Z3079 128)⟩,⟨⟨Z298,(R (R Z4925 u12 12) u76 76),Z298,Z298⟩,⟨(R u93 Z1498 93),(R Z5978 u83 83),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7370,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3375⟩,⟨⟨(R Z508 u76 76),(R (R (R Z5030 u12 12) u76 76) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u98 Z1860 98),Z6238,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R Z2675 u120 120),Z3729⟩,⟨⟨Z920,Z5202,Z920,Z920⟩,⟨(R u109 Z2122 109),(R Z6528 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2961,(R (R Z4101 u12 12) u76 76)⟩⟩,⟨⟨⟨Z173,(R Z4830 u103 103),Z173,Z173⟩,⟨(R u93 Z1292 93),Z5493,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2322 109),Z6876,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩,⟨⟨Z354,(R (R Z4945 u12 12) u76 76),Z354,Z354⟩,⟨(R u98 Z1751 98),Z6018,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2517 113),Z7535,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3458⟩,⟨⟨Z558,(R (R Z5050 u12 12) u76 76),Z558,Z558⟩,⟨Z1954,(R Z6352 u83 83),Z1954,Z1954⟩,(R u56 Z2748 56),Z3794⟩,⟨⟨(R Z962 u23 23),Z5257,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2185,Z6604,Z2185,Z2185⟩,Z2993,Z4330⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4738 u12 12) u76 76),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1008 24),Z5315,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2235,Z6658,Z2235,Z2235⟩,Z3038⟩,⟨⟨Z256,(R Z4880 u103 103),Z256,Z256⟩,⟨Z1360,Z5787,Z1360,Z1360⟩,⟨(R u109 Z2363 109),(R Z7084 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R Z402 u88 88),(R (R Z4986 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6086,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2575,(R Z7706 u92 92),Z2575,Z2575⟩,Z3570⟩,⟨⟨(R Z746 u16 16),Z5092,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2030,(R Z6414 u83 83),Z2030,Z2030⟩,(R u56 Z2795 56),Z3875⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4763,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z1107 24),Z5362,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2259,Z6740,Z2259,Z2259⟩,Z3060⟩,⟨⟨Z285,(R (R Z4911 u12 12) u76 76),Z285,Z285⟩,⟨(R Z1437 u12 12),Z5852,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2420 109),Z7209,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3333⟩,⟨⟨(R Z482 u12 12),(R (R Z5016 u12 12) u76 76),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u98 Z1848 98),Z6178,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2628,Z7803,Z2628,Z2628⟩,Z3652⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5176,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u56 Z2050 56),(R Z6500 u92 92),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u113 Z2921 113),(R (R Z4055 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4791 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),Z5407,(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨(R u45 Z2302 45),(R Z6833 u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3086⟩,⟨⟨Z315,(R (R Z4930 u12 12) u76 76),Z315,Z315⟩,⟨(R u29 Z1507 29),Z5994,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7492 u83 83),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3395⟩,⟨⟨Z524,(R (R (R Z5035 u12 12) u76 76) u103 103),Z524,Z524⟩,⟨Z1864,(R Z6252 u92 92),Z1864,Z1864⟩,(R Z2679 u120 120),Z3741⟩,⟨⟨Z924,Z5207,Z924,Z924⟩,⟨(R Z2157 u34 34),Z6576,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z2976,(R (R Z4115 u12 12) u76 76)⟩⟩,⟨⟨⟨Z183,Z4839,Z183,Z183⟩,⟨Z1307,Z5506,Z1307,Z1307⟩,⟨(R u109 Z2326 109),Z6925,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u24 Z363 24),(R (R Z4951 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6034,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2523 49),Z7541,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3464⟩,⟨⟨(R Z562 u76 76),Z5057,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u98 Z1961 98),Z6368,(R u98 Z1961 98),(R u98 Z1961 98)⟩,Z2768,Z3823⟩,⟨⟨Z992,Z5283,Z992,Z992⟩,⟨Z2199,Z6612,Z2199,Z2199⟩,Z2999,Z4358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27565 ok27565)
