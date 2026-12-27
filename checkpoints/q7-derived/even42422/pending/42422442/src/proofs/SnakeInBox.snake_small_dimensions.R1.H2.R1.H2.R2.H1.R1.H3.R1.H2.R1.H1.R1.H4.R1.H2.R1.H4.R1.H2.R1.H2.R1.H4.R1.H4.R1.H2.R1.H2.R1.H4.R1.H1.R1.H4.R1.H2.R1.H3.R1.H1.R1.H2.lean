import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s36285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 1044928033423917192) (lf 105563585773596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 9298077843139431333934) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722712141) (lf 1044953871208480856) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 109963377180726) (lf 3691421747) (lf 3691421747)) (node (lf 2007251) (lf 1130494775062216712) (lf 2007251) (lf 2007251)) (node (lf 7584194641) (lf 1153051256106614792) (lf 7584194641) (lf 7584194641))) (node (node (lf 5838725143) (lf 12215148598) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 9298023790048298139676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 1130534357884059662) (lf 6510321693) (lf 6510321693)) (node (lf 140204310421719) (lf 828744799506333718) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15101075613) (lf 900814494413422636) (lf 15101075613) (lf 15101075613)) (node (lf 1564735) (lf 918833291304992820) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 1130534359360454692) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 1153040264211398712) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 117658348077086) (lf 3020251173) (lf 3020251173)) (node (lf 14027432139) (lf 9371846808334429126708) (lf 14027432139) (lf 14027432139)) (node (lf 139104396091621) (lf 1108013062084804712) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552835723) (lf 3178861) (lf 112711552835723) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 123158724870216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 1130537656016338952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153054011597586640) (lf 9076861010750892507148) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 963870386419851410) (lf 16107044899) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416622761) (lf 6715389548831227346974) (lf 12416622761) (lf 12416622761)) (node (lf 8523620447) (lf 1130522263658627092) (lf 8523620447) (lf 8523620447)) (node (lf 16577798329) (lf 1153049058022850582) (lf 16577798329) (lf 16577798329))) (node (node (lf 10773132750418740527108) (lf 918833285130903604) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 1135017068535447624) (lf 12819292319) (lf 12819292319)) (node (lf 2007269) (lf 1071947981182058534) (lf 2007269) (lf 2007269)) (node (lf 141304224555201) (lf 140753326932038) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 17047027838) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130855844003982) (lf 9298122883533751631926) (lf 130855844003982) (lf 130855844003982)) (node (lf 1957999) (lf 140754334695542) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 3252619) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 138554572243056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549291054346977352) (lf 137998105100300) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16980549875) (lf 1153012773601722382) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261056277933637652) (lf 963856087936163868) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564851) (lf 7527091324072197799966) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 85222218055702) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153056760108089528) (lf 972867685371658276) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 56628540203047) (lf 963875879145463872) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758963845) (lf 9371756731943835041836) (lf 13758963845) (lf 13758963845)) (node (lf 15638257831) (lf 1130538758749208632) (lf 15638257831) (lf 15638257831)) (node (lf 3514795) (lf 9076861061328427384936) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 112161863598126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948553) (lf 9298122893429356281928) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485231) (lf 1153022668803866632) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 6715389547731715719196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 140754333827084) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 7674674278363839266836) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 94569275613228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 9298239963929923944478) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 140754333909014) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 1153049058962374692) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322024707362447522) (lf 1144026463994478659) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874311) (lf 9298239971626505338924) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145189) (lf 138005219033158) (lf 16175145189) (lf 16175145189)) (lf 3326223)))) (node (node (node (node (lf 548875) (lf 3309861) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 9298239972726016966702) (lf 1679563) (lf 1679563)) (node (lf 68727060930605) (lf 1071975468972752984) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 131953610063926) (lf 16308936883) (lf 16308936883)) (node (lf 2007257) (lf 137997836664840) (lf 2007257) (lf 2007257)) (node (lf 132507192107217) (lf 1153003977374351372) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 30238650327047) (lf 13422362659) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655861) (lf 9371864809538799108124) (lf 3825655861) (lf 3825655861)) (node (lf 1843421) (lf 140754333843470) (lf 1843421) (lf 1843421)) (node (lf 140204310323383) (lf 9076626829067826954262) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 123158188507292) (lf 1135001672419401772) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523358271) (lf 1144013272673927220) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 140754334023716) (lf 7852597349) (lf 7852597349)) (node (lf 141304359002305) (lf 1153055657374416952) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 7315234829) (lf 139648580960286) (lf 7315234829) (lf 7315234829)) (node (lf 14027432077) (lf 9371864822732938641460) (lf 14027432077) (lf 14027432077)) (node (lf 139104396091565) (lf 1099008061853302892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552966797) (lf 3342701) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 117661435084876) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 140754333794312) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577896691) (lf 1153002877996924942) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675913) (lf 16912449603) (lf 1543675913) (lf 1543675913)) (node (lf 499763) (lf 9297933719155262193694) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 1130533258775068692) (lf 8523603999) (lf 8523603999)) (node (lf 17248985273) (lf 7969741127546529169444) (lf 17248985273) (lf 17248985273))) (node (node (lf 99517413531813) (lf 864791188510081078) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 1135024765116842070) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 140754334040102) (lf 7449944167) (lf 7449944167)) (node (lf 141303419248833) (lf 8781623070961850581072) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 3154436111) (lf 105564659515436) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 7896107289032050409536) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 7674512142180183867400) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671480967) (lf 3449251) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 6420178592157042720796) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 1130522263121756172) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576181) (lf 1153040261392826382) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 221203) (lf 1144003926019784732) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 9371765731446508404766) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 1130522263792844822) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2072827) (lf 140748494782500) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120685952352403462) (lf 1135012667535679552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1876173) (lf 7527136367765052981292) (lf 1876173) (lf 1876173)) (node (lf 1108016365787996326) (lf 138002668585030) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3211529) (lf 1153056760375722092) (lf 3211529) (lf 3211529)))) (node (node (node (lf 747680011046158471) (lf 3359063) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1071961176664227982) (lf 138550143057966) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353737) (lf 9371909871923351961676) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911023) (lf 1062924286098456584) (lf 16040911023) (lf 16040911023))) (node (node (lf 3557007381) (lf 10469531676) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669479) (lf 7084333436405832597532) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 1130493675953225742) (lf 1827027) (lf 1827027)) (node (lf 69826975162423) (lf 7969930269934786052116) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10551960982613777399830) (lf 100066833752118) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 810742502201393196) (lf 8389107757) (lf 8389107757)) (node (lf 942147) (lf 1130504672546062372) (lf 942147) (lf 942147)) (node (lf 9335178535360133824700) (lf 1153035864956862502) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101716168335525) (lf 1144031964036055126) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 7379517380278345973806) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 1130522267685158992) (lf 132506789159081) (lf 132506789159081)) (lf 3424537)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 11275583518) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663115) (lf 7896026217641687826484) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 140751985139800) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 2007189) (lf 1130522262853320712) (lf 2007189) (lf 2007189)) (node (lf 141303419347177) (lf 8560027917512914272268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171532435) (lf 13691543628) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 810740302507048990) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810637) (lf 747682760227078164) (lf 1810637) (lf 1810637)) (node (lf 17249001717) (lf 140747555258390) (lf 17249001717) (lf 17249001717))) (node (node (lf 319523) (lf 918829986595848227) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 1008906383364194358) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 936839992360697894) (lf 7852564517) (lf 7852564517)) (node (lf 141304358904033) (lf 1107999865461932102) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 12215189558) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 7527172402059630149686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 140754334613612) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828892453707914) (lf 3482023) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973625493) (lf 139651667968076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068054) (lf 698140415009931276) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577880243) (lf 6125057700878335901710) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972877321) (lf 711654507528044572) (lf 5972877321) (lf 5972877321)) (node (lf 516123) (lf 7895990176750040891422) (lf 516123) (lf 516123)) (node (lf 15101321375) (lf 1130538756333289492) (lf 15101321375) (lf 15101321375)) (node (lf 17248887001) (lf 9002758795676143108132) (lf 17248887001) (lf 17248887001))) (node (node (lf 99517413499013) (lf 963870386754863158) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559295) (lf 6715398563727063498796) (lf 17248559295) (lf 17248559295)) (node (lf 7986864231) (lf 972878684984377400) (lf 7986864231) (lf 7986864231)) (node (lf 3195139) (lf 1153051260938453072) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 9298077853035035983936) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 7674521149379438624776) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 9297870667660967264284) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843417) (lf 1130533258238197772) (lf 1843417) (lf 1843417)) (node (lf 16980549813) (lf 6789077440436839301140) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269907) (lf 819744752982736926) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 7527172388865490616350) (lf 2056363) (lf 2056363)) (node (lf 141302345441489) (lf 1130533258909286422) (lf 141302345441489) (lf 141302345441489)) (node (lf 2072701) (lf 8781587017975575740452) (lf 2072701) (lf 2072701))) (node (node (lf 100616656707719) (lf 1080973869248479299) (lf 100616656707719) (lf 100616656707719)) (node (lf 56630687899719) (lf 7896107278036934131756) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960349040712) (lf 138004279394374) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178765))) (node (node (node (lf 110512261111941) (lf 3539287) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583834159) (lf 109963242962996) (lf 7583834159) (lf 7583834159)) (node (lf 1761491) (lf 698134917183275016) (lf 1761491) (lf 1761491)) (node (lf 62129856946281) (lf 8707800026287440527368) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925139) (lf 11544059948) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418967) (lf 9371729701549977747484) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 85221681184782) (lf 1728715) (lf 1728715)) (node (lf 16577880279) (lf 1153049057888632852) (lf 16577880279) (lf 16577880279))) (node (node (lf 14966579351) (lf 117659019796566) (lf 14966579351) (lf 14966579351)) (node (lf 12953559197) (lf 1080958479844114476) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 1130517866685792292) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902398014) (lf 1153051258119880742) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128105521160359) (lf 1144052854756982908) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 8855256906177794457646) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 1130533262801600592) (lf 16040960235) (lf 16040960235)) (lf 3473693)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 100066161770526) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 8855301945472603127860) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 1071984265065775208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652997285959254020) (lf 3211625) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638464533) (lf 138551351017536) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1130533257969762312) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837160) (lf 1153022669072302092) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 1080956280149770270) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 137998641971220) (lf 14832738461) (lf 14832738461)) (node (lf 17249001705) (lf 8560262110191096102934) (lf 17249001705) (lf 17249001705))) (node (node (lf 1368227) (lf 864790095440904244) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 900825489865244736) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 1044926383417786406) (lf 15638241445) (lf 15638241445)) (node (lf 17249050849) (lf 140751984590918) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122437) (lf 3506491) (lf 1122437) (lf 1122437)) (node (lf 1062952877763674276) (lf 14362673238) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681615) (lf 7896125297933001785398) (lf 16040681615) (lf 16040681615)) (node (lf 8855504637150434525356) (lf 140753461534830) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1215988393071165446) (lf 3277173) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702859460757) (lf 139652339056726) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348809) (lf 1130494775330652172) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415221) (lf 7969732108252646506510) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5973155861) (lf 864776894858919964) (lf 5973155861) (lf 5973155861)) (node (lf 1548467) (lf 7527082316872943042590) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 1130493676490096662) (lf 2089183) (lf 2089183)) (node (lf 1153056760913527000) (lf 7969822192339821985828) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 8412526037914533249156) (lf 1144014371850010678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 7896017206044386557996) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 1130533261190987832) (lf 7986798631) (lf 7986798631)) (node (lf 3326211) (lf 9076861052532334362712) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3375437) (lf 4764917767) (lf 4764917767)) (node (lf 105015105872015) (lf 98967723868206) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 7896125307828606435400) (lf 14027432137) (lf 14027432137)) (node (lf 17114734831) (lf 1153011673687425032) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 918826693429919772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761939) (lf 1130537656284774412) (lf 761939) (lf 761939)) (node (lf 16980549861) (lf 738671707447132180) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164998020038606860) (lf 963859941058854942) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 7896125284738862252062) (lf 4362575925) (lf 4362575925)) (node (lf 9445746397716005191888) (lf 1107970730551590934) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14020088513050138345532) (lf 8560262117887677497380) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875364007) (lf 1008918477656555596) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 9298077842039919706156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 138004682096710) (lf 16175145191) (lf 16175145191)) (lf 3162383))) (node (node (node (lf 900812293645844612) (lf 3473755) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 167133283991596) (lf 131953475846196) (lf 167133283991596) (lf 167133283991596)) (node (lf 14430134419) (lf 698140414741495816) (lf 14430134419) (lf 14430134419)) (node (lf 7584211049) (lf 9076770936559321677832) (lf 7584211049) (lf 7584211049))) (node (node (lf 810733704834072708) (lf 11677491246) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 7896026204447548293148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 1044920335231418382) (lf 1663131) (lf 1663131)) (node (lf 17114783927) (lf 7674584207470803320854) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140077751713934) (lf 810742494416699427) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 900815594260594734) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 1130531060825522212) (lf 1990887) (lf 1990887)) (node (lf 9445881521099734106334) (lf 140749836959800) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104447385737) (lf 94568469331996) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638143177) (lf 8855301942174068244526) (lf 15638143177) (lf 15638143177)) (node (lf 16040943787) (lf 1130537660848177232) (lf 16040943787) (lf 16040943787)) (lf 3408159))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 548869) (lf 548869)) (node (lf 8560118005452542083208) (lf 109961632350236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 9371864819434403758126) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 1130531064315183192) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033271307) (lf 3408225) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 112162400469046) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728661) (lf 828747552714588168) (lf 1728661) (lf 1728661)) (node (lf 7584161873) (lf 1153052355618258952) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838921751) (lf 12214362166) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 7896125283639350624284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 1130537656418992142) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421687) (lf 7674674279463350894614) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12886196380) (lf 918828887084204067) (lf 12886196380) (lf 12886196380)) (node (lf 4362592311) (lf 1008905283852566580) (lf 4362592311) (lf 4362592311)) (node (lf 1089999768121016482) (lf 1130537657895387172) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 17249067261) (lf 9076861034940148318264) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 729663413244969092) (lf 3277107) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7315234859) (lf 123155906297886) (lf 7315234859) (lf 7315234859)) (node (lf 15906480331) (lf 7896125296833490157620) (lf 15906480331) (lf 15906480331)) (node (lf 132507057823949) (lf 1130538761970434152) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95118293049477) (lf 3195245) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 131954818023496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 1107970729612066824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1990771) (lf 1153051256375050252) (lf 1990771) (lf 1990771))) (node (node (lf 963870385950048390) (lf 16107462768) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526441) (lf 7527046288075924013086) (lf 12953526441) (lf 12953526441)) (node (lf 6510338079) (lf 1044920335634071572) (lf 6510338079) (lf 6510338079)) (node (lf 16577667257) (lf 9076861016248450646038) (lf 16577667257) (lf 16577667257))) (node (node (lf 10773348927599370608674) (lf 1080962874132160564) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114325175) (lf 1144024267790205000) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 1130534359494672422) (lf 16443547813) (lf 16443547813)) (node (lf 17248952545) (lf 140753863868486) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1220741) (lf 3440961) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159822) (lf 9371954895824997842998) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826572574827) (lf 1152998479547695112) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671480971) (lf 3277175) (lf 10671480971) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 139654083887216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 936833944040112140) (lf 15101272279) (lf 15101272279)) (node (lf 2007283) (lf 1153022669206519822) (lf 2007283) (lf 2007283))) (node (node (lf 1261056277933637640) (lf 1080949679992627228) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1564843) (lf 7896026205547059920926) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 137998776188950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153055660596461752) (lf 1044925280483328036) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10847144912193109418018) (lf 1008911880586788928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1876169) (lf 7527091331768779194412) (lf 1876169) (lf 1876169)) (node (lf 16577847527) (lf 140749837656120) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 1153055660595642472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3178833) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 117659421818926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16175079633) (lf 9371909869724328706120) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 936823494653034504) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 7527046286976412385308) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810635) (lf 1130484879860072462) (lf 1810635) (lf 1810635)) (node (lf 69826975260759) (lf 7969822183543728963604) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302559) (lf 95668787241006) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 9372026940224896368670) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 747687708499165220) (lf 843843) (lf 843843)) (node (lf 9445872513900345131196) (lf 9076861023945032040484) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486285992611741450374) (lf 1080981565829988419) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 7084360467899201519662) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241449) (lf 17181139014) (lf 15638241449) (lf 15638241449)) (lf 3277079)))) (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 3154485291) (lf 131951865233436) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 9372080992216517935150) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 1130534362850115672) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 138550679928886) (lf 12282388627) (lf 12282388627)) (node (lf 1777813) (lf 936833943771676680) (lf 1777813) (lf 1777813)) (node (lf 141303419363561) (lf 6125057699778824273932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47832447049751) (lf 13423108168) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 9372080982320913285148) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 1130485979774369812) (lf 15101305037) (lf 15101305037)) (node (lf 140204310192311) (lf 1153022669743390742) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15033958558) (lf 819750800632234030) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 864791195288076342) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 1130504672680280102) (lf 7047258149) (lf 7047258149)) (node (lf 17249067249) (lf 972891874627551302) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 11544100908) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 7379562420672666271798) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 1130537662727225452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 774704907278172292) (lf 3244399) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573461) (lf 123158993305676) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568621101266) (lf 698136016963354636) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16443662547) (lf 6051207674188580175886) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825393685) (lf 17046986878) (lf 3825393685) (lf 3825393685)) (node (lf 499739) (lf 9371720695450234617886) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 1071941933398343700) (lf 15101321431) (lf 15101321431)) (node (lf 16443580633) (lf 8560036937906308562980) (lf 16443580633) (lf 16443580633))) (node (node (lf 95119098552453) (lf 900819985864613942) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 1144031964371599446) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 101165472202808) (lf 7986815079) (lf 7986815079)) (node (lf 9482770506746634698944) (lf 9076770976141740277840) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 7449468967) (lf 109962706092076) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 9371846814931498893376) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 7969660047360073564168) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222791) (lf 3187075) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508531) (lf 6715326497336932417564) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101272279) (lf 1044920335097200652) (lf 15101272279) (lf 15101272279)) (node (lf 16443662517) (lf 1153049057485979662) (lf 16443662517) (lf 16443662517))) (node (node (lf 221195) (lf 1144000075715338268) (lf 221195) (lf 221195)) (node (lf 1466523) (lf 7527136360068471586846) (lf 1466523) (lf 1466523)) (node (lf 1585320401323098192) (lf 1044920335768289302) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2089211) (lf 7969930278730879074340) (lf 2089211) (lf 2089211))) (node (node (lf 100617059377319) (lf 1144019866924638272) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679493) (lf 8855301941074556616748) (lf 1679493) (lf 1679493)) (node (lf 1908841) (lf 118757658394694) (lf 1908841) (lf 1908841)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 139649654702126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069898653896) (lf 9298239989218691383372) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718383) (lf 140746615734280) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004465157) (lf 10940039198) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 7379481341585722294300) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 747682759824424974) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 1153035863748902932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399822) (lf 105564391891008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 900814494748966956) (lf 8389107741) (lf 8389107741)) (node (lf 548899) (lf 90170355925028) (lf 548899) (lf 548899)) (node (lf 2089087) (lf 1153040263003439142) (lf 2089087) (lf 2089087))) (node (node (lf 92919941079177) (lf 1144031961552699459) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 7527091332868290822190) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638012073) (lf 1044949473161969744) (lf 15638012073) (lf 15638012073)) (lf 3375389)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 94568603549726) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 9371765743541136310324) (lf 15772246155) (lf 15772246155)) (node (lf 110016382146554406048989228) (lf 140754334449752) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957888523) (lf 3260771) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638579221) (lf 117660629778496) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269854691476) (lf 1044920334828765192) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507057856721) (lf 1153011673955860492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782145171) (lf 13690830915) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974313) (lf 819747501761806366) (lf 101717107974313) (lf 101717107974313)) (node (lf 2072797) (lf 1130494775867523092) (lf 2072797) (lf 2072797)) (node (lf 16577896681) (lf 7969930271034297679894) (lf 16577896681) (lf 16577896681))) (node (node (lf 352291) (lf 1135002771931029550) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 1080963977402253366) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 1130517866820010022) (lf 15906709733) (lf 15906709733)) (node (lf 141304358904001) (lf 140751447654470) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9463472261) (lf 3211577) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 12886278208) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040730827) (lf 7896107283534492270646) (lf 16040730827) (lf 16040730827)) (node (lf 139104127393965) (lf 1130537662861443182) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828892453707908) (lf 3178869) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025317) (lf 123159664394326) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101206) (lf 738675560435449868) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16309182643) (lf 6789140487533087719438) (lf 16309182643) (lf 16309182643))) (node (node (lf 5973155863) (lf 774704902311346204) (lf 5973155863) (lf 5973155863)) (node (lf 1007679) (lf 9297942726354516951070) (lf 1007679) (lf 1007679)) (node (lf 1827031) (lf 140747891441684) (lf 1827031) (lf 1827031)) (node (lf 17248886969) (lf 1153012775078117412) (lf 17248886969) (lf 17248886969))) (node (node (lf 125906229502117) (lf 1080963977066709046) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 7895990184446622285868) (lf 12953559225) (lf 12953559225)) (node (lf 7449927751) (lf 1130522266074546232) (lf 7449927751) (lf 7449927751)) (node (lf 3219847) (lf 1153055658985029712) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 131952938975276) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271052884082760) (lf 9371864829330008408128) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203907735783) (lf 7969669054559328321544) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 9371657643955939688476) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777865) (lf 1071941932861472780) (lf 1777865) (lf 1777865)) (node (lf 2007269) (lf 7674521155976508391444) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 864777994370547742) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 7896107270340352737310) (lf 2056347) (lf 2056347)) (node (lf 15101272273) (lf 1071941933532561430) (lf 15101272273) (lf 15101272273)) (node (lf 14020088513050675347548) (lf 9002947946860493013028) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 127005875314855) (lf 1135017065582231619) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504451858498) (lf 8855337969871575646252) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1621353597059760200) (lf 129752774836294) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3195149))) (node (node (node (lf 92368171745412) (lf 3277145) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583834157) (lf 112162266251316) (lf 7583834157) (lf 7583834157)) (node (lf 1990867) (lf 1130480481410842632) (lf 1990867) (lf 1990867)) (node (lf 62129856946257) (lf 1153035862943596552) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626117) (lf 11543273516) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 7084360458003596869660) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 137998239318030) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 9076861015148939018260) (lf 16577880247) (lf 16577880247))) (node (node (lf 12819095695) (lf 138549740724348) (lf 12819095695) (lf 12819095695)) (node (lf 16980123837) (lf 1144008874627416108) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 972867689868099620) (lf 1990885) (lf 1990885)) (node (lf 14093884496544365527102) (lf 1153052357631524902) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128104447402121) (lf 1144052852273938499) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564335817) (lf 9297978763947629002798) (lf 14564335817) (lf 14564335817)) (node (lf 15906726091) (lf 1071971070926241872) (lf 15906726091) (lf 15906726091)) (lf 3490077)))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 105563719991326) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285802504266) (lf 9298023803242437673012) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104127639757) (lf 1130534363923857512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121270128132100) (lf 3228009) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 139650862661696) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1071941932593037320) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587536) (lf 140746884169740) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782145159) (lf 15033172003) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639145) (lf 1144006674933071902) (lf 12416639145) (lf 12416639145)) (node (lf 16980353181) (lf 936833944576983060) (lf 16980353181) (lf 16980353181)) (node (lf 17249001689) (lf 1153040261929697302) (lf 17249001689) (lf 17249001689))) (node (node (lf 1400995) (lf 900818892459933748) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 963880282695057480) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 1130531060959739942) (lf 16443613413) (lf 16443613413)) (node (lf 17249050817) (lf 1108013059601662022) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 15033761888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845455) (lf 8855355989767643299894) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007368015970476) (lf 140754334629998) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1215997189164187654) (lf 3342709) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322458773) (lf 131956428636256) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 828747552983023628) (lf 6510288983) (lf 6510288983)) (node (lf 68727329300533) (lf 8560027918612425900046) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5973155849) (lf 900805692213452828) (lf 5973155849) (lf 5973155849)) (node (lf 1548459) (lf 8855247890182446678046) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 747682760361295894) (lf 1826975) (lf 1826975)) (node (lf 1153056760913526968) (lf 8560118002699601379364) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 8412526040113556504708) (lf 900825483422752832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 8264952087519248678956) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1071957876786708536) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 1153051261475323992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 4765048839) (lf 4765048839)) (node (lf 131404458746023) (lf 100067235512366) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206733) (lf 9298077857433082495048) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735727) (lf 1153012773199069192) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 963862689703706652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 1107970729880502284) (lf 778315) (lf 778315)) (node (lf 139104664461493) (lf 7674584206371291693076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312397) (lf 963857187447791646) (lf 10537312397) (lf 10537312397)) (node (lf 4362575917) (lf 8855355976573503766558) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1130538756467507222) (lf 843877) (lf 843877)) (node (lf 114852565098911132447113276) (lf 1153040262869221412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005338427527) (lf 1080976068271767619) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736550504384708614) (lf 9371864818334892130348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257865) (lf 134150821412934) (lf 15638257865) (lf 15638257865)) (lf 3211535))) (node (node (node (lf 109962438189190) (lf 3490139) (lf 109962438189190) (lf 109962438189190)) (node (lf 167133284139054) (lf 138550545711156) (lf 167133284139054) (lf 167133284139054)) (node (lf 16309182611) (lf 738675560167014408) (lf 16309182611) (lf 16309182611)) (node (lf 7584211025) (lf 1153040260990173192) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237015) (lf 12080021539) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9297978754052024352796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 1130531059349127182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577781975) (lf 7969732112650693017622) (lf 16577781975) (lf 16577781975))) (node (node (lf 12953313437) (lf 810742495423397932) (lf 12953313437) (lf 12953313437)) (node (lf 12684992669) (lf 819754099502661684) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 1062939682415673380) (lf 1892515) (lf 1892515)) (node (lf 9445881521099734106302) (lf 7969930289725995352120) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128105521160329) (lf 95667980976156) (lf 128105521160329) (lf 128105521160329)) (node (lf 14564270217) (lf 9298023799943902789678) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234301610) (lf 1130538760359821392) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440927))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 90119) (lf 90119)) (node (lf 1044936279962468488) (lf 112160655638556) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044953874766045320) (lf 8855401021365870575662) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 62129722662989) (lf 1062968269717995608) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2885804043) (lf 3440993) (lf 2885804043) (lf 2885804043)) (node (lf 12282405043) (lf 117659958689846) (lf 12282405043) (lf 12282405043)) (node (lf 16443400341) (lf 1130504670667014152) (lf 16443400341) (lf 16443400341)) (node (lf 132507192107241) (lf 1153055654153191432) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 30238650327059) (lf 12886237248) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 8855355975473992138780) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 1130538755930636302) (lf 6241755165) (lf 6241755165)) (node (lf 135805995245751) (lf 7969822184643240591382) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15033680028) (lf 918828892922937388) (lf 15033680028) (lf 15033680028)) (node (lf 4362592303) (lf 1080962877890625588) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 1130538757407031332) (lf 1876069) (lf 1876069)) (node (lf 141304359002353) (lf 1153051259327840312) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1089541) (lf 3309875) (lf 1089541) (lf 1089541)) (node (lf 3020201997) (lf 131951999451166) (lf 3020201997) (lf 3020201997)) (node (lf 13758980237) (lf 8855355988668131672116) (lf 13758980237) (lf 13758980237)) (node (lf 132507057823917) (lf 140754334580840) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112710479093893) (lf 3244397) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 138551887888456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038389123694614) (lf 1130538755527983112) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913395) (lf 1153055654421626892) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851398) (lf 16107044931) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 864792845495992488) (lf 7895981169550786134046) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8523604055) (lf 1130531059751780372) (lf 8523604055) (lf 8523604055)) (node (lf 17248985321) (lf 747687702794911780) (lf 17248985321) (lf 17248985321))) (node (node (lf 10773348923200854310916) (lf 1135006070465912884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819226783) (lf 1135019267558703180) (lf 12819226783) (lf 12819226783)) (node (lf 1876133) (lf 1130537658029604902) (lf 1876133) (lf 1876133)) (node (lf 17248952513) (lf 8560262142076933308496) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1351813) (lf 3506497) (lf 1351813) (lf 1351813)) (node (lf 3154468879) (lf 98967589650476) (lf 3154468879) (lf 3154468879)) (node (lf 130856783577230) (lf 9298239977124063477814) (lf 130856783577230) (lf 130856783577230)) (node (lf 69826572574767) (lf 5534689829625983565832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222795) (lf 3309943) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 139654889193596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 1130517865075179532) (lf 14564384969) (lf 14564384969)) (node (lf 16443662517) (lf 140747018387470) (lf 16443662517) (lf 16443662517))) (node (node (lf 237595) (lf 1134996726765027356) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 8855256897381701435422) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348696) (lf 1130517865746268182) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1024123) (lf 1062939679261245476) (lf 1024123) (lf 1024123))) (node (node (lf 10847144907794593103878) (lf 1080969471201927232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646725) (lf 7896026213243641315372) (lf 1646725) (lf 1646725)) (node (lf 16040911015) (lf 140754334187576) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 9076870070726705397868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 123156980039726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085556937) (lf 9372081006510169096264) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 972852292208869384) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946329107) (lf 3539327) (lf 1946329107) (lf 1946329107)) (node (lf 105015777091735) (lf 9371720694350722990108) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056413) (lf 698140415144149006) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 1153022669609173012) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551816850382935736334) (lf 98967322124340) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 9372080983420424912926) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 1130494776941264932) (lf 843811) (lf 843811)) (node (lf 9445872513900345000124) (lf 1153022670817132582) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8486322021408760414342) (lf 1135024764781297750) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745223) (lf 7527082325669036064814) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175145161) (lf 17181925446) (lf 16175145161) (lf 16175145161)) (lf 3326231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 138548935098396) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 7379517383576880857140) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 1130537661385048152) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 139650191573046) (lf 16308953267) (lf 16308953267)) (node (lf 16443449493) (lf 1130517864806744072) (lf 16443449493) (lf 16443449493)) (node (lf 132507192074449) (lf 738667309400621068) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546408279781031942) (lf 13422362691) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543157) (lf 774711505488019486) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 738675560972320788) (lf 16980386013) (lf 16980386013)) (node (lf 135805189939383) (lf 936831191234428950) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15033958556) (lf 864786790463569966) (lf 15033958556) (lf 15033958556)) (node (lf 4228309023) (lf 900819992307105846) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 91269867552806) (lf 7852630117) (lf 7852630117)) (node (lf 17249067233) (lf 1044949469739221062) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 11678318638) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906611405) (lf 7527136373262611120182) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 1108015261108060268) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918820095354028164) (lf 3285391) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916265447589) (lf 131955086458956) (lf 103916265447589) (lf 103916265447589)) (node (lf 999917878962176150) (lf 698139315498287116) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16443662515) (lf 6789077437138304417806) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972877333) (lf 17046683715) (lf 5972877333) (lf 5972877333)) (node (lf 1007677) (lf 6715398556030482104350) (lf 1007677) (lf 1007677)) (node (lf 1843423) (lf 1130534358286712852) (lf 1843423) (lf 1843423)) (node (lf 16443580601) (lf 8707610890496253411364) (lf 16443580601) (lf 16443580601))) (node (node (lf 125905692598437) (lf 918834384642424867) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575929) (lf 1144052855092527228) (lf 4362575929) (lf 4362575929)) (node (lf 7047274567) (lf 138001057890360) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 1153040265822011472) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 7449468943) (lf 112161729380396) (lf 7449468943) (lf 7449468943)) (node (lf 62127843418185) (lf 7896125303430559924288) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 1153002877594271752) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745353871) (lf 3219847) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 7084261378811794538524) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 1130531059214909452) (lf 14564384969) (lf 14564384969)) (node (lf 16980549861) (lf 9076861011850404134926) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286299) (lf 92369916772382) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 8855301933377975222302) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 1130531059885998102) (lf 15101321425) (lf 15101321425)) (node (lf 2056435) (lf 8560226089090658467876) (lf 2056435) (lf 2056435))) (node (node (lf 96218610196615) (lf 918844280247222339) (lf 96218610196615) (lf 96218610196615)) (node (lf 1876101) (lf 9371810775139363586092) (lf 1876101) (lf 1876101)) (node (lf 13282160193960349040712) (lf 138003205521478) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293449))) (node (node (node (lf 1188989884648439812) (lf 3424599) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362461229) (lf 100067638165556) (lf 4362461229) (lf 4362461229)) (node (lf 1728595) (lf 9372081008709192351820) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 7969930263337716285448) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 10603749406) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 7527055294175667142684) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 1130494775464869902) (lf 2056415) (lf 2056415)) (node (lf 13798700558169410289718) (lf 9076770943156391444500) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10671546511) (lf 109962438402120) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 918828893258481708) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 137999715713060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902529118) (lf 1153049059096592422) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128104447402149) (lf 1135039055815114819) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 7896026214343152943150) (lf 48933703852041) (lf 48933703852041)) (node (lf 8855486620552901755048) (lf 1130531063778312272) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 95668115193886) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 7379562419573154644020) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 1062977065811017832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987412517) (lf 123158187999296) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 141303419347153) (lf 1153012773467504652) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 100615985488007) (lf 14362001443) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 900812295054622750) (lf 12416639157) (lf 12416639157)) (node (lf 1810589) (lf 1130504671472320532) (lf 1810589) (lf 1810589)) (node (lf 16577896665) (lf 9076734915458884042774) (lf 16577896665) (lf 16577896665))) (node (node (lf 417827) (lf 1144009973803499566) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 1135007172930797622) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 972868789379727398) (lf 16443580645) (lf 16443580645)) (node (lf 141304358772929) (lf 1044953867785797702) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 13423149128) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415695) (lf 8265042165009354391606) (lf 14027415695) (lf 14027415695)) (node (lf 9298240007368016167116) (lf 1108016360619688046) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 131955757547606) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 1130493675819008012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 738668408912248846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825377289) (lf 783715955829489692) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558540946620442) (lf 9371729702649489375262) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 140754333892628) (lf 17114587351) (lf 17114587351)) (node (lf 17248755897) (lf 828752496087728164) (lf 17248755897) (lf 17248755897))) (node (node (lf 6641602578041397330052) (lf 1135007172595253302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559289) (lf 7379508371979579588652) (lf 17248559289) (lf 17248559289)) (node (lf 7449927719) (lf 1130531062167699512) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 9076843038133824847960) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971431) (lf 138550008840236) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890756684) (lf 8855401031261475225664) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16175194343) (lf 1153003977105915912) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3473789) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 819747501627588636) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272265) (lf 1130534357749841932) (lf 15101272265) (lf 15101272265)) (node (lf 16443547829) (lf 7969669061156398088212) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286173) (lf 900806791725080606) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 8855337962174994251806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821465) (lf 1130534358420930582) (lf 17248821465) (lf 17248821465)) (node (lf 14020088513050675347516) (lf 9076734923155465437220) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127004935774343) (lf 963882476215304227) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027664485213765386246) (lf 7896125292435443646508) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1621357445551800392) (lf 138004547862598) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3244301))) (node (node (node (lf 109960357789828) (lf 3359067) (lf 109960357789828) (lf 109960357789828)) (node (lf 167130062766124) (lf 117659824472116) (lf 167130062766124) (lf 167130062766124)) (node (lf 1728659) (lf 698136016694919176) (lf 1728659) (lf 1728659)) (node (lf 7584211053) (lf 8560262102494514708488) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537312389) (lf 11677319203) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 7527082315773431414812) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 936833944174329870) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 6125057705276382412822) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014031999119) (lf 139649252352126) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 810743601713020974) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1130522264732368932) (lf 1876131) (lf 1876131)) (node (lf 115457101795695841518534718) (lf 972878680487936056) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101716168319113) (lf 86871887822876) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638077641) (lf 9371765740242601426990) (lf 15638077641) (lf 15638077641)) (node (lf 15906726059) (lf 1130534362313244752) (lf 15906726059) (lf 15906726059)) (lf 3522845)))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 109961766567966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249052440094493458444) (lf 7896107282434980642868) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104127639725) (lf 1099005862830047336) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049483) (lf 3309929) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 112163608428616) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1130534357481406472) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731837136) (lf 8707836057283482812428) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 819742003734659206) (lf 15033720928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288703145) (lf 6420241643651337650206) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826911) (lf 1130517865612050452) (lf 1826911) (lf 1826911)) (node (lf 17249001657) (lf 8707908120375079010326) (lf 17249001657) (lf 17249001657))) (node (node (lf 1466531) (lf 900818886352986164) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 1008916278968844360) (lf 17114341567) (lf 17114341567)) (node (lf 1941733) (lf 1062940781927301158) (lf 1941733) (lf 1941733)) (node (lf 141304224686305) (lf 140753058463814) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674252) (lf 16107503728) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783577290) (lf 9298077847537477845046) (lf 130856783577290) (lf 130856783577290)) (node (lf 9298226494919463764140) (lf 1130538762775740532) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1215997190170861578) (lf 3162487) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 6936804533563976614036) (lf 138553498501216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 1130504670935449612) (lf 5973401673) (lf 5973401673)) (node (lf 1675407238955417700) (lf 9076536752677232869390) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1261038683465875464) (lf 918823944650850332) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1548443) (lf 7084369466302363254814) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 1130494776001740822) (lf 17114587295) (lf 17114587295)) (node (lf 1153056760913395896) (lf 1153022670682914852) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1368103) (lf 918839882200670272) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 8855247897879028072492) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1130534360702631992) (lf 16040927463) (lf 16040927463)) (node (lf 3416479) (lf 1153055659521900632) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 9371864833728054919240) (lf 16174948557) (lf 16174948557)) (node (lf 16175194287) (lf 7674674271766769500168) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 1144006674798854172) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608356753915930) (lf 1130538755796418572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549813) (lf 8560027921910960783380) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861589) (lf 1134996726899245086) (lf 12684861589) (lf 12684861589)) (node (lf 4362575901) (lf 9298077834343338311710) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 140747554906134) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 8707908128071660404772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875298439) (lf 1135019264605519939) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 8855401020266358947884) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 138005084799046) (lf 15638257833) (lf 15638257833)) (lf 3244303))) (node (node (node (lf 109962438189188) (lf 3539291) (lf 109962438189188) (lf 109962438189188)) (node (lf 167133284139052) (lf 139650057355316) (lf 167133284139052) (lf 167133284139052)) (node (lf 1777875) (lf 1130493675550572552) (lf 1777875) (lf 1777875)) (node (lf 62129722695761) (lf 1153049057083326472) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080563219) (lf 12080930868) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 7527136358968959959068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 1062934733740933134) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 8560027923010472411158) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100797085) (lf 819749701120606252) (lf 15100797085) (lf 15100797085)) (node (lf 16980091053) (lf 864790095776448564) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 1130533259848810532) (lf 1990891) (lf 1990891)) (node (lf 9445881521099733975230) (lf 1153035866164822072) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 828755251310133384) (lf 98966515908636) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638012041) (lf 9298059828740921819182) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 140751448268880) (lf 1941613) (lf 1941613)) (lf 3490079))))) (node (node (node (node (node (lf 548871) (lf 3260709) (lf 548871) (lf 548871)) (node (lf 1044936279962452104) (lf 117658213859356) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12175328511995280900106) (lf 9298122879135705120814) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930637) (lf 1130533263338471512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 123157516910646) (lf 12148170899) (lf 12148170899)) (node (lf 16443482329) (lf 85221278531592) (lf 16443482329) (lf 16443482329)) (node (lf 141303419363565) (lf 8707538819708075819020) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 9298077833243826683932) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 140747891392526) (lf 8389369885) (lf 8389369885)) (node (lf 140204310323415) (lf 8560117995003019984918) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 123158188507292) (lf 1080958479508570156) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592287) (lf 1135006073419169844) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 140748495478820) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002337) (lf 1153052358839484472) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 7315234853) (lf 138549069316126) (lf 7315234853) (lf 7315234853)) (node (lf 15906513101) (lf 9298077846437966217268) (lf 15906513101) (lf 15906513101)) (node (lf 139104396091597) (lf 1130534364192292972) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552835717) (lf 3260781) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 139651399532616) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 140747891343368) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896979) (lf 6051198666989325418510) (lf 7986896979) (lf 7986896979))) (node (node (lf 7896026205551422750854) (lf 16912769148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 8855211861385427648542) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1062934734143586324) (lf 6376054815) (lf 6376054815)) (node (lf 17248985305) (lf 7674593222366639472676) (lf 17248985305) (lf 17248985305))) (node (node (lf 10773348927598900822020) (lf 864791194952532022) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 1144026466813460556) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 1130538757541249062) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 8707836094666878156880) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 130856783528078) (lf 9372080996614564446262) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826438324271) (lf 6789068426640514777096) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96217938911367) (lf 3342711) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 756691609286066204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777879) (lf 972862741059141644) (lf 1777879) (lf 1777879)) (node (lf 16980549875) (lf 1153035863346249742) (lf 16980549875) (lf 16980549875))) (node (node (lf 253979) (lf 1134992876326379548) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 9297978755151535980574) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 972862741730230294) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1040507) (lf 1071946878650204196) (lf 1040507) (lf 1040507))) (node (node (lf 10847144912192639614982) (lf 1135012670153392192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369576581) (lf 9371765739143089799212) (lf 15369576581) (lf 15369576581)) (node (lf 16577781927) (lf 114359611818054) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 9076897092324469669996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3293523) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 131953073193006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353741) (lf 9298122895628379537484) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452463) (lf 1044909887320539144) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465171) (lf 10940022812) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 6715398554930970476572) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 738675560569667598) (lf 1810587) (lf 1810587)) (node (lf 69826975162455) (lf 140747421040660) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551960965571011592206) (lf 100066832859171) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 783720904437121068) (lf 4094009373) (lf 4094009373)) (node (lf 876611) (lf 828752501791981604) (lf 876611) (lf 876611)) (node (lf 9445872513899808129212) (lf 140748629000230) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486322024707295297670) (lf 1135024762163740739) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 7896017207143898185774) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145129) (lf 972891879123910736) (lf 16175145129) (lf 16175145129)) (lf 3375385)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 7181033515) (lf 139648446742556) (lf 7181033515) (lf 7181033515)) (node (lf 1925323) (lf 7527091336166825705524) (lf 1925323) (lf 1925323)) (node (lf 68726792429613) (lf 1130538760896692312) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 109964048269376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810581) (lf 972862740790706184) (lf 1810581) (lf 1810581)) (node (lf 141303419363537) (lf 7674584201973245181964) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100615985488019) (lf 13690830883) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405158271937331252) (lf 783718704742776862) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101304989) (lf 1130493676355878932) (lf 15101304989) (lf 15101304989)) (node (lf 9372058511608756486326) (lf 1044917583901933590) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 900815587817930787) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 963870387090407478) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 137999849930790) (lf 7315693605) (lf 7315693605)) (node (lf 17249067201) (lf 1062963868517138502) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 12080971828) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480269) (lf 9298023804341949300790) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 1130538762238869612) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 3342703) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447573) (lf 138552156323916) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 1130484879725854732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 1153003977508569102) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825393673) (lf 734173611149213724) (lf 3825393673) (lf 3825393673)) (node (lf 516147) (lf 7379481342685233922078) (lf 516147) (lf 516147)) (node (lf 17114603743) (lf 1130537656821645332) (lf 17114603743) (lf 17114603743)) (node (lf 16443449529) (lf 8781397866791225835556) (lf 16443449529) (lf 16443449529))) (node (node (lf 99517145063557) (lf 918834384642531382) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 6641611587432091074604) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 1130517868027969592) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 9076861048134287851600) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 117659287601196) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 8855355995265201438784) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 6789077433839769534472) (lf 16175194347) (lf 16175194347))) (node (node (lf 783713206178758790) (lf 3375485) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 7526983236581629083676) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272265) (lf 1062934733606715404) (lf 15101272265) (lf 15101272265)) (node (lf 2072821) (lf 1153052356020912142) (lf 2072821) (lf 2072821))) (node (node (lf 1302683) (lf 783713201077731358) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 9298023791147809767454) (lf 1400987) (lf 1400987)) (node (lf 17248821471) (lf 1062934734277804054) (lf 17248821471) (lf 17248821471)) (node (lf 2056427) (lf 8707800041680603316260) (lf 2056427) (lf 2056427))) (node (node (lf 127005338443943) (lf 963880277192015939) (lf 127005338443943) (lf 127005338443943)) (node (lf 125358017413252) (lf 7527172396562072010796) (lf 125358017413252) (lf 125358017413252)) (node (lf 1621357445551800420) (lf 127553751547974) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3326217))) (node (node (node (lf 110512261111943) (lf 3490135) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583686701) (lf 105565196386356) (lf 7583686701) (lf 7583686701)) (node (lf 12470512451469747699730) (lf 9298239994716249522262) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1974385) (lf 8560226073697495678984) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 1376419) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 9297942725255005323292) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 1130504671069667342) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 1153040261795479572) (lf 17114783987) (lf 17114783987))) (node (node (lf 12819095703) (lf 112161461657676) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 963864889532268588) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 936838892849070116) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902529086) (lf 9076861025044543668262) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101716168335497) (lf 1144046255204073539) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 8264961095818015064110) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1062963871671484496) (lf 7449976939) (lf 7449976939)) (lf 3440925)))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 98966650126366) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921869) (lf 7527136372163099492404) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057873101) (lf 1130533264412213352) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42334217805837) (lf 3178857) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412501) (lf 131954281152576) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 1062934733338279944) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464107210014928) (lf 8707691942095406694412) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118208171532423) (lf 14362632278) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719529) (lf 963862689837924382) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353229) (lf 85222083837972) (lf 16980353229) (lf 16980353229)) (node (lf 16577896633) (lf 1153035863883120662) (lf 16577896633) (lf 16577896633))) (node (node (lf 1351843) (lf 819754099167117364) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 1144014372185554998) (lf 12953575607) (lf 12953575607)) (node (lf 1908965) (lf 1130522264866586662) (lf 1908965) (lf 1908965)) (node (lf 17249050865) (lf 1062968266563715142) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 13691584588) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730767) (lf 9371846809433940754486) (lf 16040730767) (lf 16040730767)) (node (lf 9298240007368016167084) (lf 1130538762373087342) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448981879698046982) (lf 3228021) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 747682759690207244) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 7674584203072756809742) (lf 2007157) (lf 2007157))) (node (node (lf 5972860937) (lf 864780749122306076) (lf 5972860937) (lf 5972860937)) (node (lf 1564861) (lf 7084360459103108497438) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 738675561106538518) (lf 14967038111) (lf 14967038111)) (node (lf 15638143161) (lf 7674674287159932289060) (lf 15638143161) (lf 15638143161))) (node (node (lf 8412490009117514285188) (lf 1135007169977540662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 7527082324569524437036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 1062950677531951160) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 1153049062452035672) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3162443) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971407) (lf 139649520484396) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890756680) (lf 9371909865326282195008) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192058031) (lf 7674584199774221926408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570207763) (lf 3506557) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 900812294920405020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778333) (lf 1098963530625744908) (lf 778333) (lf 778333)) (node (lf 2007221) (lf 1153003977911222292) (lf 2007221) (lf 2007221))) (node (node (lf 10478164998020038606868) (lf 918823944785068062) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 9298059819944828796958) (lf 1548349) (lf 1548349)) (node (lf 17248821457) (lf 1130537656955863062) (lf 17248821457) (lf 17248821457)) (node (lf 14020088513050675216444) (lf 1153035864822644772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059360903) (lf 963882476215304259) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 8855355984270085161004) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621357445551784008) (lf 130852286480454) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3293453))) (node (node (node (lf 900812293645844612) (lf 3391835) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1369155863667130412) (lf 123157382692916) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 16309215443) (lf 698139315229851656) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 8707836055084459556872) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147990677) (lf 11678277678) (lf 12147990677) (lf 12147990677)) (node (lf 135801968320663) (lf 7527091322972686172188) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 1130522263255973902) (lf 2056395) (lf 2056395)) (node (lf 17114783959) (lf 738672806958759958) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606218043535) (lf 783720904101576748) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058205) (lf 819750800967778350) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 1044925283906158628) (lf 1925351) (lf 1925351)) (node (lf 141304358953199) (lf 1107986671322316856) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 128105521160357) (lf 11275567132) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027399305) (lf 7527136368864564609070) (lf 14027399305) (lf 14027399305)) (node (lf 16040943819) (lf 1098992668690514000) (lf 16040943819) (lf 16040943819)) (lf 3359007)))) (node (node (node (node (lf 1335435) (lf 3211569) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 112160789856286) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 8855337974269622157364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 1130537662458789992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093899) (lf 3342697) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 117661166649416) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 1098963530357309448) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153054011731804368) (lf 1153040261258608652) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 963857191810515078) (lf 15033172035) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526453) (lf 6641602572536254922782) (lf 12953526453) (lf 12953526453)) (node (lf 6510338135) (lf 972862741596012564) (lf 6510338135) (lf 6510338135)) (node (lf 16577798361) (lf 9076843001849941131286) (lf 16577798361) (lf 16577798361))) (node (node (lf 1351717) (lf 918833285130780707) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1080973873006903368) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 1130533259983028262) (lf 15906676901) (lf 15906676901)) (node (lf 141304224686273) (lf 1108015258624950342) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1155205) (lf 3375425) (lf 1155205) (lf 1155205)) (node (lf 8707709974640019669132) (lf 16912810108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122059750981774) (lf 9371864823832450269238) (lf 122059750981774) (lf 122059750981774)) (node (lf 9298240007367613317292) (lf 140754334679156) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1215997190170861574) (lf 3211639) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9002857885867424759972) (lf 139653010145376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 85221546967052) (lf 6510288969) (lf 6510288969)) (node (lf 1675403390463279156) (lf 1153011674090078222) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1261056275651919880) (lf 918820090991370268) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056381) (lf 7379517371482252951582) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 1130504671606538262) (lf 1843297) (lf 1843297)) (node (lf 1108019664322756792) (lf 936838887815823396) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 30239724199943) (lf 963875884313002048) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679561) (lf 9297969755648862617644) (lf 1679561) (lf 1679561)) (node (lf 16577798375) (lf 1130537659237564472) (lf 16577798375) (lf 16577798375)) (node (lf 3449251) (lf 1153056759033544792) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 131404458745999) (lf 109962840309806) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206729) (lf 8265105225299742343240) (lf 15101206729) (lf 15101206729)) (node (lf 17114718443) (lf 7969822176946659196936) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 6641602571436743295004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 140747891376140) (lf 1827037) (lf 1827037)) (node (lf 16443547829) (lf 1153012774004375572) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832345229) (lf 1134993975838007326) (lf 14832345229) (lf 14832345229)) (node (lf 8389140541) (lf 9371864810638310735902) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 140747891458070) (lf 827459) (lf 827459)) (node (lf 141304224653533) (lf 9076843009546522525732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6715398561535624495238) (lf 1144026466477916236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852103) (lf 9298122878036193493036) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608430249) (lf 135250333057094) (lf 128108608430249) (lf 128108608430249)) (lf 3293455))) (node (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 16443449555) (lf 747682759421771784) (lf 16443449555) (lf 16443449555)) (node (lf 7584194665) (lf 9076861008551869251592) (lf 7584194665) (lf 7584194665))) (node (node (lf 3691241495) (lf 12080144436) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 8855301932278463594524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 1071941932995690510) (lf 8389402717) (lf 8389402717)) (node (lf 16577650871) (lf 1153011674626949142) (lf 16577650871) (lf 16577650871))) (node (node (lf 15101075615) (lf 819749694678155308) (lf 15101075615) (lf 15101075615)) (node (lf 16980091037) (lf 900818892795478068) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 1071946881670430756) (lf 1925283) (lf 1925283)) (node (lf 9445881521099197104318) (lf 9076770962947600744504) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1044936279962468516) (lf 100066027552796) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311039013001) (lf 9371846805035894243374) (lf 119311039013001) (lf 119311039013001)) (node (lf 68727060930667) (lf 140754334384208) (lf 68727060930667) (lf 68727060930667)) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p36285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x458e377858285eb013c89c42ef85de0bd41aa51118ab642fa15ac06d027604c409b802522223cdc77c8edb02b60ad431d5151a2a23d32447c8cd111e15b2462c87f118945860cc81e4917b1bb445988cb117945468af8f4b027645428afc7311ead45767a987251ead456e0c8804d217b16e485e51598be218e28abc2e903c9455624a82c90245454e2dd90bea2a3453479b514fa26e3d528a6c7331ead452e3f687f8a293086c1aa5147832216e416a81c6a28b06442dd81c6a0c31704830514389163b6a8a0c029217d44fe0b68eb6a27b09240e2513b907a215485c5139877216dc24b83d8a26f1c647ab489f913e205a89ac1371db544ce08183d8a26321fc40a512f8e6a3d5a896c57d0cd944ae2c385d2a253448c2e951278ba6449685b9123a126225a890c24b0389447e3e7911d907a215485b511b82763d2a259c15d0c750f561dc83d4896312c427484b2a23311c425751178d5244562d08582a22700ec0ad90cca1f70b5487d489f907a227c2e751118056009c747510f8b6e12741ec510d90fe1f32180c05f00f10bfe17f83410601442e02880810019422e0c7908aa1f7064487d51098246004c03a510783220b3c0e390a50ba944160c88249038a02dc881c811220323043ee50ff8026003c08e50fd801e047a87dc5af00ae071a3f1c8ad0fc543e60fd840300f50b1e37b86f902410b0e1638339058543de0a387470a420e543b88fd302d143d629984aaa1e714e432c8778a0330e9c80c412586be0d641ad8bbe8243049400c8120a0b71be482d463f881210fa31dc0d901f115c631f85710c75206e458881aa1e3111421e808d019d43be2d685d2a1db16940dd50eb890613ea874c0870155439e1cf82f8a1cb036408f50e38ade15c43364fa99f523e943388fa6a1c320f444f50df9196212c85b41a5831e00bc11581a4a1bb03dc16050db810e033a86cc087015d435e0cc81e78b8e079a86ac399203920ee19a88491075434e16d90d191c220be464882ea19f03bc82250cd810e02b2865c153029a02b2864c4730d69431e42690c5919a22d2861c19b042a008a860c7770cd942fe02790a2a17b0b3c0e350bb8036160a85cc5bb216f0ee41eb50b58772016c1ec48b9915a22e2859c28506a942c619e834f046d42be0cc85c50b0542b642387c6a15707bc2e2806103c5200e0368803119a1f22854c89b1043230441050a78ba20714852c847112d2076465881c90c7424c43150a387720f5c850c06d1096232c3e3509f87de0f84644509d84260982468cdbf053234ba3dec8d10f7a426e4418544a1330d741d7509789fe1d4a84ac3b907a5424e465884aa1230b3c5c6508f831e06923aac7450ea9423602f80748ea71d143a946ab8e9a1aaa240c48109f51aae35584faa1170a642c58031034d4226109808b019d421e36e8764816714f41d4877e816302c400880b29fd70ccc1938feaa10b051c1c680ff02d1420e1ce874b0dde1e3c3be46c78d8e160a840c3690c221d6283fc887111221123b3c74b073a14bc3ca877d0b860dcc286876720fb17c483750798a5e41e283dc7490a261b3c3b450798e961e5483bc39d0efd41d625090738f7e1fea838c5170ecd41be3a487650ece1aa42cd858280fb065c01b85a3056607d40dc407b80fa003c03d506d80be01ea3d9c00d0f661ec2835c74b0dde1df427486b4a0d3151c3b9906791b622023f4c8c90fd141961d38780a0c716640f685eca0c3066417381f103c9417e33c85a90ba941762c581a4a0b70e8c3bd42538116094c067505986e2061282bc18b0a1e060a82ac28d06a9414e2888430a0a31b5c39f504f850a0bea826c16d019e007408f504b8f4a062a824c8cb112d40d60a69034a08f036409147818e961e02822c197008a008a821c47109f5410628884faa07f084c11b4cff9a0233fc27d503da06e226281dc5a5008a0f3a81cc16d023a00740675037919a200a405c0db06a91eee3dd880a811f054c0474873915a21ca81ac4fb067e0582811c1ab00451fde81187f6a067190413350318b3e18e2817c74b03ce17142e38780a05b171c0f2502b8332079a814c0dd0239409e06c811ca04b0334133502391ba2202810c0f501de008a80fc0cd203b084c133501b90de151a80cc74b0a7219ac3bf47d591821f52452c8c11149405e3a4876690d3237443450158fda220a437cfd9110521b6444886e8f7f1efc436501386de3ffa808c82911921fba807c3230bd61d023bdc74b0ef540361388a5ea017084c1315009842618c40d68238a00f1f0446b5005812217f47ff4fed86ce3fb2801c8db119d40060cd819d06a93ffe109823c9ffb3f8c5514ffb8676098a7fcc74906fa18cc3b44fdd8e8a3f727efc3831fbd3fde7f083ae9feb21043f6c8d30fd93fce0d48ff186ea08da413c8d3104d242e48580229fdf038c35b84929fdb141c7f5c6090eb13fa61428fe784260dd41aa4fe5828a141c0ab4fe384e6292a7f0cfd910811f163e2886909413f7e14082da9fbb141c3ab488d9002211e465880c8f871f0c42347af8f5e22342b64fdb88e2124a7ecc8d311a13f5e41f8fd591ba1fda7e9c8e30ffb22243fe48db91ba236a7e8c37504711fce46d88dd107d1f063e087f29f9f0514280835d02ad152e0a38523070e05a22a4c54b09ae15227e6c5fb069e13ea7e5c40f0879) (ReplayFast.packedGroup 6 0x44fc0b684b300e544fe79f87d900b63c9c02a8eb7056a3be402f816d209a072c0905133856a3be4897c05f232544a62d683b922520f4a893c471095512ce009811e85730ae4259511b852218ea852c6a50d7d412636787aa84831aa438741c78b5e064485281c6847708ec19d82409df31f6477c80591e7d3fa633885cc9eab020405d4f4b82b603e400e80aa9e6f07bc03d4edb8be218d2462c1630315212e2d69155209243ba3ecc4451e7e212c7a583e51eaa3b6c09c8f370fb2232c44b915f1eae1ca47a947d990963d2c3ec8445118a3be479f83e5032216b41dc913e9eab0ad43ec8445118a3be402f8f3f0b5a212c7a583e501b245544658897236923162228f3f10963d2c1f287d9025a203476d8589235922d62ce88c4909744bc45a480d832216b41dc90ef112e232c406884b2266071a6b8c39f1fd122d615a8f37116a0f7401c848b1db604ac8468ef8916b111488d91268fb3111479f85ad056a35c479380610fb20f741f28f4b223600e424480791ea607bc79b848b1db60a740958ef91eae1c6c7aa86a5116a233444c85cf0cf219fc7a88f4f0be2167423e90af0d6a131c17680dd02451f6615a8f2700c21f6476d8035228607bc03941e583de01840cc90ab0b8a095412d81e4a2873b6c79f8f3722863d2c0998ef901b2471c429887f113a46d42225127a24e3cfa8d1c0d923891f6615a8f2700c21f640f78e8f807201ca3ecc2b500c23cfc2228f37025604e477c8f4b2236473c0f382f7094e090c09090ef02c605b444b83fb1d6e232c8c087d923463a3a88dd11b0889473e7aa8f371eae04e47a584451e7e1c9c7a98589053a457c35291cd9132233445ac8b50d7d472e03081ef22a1205e41e8816a3930e940c5515583220ee4406884b038e45541ec51c7856a018422283e50b5a0ee41ec9139092a3d548e2c2f7024507960f282e106a9449e2d69126a3870ed40c551c1881210c28dfc05d00e9429e0c8824b0cf2429a180c03907f60c028dec5f11f9544762d6911ca27f203442581c7038a0f641648249092a44fa852d0a50ba540b60cc82f7205946ee89185d0a37314ec8dbc409087945460cc9150a27f44fc09051b5a2be46b28d3c3b9234d46ce2078634a1d7123c87551b18322071a8bfc1910b5e45fa88dc58922350f5e1dc82c907ae45128aec5ad223d0f5e40b883d07ad446e2448f5287af21541eb41e780ce066417b81e69caf16b485b42b59cae457488d84951e7e11141f883b90b5a013c1ec8853109621fc465889d0f8e457c15a8f52a35f056c07c51ad89223d4a89ac0c50045446e2228e5722ba12dc2e58f3f080a446c89a8201088a0fc45cd84971eaa126477c82eb096e048425d8b9d02e21c748d5c5090ab144d689a81311df2019c1739046a34f12641ec5121832244828aecf4b1cae111479f83e9234e1cbc7a9915d22bd469e72b8f37026a450c7a5515f8b1243ba8aec04f088a0fa48abc5ad224945462e39156a29b17cc27d47cd913a21fc3e6806ca1c31d7431a50698f9e43842e85065a1c21f3a7a6c66b20c922be28884929157010c1e7848f23591f862909068888b3d3479f83b9088a011c8a88e5700be018477c8f270b7622ac79b87370e421cb47a58f551ea6126416a87e09157454472b88ab229a3d2a455c44522a2395c0308f2700be3be41668f3f0b76011c1dc8f4d0e3e1cac7aa8f53093a1f8635286ed234e230a325c2490b7606441dc864b115622bc460883d109e20443f083db0392042c05f514d888a017c0998ef8a26f0eac0c1464b8bde19d432548a3919a228a222cf3f229a0f747a684450e6e46aa222cf3f22be45347a58f4d07ba0f9c72b8f37088a3c9c02d85bb226e3d5424b82cf217a205c41e88c70dda1a948ae5137a26e3d328d6c40909f5111601c81f300f1110622084eb0889457e8af8f4ca3573d2c1f38e5703f646a601c8078a34f22b442883daa34b232c3ec51a3810202da8d0c81d04f1461e0c89186a33f00d403c407f80fe02ea45dc8170d7e20f445d519d82da047a8c9c03900e920d646e88350669453e2f18582a29b3d348a7914d232544f60c8913ca33714b42ac51939e7e011c79b911b00be018477c91931e4e3be438f91711ea9446e79b8e572336446a3f2c83d0fc9466e79b8135228546662c985f10d0a18e28cbc2cd2289465601a8074a3231bfc17f514fa2a2395c7a6914d1e6e453c2f59190a29f3cfc79b9195232e3c9c79b91951e96453c8bdc05b22f5465e7a581f300f200d409c8edaa32b1c7c7aa803900f207cc793913b80b644ec85e519382663d2a885c6ff09611ee63dc884e8fbb07ec03d47b991821f7405b47b18b76016c0c883b90102092488587b90f6e1ec441e887f119a215440a87db07b2072408580b6a323100c7a581391db6463e01a8072a31b02ec880884ea31713c427584aaa31300cc0395187838a09ec40ec81d101946162dd805b2239460e19d8260a30300cc03a517f859a071a8b7c4f10955231601f916e8abb157c2ae855b093a443c1688853118a1bb28bec31d030545ee89c9131217945e62048442a17b064485e51778bde184a8bac15b015945ce0ad8182a2e30ee416a910f228a44c68988852a2df10bc1e7516d82da04828b5c53309f544ee89d8816a2d316cc85b516782b600ec056511da23a205a8b2c04f216d)) (q (ReplayFast.packedGroup 6 0x92405f81c9205e03fc8e951fb876a45c629f818aa05f40bc05f4f259e4a0ad422a83fd07ba45c2817c163205e07228b8d1711e8547e61fd8f40a3ef0e8c1aa51f5817e03fc0e451f38a7e06128f8c05f00e547be2868760a3db3f7c8cd51eb8fda3f3a8f4c5870cfa1732171c2e30245479e02b917ea3cb20dc3f551bb88aa17ac8dd51e382723a9a8ddc45523760f7475d8f2b21923d0a8ddc455056a0f748dd8eb11d6a476e34191d5a30e175a8ddd1711e4a1a0c02a85ad23a945c68a18683108e45c28d4d0b70cee46ea8c3c8972267424c7a64feda126225c8774c338be2445a22ac2b5225e11548c3806118663aac8d48eb500b207cc0f78ebb1d6616b434185d7112e424c1ec84991d7204ac2458ea69867461c8998c3290c7218c2294c33856a44bc22a8fed1865476607880e09def16242e94c339dee01548ec4b538d06175a59fcb3f16a603fc6194b3f8206040459f5187a30e44bc22a91daa3c346c489883d8a3b73fb4755518788aa44bc7f691d2a2ab114c2e8841523b51f6e3ed80baa21f2a7c0818a809fdb2a7c08181011502287477dc53b074205e222ac07b225e115475582b51df6443c2458ea703f604ac759445588aa3fb4899c1f300f53fb622a80611df644bc15a9155007201e40f78fec88ab115403d400d801a02ea884c03920ef165c1e7445588aa3bec3988f3308aa07ec77d87311e7a115477d8731225e3bfc02891e11e91115615a9133225e4554028824923c607144088865104200e403a801723ca020483b9109230e09e41d5821f015e10548818163031614fc22a51e59fd6478e2d785bb1e8544ce79283e11e553fb6245913302563fb28eec101150941de74883e11d193fae12490769e7307fc03d4efb856a3ce477d8eb907be3ad279cc03900c201e40f98fea9df70ad477d87dd1fd53bee15a912f1df6014479c91dd07be3ca48f0c5bb110e440c40a885323bf04041ed51dd82663d028edc585079d476677e91d78b5a1a0c8ead0b72246175a8e9cef500a641c477b51d1859a44128e7ca8102162a7a8e3c28701c147160f991b580c201da8d6c1990b8a458401191a385160382006d1010019465e1e785a1092545c644b85d78bae156c2ea51698a7a05e279ccf3507be3ce277dcefb07be3bda206c40d011d457e6b58d6d09f5455677e83e11ded451629d863ea287014c124913f8b5e0712899cf3b07c23cd2887cebb07c23ad2884c8b51eb9441e2d68683216e218c22b510380a609240e29103017d44167a691311fb943ce12480810b7641da876c7430d521d02864c05520e142e68308f4ca15716741e74f5d8d061a047ae4edd82723b7276ccf4102723b62853c5e30e3e1cac35a8582a10f13a4278843ea103237c83ccfd9109141de05d910303893fae7f58f4107c23d62838cf4d0b76418e124906190aa205c0e2505d8b8a078a7efc4df1fbd41363418f42a07314b431f502f859204827f6cedd07c23b627f5c3eb07be3d0a7efc4e3087d192e029864a9f9b014c8824f4b80c6442246ec5af220d234e01d8f4a919b16bc85348cb87f246a22aec0590ab9232603190389187018c82648c1833240ba458c74f1f9922b603391a2912b0f948af4893809a44f2448c05b22e122261dc910e910f016c8cb487f831e417243ec745210121ee27f8fea90f31d2484347678ece41e20abc14502ad05960a3816482d7051c0b5475b8e8a1d6a0d1c18f034506860c781a0834f063c0d34159828a056243bc3071fbd05a60a3816882cf051c0b341c9832207221ecc3b907b107160c881c4838706440e1476f8e8e1dba3bac7470ee91dc63a387708edb1d1c3b648498e8a3fb23abc7450ead0f6e1dc83da8eb31d143ac47738e8e1dca3ffc8490ffd1fd642487f4904b2224412485f9112221a41ec88910bd1f3e41e87ce88df21fc23747b790fe1eda429c87f10a51f7e43f87de8faf21fc3eb485d91622172414c8c91051208e46988229033234c40c485b91a6216a41bc8dd106d20ae46e882a8f6b22b43da4875915a230a432c8c110c9084646682108fa723343e944079196101a3d6c8cb0f5915b644a856c90cf224c2b64857912215b226ec87d09b920e643c84dc906f21d426e482590f61372411c87709b911be433846e880f215c203433590720cd240cc83706690a0e41282828f6b208c141421190320842006c7b500191eb63d6800c8f6f1edc006502d80aa45a27fcc05f23113f7602d914485eb0f9c17a4f57832e43b27a9c19921553d463a690c8834b163c0d24f4f8e9643ca7a6c05b21713cfe3a490709e4f1d2c83b4ef98b82418a129c06504a503860a880e08d6b1d3435a421d833608723bcc74b0ef11df63a5877c8eff1d2c3bf41e38332078a0f0c19903c105860a681608377065c0dd41b9832e06e20dbc197036d077e0cc81de8bf71d3c2fd47658e921d923b1c7490ec51d863a48760851f067414741b5832e06d20bcc14f02f11da63a487689d6f0dac7ee4d6f80ce40b23ecc5391e991aae033906081671d2c05944b38a2e3fe2222c429079d0f4e1a4834305f50ad689983dd1e7e0ee422285ad056a12541e9885310fe227429987d900b63c9c0cc80551d6e35bc89485d52256417c2c285890cde3d3c7a88f531eae1d742e284390be218d42c1842d0d550ad679f87d900aa3adc15a8ef900be) (q (ReplayFast.packedGroup 6 0x92c7e2903711323d047cf8eb51ea71a0c1f085d09e8f3a8403f8f4700720fec03c4f47808e018402e8f9f1ede43cc76643019d4201fc18087e31f0607d40fd81ef1ec63f047b7858b0b5e3cd44009037108e22648a18ecd1e8e3ebc34185d107c23e7a7a3c07f07fe3d1c7cf4f4b80a6223489e4f4580a63d1279ac02f044a423a3f1c7e31e6a3f027a3c05b00be01d4012803700663d8c7508225211e200442390931fba0b247a5849507b53d0e02b82cd23611f8e3f18f9e9e8301fc2c484891f8d1f8e7a08f6f0b5e01fc02d848907f63f1c2c48f4307c23ebc8c987e300ba211c76688970b9e19bc7e4855108d610a47508f4581023faa7a1c07f09123f1c2c483fb1e823dbc02d85af0ba6225c42387e29e8301fc1fd8f3b8072018403a4f3580fe3cc63988fc89e5f0fec03f4f2d84f242a42eb4f2b86ea3ffa794c599036d3af681b88990ba13a9e238916a81fb14448e0407f80723ee403f8f9f01fa3a9c7e08eb980be0ff403a4ea79ec616b41f2858b00723a9c7c185d31132225c81b909321163bcc75c829b1d7712447e34eb9834e000485b4ea78b160f942d6805f23e201d40f78f6f07ee3ebc3d8c6830b6f461c2e840fd9f3e01fc7dc80fd1f8200dc8f885b703d63dba2dbc03707ca017c03a83f723b63eba07ec03700fe07e48f8407f9f3e3c8c3d88ecd00a203f475080331f721264258807f0b6e3dbc03091c500ee3f040f585ad07ca3d8c1ec858b1fd916de24c8051006609242dd85b71f82418c3dc8faf0b2e11122dbc5bb07ca41841ec407f9e461264766805107ba01fc7e085ad07b2215440b85b7227a3dba2dbc5b707ee3eba2dbc07f1f823c8c24c84490d062ad434d865d1ea616da03fc3dd1e461264766805108020f5442788550882440440b85bd1d4e3dbc0f980610882078c8c7824300fd3a9e02882490b7647d23d8c0fd1d4200cc02e80731e463ee43d88f631d4e0f7475c8f6f03e63f042c58f9f00b212642d68fed07b13ae61ee8f9f00ae1ec47b185bb0b6e44cc0fd88971f82162c46685d11f8a1a0c75ac4371f5d3a9e07e8ea11d1b01748c047b989320f7c1ec47b183ea16da07ecf231f7203f476687b10f7121ce01b80748f73017474647b19f3e3ee479187b1093212c451c47b19f720f747918eb51ede04cc7c181f503f63d8c7e0802f044a21fc40091331f3d03f67918fb901023a9c1ee80fd02c61ec43dc918f10e63dbc75ac1ef0b6d21ce7e685bb1f3d1ee602880611f3e3dbc24c85bb04921ee41ec47b190e63c8a07ecea707ba3c8c7dc8f9f096212640998a211f0604b407e8ef31d6a1ec47b7806103de463a75ac035005e3d8c0fa82b11d6716940dc4ea7816a02447dc8ea7096201ec7918eab026612f47c18a21063603fc8ee4eab953e040450e4ea780f63c8c7dc84b11d4e04cc887831b1f053a9e2e6833706860e941cd823d097a293c5498e9184da298a746c075006a21ce0968ef290a316940db47e3a32645fc02f8f228bab0b340e345b782663e0a260c03907fa01da23dc5bb00b6092c85c44578c561a6a22ac5ad07c242dc427909310ca225c8aa43b384ba0ae62e2902a855f097482e41e58046043c06741c987420bf20aec70f08f61ac407040d180b2469a05ec0bd039211541ee82b51d6a0ae4755805908ae16dc75c84990baa472c75e888910a21f8c439844119d2339c03085c503ca4584164812d1d4e00d415783b302ba03e426080d10a7e04340b181868bab02f415c8eab0b6e3ae40998eb28b6f0fec22a44579d5601641ee81f323ae3aea15cc0bd0392018422a845707f63ae415c86ab1d66463c8f142b9817a072422b845507f6018401c84411d7235bc6748ce70b8a078c8b0825b04aa0bb417383551d6604e439f82b91d4d115e05e81c908aa07cc0f785d51d6612dc22b81390e7e124475344579d6622b48f140bd817a0ff422a407f80aa0f544279087220201fc8d640bd8392018422a83dd017a015474681ef2396462422b8f5f1d2216dc04090b7109e440405d82431ea61102746c45507f63a3277ec4150c693b761cb83b69db3151441188829d1f0154816824d23193a3622b80bd039211047ac8f3b02663bf42e28199056a3b647ae8e8d1ebe125c55a873f0c9e16847474ed99eb23cec0998efd0b8a06642ce85f11d1f160c79d8e8d0d861cfa746cf59115a3b7222bc2b5017a015422a83dd23ad02fe2e381e2817b115405e84b723f102f60e480bd03de018474740bd88aa0f7415a8f431e6a413401c85d7112e226c8d2882110ca114c22b8f41056a14fc7a480bd049a3d1c05f86871e8a10647468ed902b63afc0c2853b087d3c9610d85829deb13a42788442817b09ec05e88c58756231275fc409082245d205fc4bb156902f605f80050179218e43190b69d6313bc27c843e9d1715dc31a45cd8a7605e20e4c1c908aa17342eac3fb1d7117360e48eb1056a115475a85cd07fa3aea2e6c3dd23aa1a0c75d8ebf0e661c64759917b1d79072622a81c90b9a0fec79445cd88aa0ff422a83dd1e4a0ad40e491bb0b9a3bd424c805507aa3cac34185ad2126225c2ea45cd87ba3fe4745808107fa3cac02a85ad0d0642dc42790932202219444b80bb08a647a42e6824d082a3cb42c285891e5e3ccc2f88f310d0e43820e4c45507ba3c947a68855102e213c88085bb00aa) (ReplayFast.packedGroup 6 0xa48758ef280ff01fc20181b51f3e015c73f84371f5e0f8c8ea806c80ff100c0da8f9f00ae39fc21b8faf07c647541eb807f0f921f1c81b90931e9a42dc7b7855b03da07c47b18f8300563cc40d38fc705321244779486381b241123f1c5bb03890f5e02b8e7f236a0f5c7cf45f981b60a3a1ebcfc10b5a015c73f83e907ae00a477990b71f82214c44e848b22a90f5e02b8e7f1f820fa42d6911f234d0c0603283b285cb00ac40191e884bf16bc2c580df8d06174203fcf9f00fe3d8c20181b5055e3dbc2dd80df00ae39fc015804d214505d6297877c81bf015c73f8f9f07d23f0420185bd00ae39fc1f18ff923b501fe20180571cfe01fc1ee8f9f07d20f8c7e08faf0b7a166434685ec80ff3e7c18081b51c5e38b41eb8fc10b32218c06f807f1e46097c15382ad008a06dc861835502ea0b9408e425f87ae3f042cc8045037101fe02b8e7f0fc601fa06fc86300ae39fc3f18ef307ae3f042cc84030b7a06d418081971c5e38b400981b9054e0acc1568eb5003a037c35a85830bf20d5412f8175019d218e02b8e7f0fc6218c779480d82da049a3f1c3d71f82100c18081b5055e3dbc020904d1d4203642dd80571cfe01340da816d233a409c24a82c923c10f5e20181b5055e3dbc2dd80571cfe01341eb87e31e4620347ee81c505923b3612188c8901b100c0da82af230a3dba1ebc1b5101a3c8c7668ef31e8e3c8c20181b5055e3dbc2dd80571cfe01342d281b907ae43fa766c30100ae39fc20181b5055e3dbc026804101b206e42c2884a901b015c73f8403036a0abc7b7804d02523bcc020880c8603015c73f8403036a0abc7b7804d001e018c7cf8f2306023f041f487e3101b06e42c2880c9d7716941f984449d43100c0da82af1ede3c8c8e88f82860306d40318f23001e16643f181b8855f019415741b58602418c7dc8ea106023aec7e0910f1f5e43840da4ebb80ae39fc1f881b5836a3ee475083010086015c73f8ecd009201b4098813b00563c8c7c191751ec506d602b8e7f221a22740da8fc107e245fa0dac7c721263ee47508301036a3dbc8878faf21c23aea8bfc1b51ede16bc180917f0ba53ee602b8e7f004e0c040da8f6f09163ee47cf85bb231b0f9c85f430180ae39fc779830110c5450601e81b683430a640d043019de60c047e081b51ede015c73f80291d9a01248a18815221a46a40364ff98d1a3eba75dcf4d1f3d06d602b8e7f036a3f047fc8f830d563c8c03f81b51f823fe47c186ab1d753cbe020904c9d773c8c02b8e7f091604c47dc48d383da06e2356c6ad051d06d68a080571cfe100c2e281b51de6234c12d886291a7015c73f81b51e5d096e03382e722c106d68d6914100ae39fc76684030b8a01247178e2d11a6019c0f1916104b6095417382ed06aa3e0c0da8f63005601b43e490371e623aea0dac041056e06d41bd863a91a746b48a080571cfe3b340248f2309224634469802500563acc7b148d380ae39fc7668049235a3c8c248918d00da1f2481b91f51ec647a443f88d31d4147d68d680571cfe3b3402491411e4612448c680411d6546367e38589052247e43e4903723ea069c8c651f580ae47d473f51f980ae39fc03691f5805646363f18f62857701042d182bb037145067cf80571cfe0fa42d6918d22823ee28c6c0571cfe0fa42d68ecd0092447c8c6514180ae39fc24591411de5463602b8e7f00da00ac09d918d1ec547a62c58f34a3c7443444e85d6a3bb16b41f4802b0b16474a10ec5f90439476e1ee85970bd93af62c585a90cf23af479a51d7804e01240364863826a3e0a201d1d510c61f1c8498402a3ab015c8da8e7e90c7015c73f8863236b013c7cf4863a36a015c73f88631d423f16013806c880746d47e284031f8216a485b8f9e8f9b012c01387cca3a741a403651bb80da1f2481b8f34a36b100c7e091ad80ae46a473f486388063f0402b8e7f10c646a61f48f9ea34f015c0368e7e9e8f015c73f81291e8d46360f48f82a2ff162475d486390c63e7a8bac15b01b245ae15880f890c700fc02b8e7f1f8a100c7e085a910c63b348168853113a42fc22084031f82015c73f802b00523d8c77985a5088a0fcc8aac4911f7222547e34863810e015c73f804f1f8a100c7e085a922aa00a47799175082a10a47d7867710c5455602b8e7f1f8a100c7e085a9217d44862d491a8a21f165c1fa8445807e1112879c41f1073217441c50e180ae39fc1f6906389163ee2830c5b5224141760ad90e891a7087c469504d83ee1664817c2b103713cc614d8f309ff3015c73f813b026a3ee42458ef29e6316440d344039e62015c73f813b08063e0a7f6c5b31f9b009c85f4f319e623ee27e4c40b0bf53d7e14282fc9eb344cc3e34f4782da3c8a7a0c06d215a0712797c07f1e450c0602b83011cfd3ad60948f22860304dc18047e380ae39fc09781291f060ac477944038e663f22180c7371f7101fe0948ef280af3e7c02b803300fe1f8c7c183010b5a16ec7e08f6f080607ec8da430180fe1f8c7c1830121f23f02180c057006601fc3f18f831e820c0400b806100ba3dbc7669143101e211c81b88971ea63ebc1ff807b03ea3d8c21480af0916087c779803110fd0c0602b80331e5e01d202bcf470fc63e0c0f78f6f06023c8c02b81fb1f8216bc0fa8f631d4200bc112887f1002211c89e8ecd038a)))) (q (q (ReplayFast.packedGroup 6 0x202488685b521be009468f91bb23ae013c21b8cf09a3f341c6b383e71a66010c68f8e11026a1ccc6d84d338e6e361c09a80430e6234ca6c3c7311b85359e6b387311bc5359e27384f51acd341e2c78f35100a1f5411480251a0e026c00291bb0e4a1cb43958e1107ce04ec6d54d7384520cf41a7823d09f2139c2188a4c9a1b34346e383ed1b9534361f183e71bcd341e19e834f047a010c20c82290912341c68d81371bcd341e19e868d0e4a1cb436b907b1ae6370c14c8d32916305440a988b11a0e41146864d73977a181c5df4d0d80d634340fe4d678086124a686c7331b0d341e114833d069e08f451548b1a1be05440a988b1208a341a458c15102a641146b386ab1a6e1cdc0988d728b6b16d412190df1162343471c9263807231c271cc675045209e440f9037034a37ce022803918f5343601c8c9a91630d3c1a285b504c6090c86f802524da4954458858f211e201441082790cfe19d470c8cd31c72375c02791bb07ce1cc47044baf9a2e04d46d548b1808634340a8814f026a04a46b38d3705ce04722dad0df067a0d3c11e926d24aa37cc33a926f116231ec5d785b51ac52ebe936926f116231ec19e834f047a437c6f9867524aa00945158baf2056498c0f88d071acd48d629192349a0f04d4683526398f6081c1738d370252341e0218d0c975f169c2e08d6b1aee013c2c383e923a522c6458833d069e08f486f926d1be6495433a81a5100a208492b827d09f213bc21e8153029e033c1d5814d029e06242ab8d06916349bc19e834f047a437c9368df324aa139c27784f909ea22c40128cb318e2163c8478801108e498c5d78cb724e301348304baf8bde19d4659858f004a423c81b8899100249c466585c103e240ac65d8cb3031e005419e834b0086165c65682bd0b060a64351897b175e1ebc2d8864919b61c0c5e052718b5217441f48cbea4c70cf41a7823d02a6053c9318b66a4df00e486f5257849a09e26f9d2551456334c27c84e70072010c64d8d2b24ae10c46f9925d8832293292bc151029a053c09a8137025236ec7048d530aa6047418b8186903b092c5b345b5849616d40268279103a071286fd0df069e05441a2815324ae49741315257a4ae49ae27c84ef088d498e12680cf195549569319255199d498e11282291af5497e92f824d0492368292fc4f909de139c27a8ceb049633fa92bc153029e033a86fc15102a641141a2833d069e08f492f90df04c2498c0a8815324ae49ac0115257996e32ac6598249044e495a935c33d069e08f4931822911e1499e0a8815324cd437e931833d069e08f492f84f909ce10dc218843702a2054c9358229130a10648228d911b8e008c15a85bb00b615d40d283cf10020f7486f526b886e05440a9814f19861a049368cb3044e008c9358986a4db05440a99044a4d719740675269a15a01b2933c197004549961c383ae930b05440a989850045498e19e834f047a05440a98023199e065c6bd9261844a23c292fc15102a649760cc8022a4b716b485f52598276331a92bc15102a625dc0115255844e32ca929c51310f30de443c4623812e056230bc6170c46160a928c4ff1fee1d628fac79723e9493e29b86ff023212ba926c79706fe146c91690170d8248ea925c38305ae0ebc924c82f1085491e3a785f709f549160cd819904c1490e2808e7ea483044408b8022a47f14843a381450a02208a91ec21904cd48ee31086150b0548e636486db0b05315e28f852118ad12061bf851b0e92189c20484810ed11fde3fb8548a46f02940b044eb89e213ac257523582d648ce3fb8544a46311c429984c521ea12b487bc6e101f643da8bcc45d22f145663449158a45f14543cc86cf245945d63a29174a45b0dfc3b2522b8a3647d2914c5a30375489e2998446a44b19ac1325223874e09a637b85350ef90996134834304c948863c586f71e9d487e37b87d890fb13f475a887ca43b072c17f52158f22196c90a5175a2ea1d6290dc1cb24330f4c13152178a5e1e3490ac3a70efd481e2869206a42711e4070521180ca077a907c645241b0e542948772a417104404752098b3e06da7b7c0e31edd481e3d09016a25b15e489652058a061d62901c6b10bf1480605a9032a3ff1be43be51fd8e8e1d1463251f98396098a8fac37f202d4786281887ca3b7179c10351d58f3221e28e8c6410ee51ede0eb90e68adb1edc2b651b58c4a18642c151ad87121dc242ec5f10b3618d2250c85d094146a6286837d0a5e1e1c1d190170efa1dfc30e8ff88f3b0df43ce51a78c8a1dca8c2c285058145fe36790d0a2eb209446b515583a20be2870c49309e210c2868c37d0f3214343b2483d907a106a851c2db21a21dc2831c82f0ff51e76286879ca09b17140f04ff98b8641ba7e3c8db0ee53f061458ef388ea03823cec79d1de53ee611b859f03713ebe3ae82389f3f06a415f4f8388e212b27b7c6b705813d8e07182c29e8f01940114f238c0e1d4a779c629202d3ad646b885f0a813a861ca87711fa605aa73fc0e902ad38be1a4823891ab2094471447f88fe13ea436c6eb0ee10a561408834845b0a5411648399072106a42ec86d11c520f641e88d6883f235442e841e9c5b08dc21dc2170c69100e02190aa87af03ec37082fc836b072c130407f8b3200dc0db4057836a100c02b8e7f1c5e38b421d843900fe) (ReplayFast.packedGroup 6 0x12c4c0904518f50abe0f682ae9303025427c84ef087a0cf41a7819f046e16d4024809524b2164c2f886850b7a466431b8bb7077e0cf427385ed250207f21e0c5931301012e2da8049012a49642c9834f02a20cf40a9804b07c6343482282370782375c4c0c5f10d0a361c31b43c189f213bc320843c809702540249259009632fc0a881530782411465943c1809e16d42c9834f067a067c015823700da1f1c3e5909310ca2ebc66985f10d0a18dc5db8f4d196d012e0258d7f067a0d3c0cf82370782260468f898493030cf41a7819f046e02542da804924b2164c0a881530796008c0cc857f130217a431b927b004e36346f1804d0eba46ec2c88ddaa4f7009c0279110878305440a9896116da0f045b54d7f812a012492c85b509f20d3c19e84ef09ce13d4936823722be013c01385931fda01b46bf87c70be21a14849927a975f19ec229404b80961f1c8498225043e02542da804924b2164c5d78fed24da35fc2f8868524f718dc5db8f4d1ac52ede19e84e7069613d45db90aea4cf466421e4baf844a05440a990451ad5012e1128095009249647e2804f009a012c6c68d6b1a82499c3558041175d34ae6bf8dbb1e5e34aa92ccccb192637ac6e7804f07c6009c0a88153208a35dc888d111237546360cc8d72a15b496465d4ea1825e32ea6f9c5291d4135ce2c9834b09ea17c42c1872d0e421ad2691c06d215a41825dbc6c10d6a1c643b240e5844a290a04ac0491ae6324c665802724f638642da834f02a20cf41a281531b9e16cc07282630332025240ec151029a01048b540e5809235cc649927b1c3220740cc85b31996009c2da834f02a20cf40a98095a08a109c011823700860254244918d1c0102566918d77044a063c02783b9004e0cf40a6834b1c3a0b142c8829f1e6a2edc56f80e5100202543d6481da4f601246b98e1919960d3c0a8833d02a6366482282371aee0804112881c9ae735cc93d926a99d732dc6d08d8d1d1e33aa6b9c153067a0d3c6b982370b6a1a4c93d814d068a053c06782631be63be2944c7a703094a169429287149209bc54b528784da09c452952859486299c1398a5c9ae735cc2da4dab8b6642fa6b9c69309ce13d421383f5080615c46d58d72a5070c5416052818e661cb43b2527b8b6a49ec1d94d87867a139c6c3527f8056009c65950a1809e428417a527da08a08da93dc33d069e49b411b4bd38e32329a024c5b5069e054419e815317a601248229279846e0eca024c04924f2322c1f08c86a4f349e40244bd382a2054c8228bd3009205340a7927918e2326c63d8c8b0cf208948f483eb100a323c410827d0756061c2aa8ca6a4f30fbc93ac3e91b8d2f4e024926d17a60fa465f915989f213bc27384f522be375c2c591e90cf216a475ed0371132173a5e9c33d069e49b411b80490b6a0d2c6388c9b18f619e41128c8707ca323c834804318ee122464f82c5053e329c34a8bbc809349b45e98049196600ac92d8cbe876716748ac404997a649d42e584f909de139c27a915f05ca3af402680490096375c6c68cf11a820abc1d982e7040d49de04987aca4eb009c92d51dd809e4772939c26d149549be27c84ef0879233602d88cc9d1f02047474bd398e216d41a78151067a054c822823718f6089475e8c9b0be22f4c3438ca697a716740a881530c72109c645868317a6261c1e0c3c10045498e021863aa2b3109c8ac525d809e0f6292ac5f1215d474e2ce8e38a1bf16ac2e950698b3a0fcc71cc427079d37de2aa83b5030d361e3958d86932f0b3c4cb4df388be06126f3c4f909de16f421e4db18d0a17c485385ec9b570cf42738693084e1cac2b88d878e621d926b9c6cf0925345e33885ce8b6b437c2da8d169a6704d46db4d17804a011401c804324aa35ec64b8d271a2e04dc70280250252353c0a6814f1ba6013c03683e3026a37bc87f8db70aa60c640c34d178f9240dc84785911c521224683c1371c09207e040809a8b6b0cf41a7823d21be207c931822909f2139c01c85b5086249746454cdf8d16329a2dad0df0b6a207c01c9263045200946f9818f0086069464383b91a0e10dc63a808119bd341e02a843718e9337e6998c76916305340a785530309207e40f8cbf103e437c0128d67199622c41f38cc70e62337a458c025009e01b43e4903724da32cc2c79255211e32ca40fc5b521be00944588d07103e345c6b3843719f1359e027867f0b0e0fa42d691d29a2f013c1dc8229004a020468b8045008635dc691818f034a34ce40088050f5a1f5407280989a2f19fc2c383e90b5a41a48eb481f8452373c33f8d33101e207c13c82430086345c21b8cf12286363409481350b8a40ac6a082e71b5534ce27c815109de139c27a8153206e0694822915e9a0f341c6998d729a370fbc6e74d0789f2139c21888b10452437c19e834f047a341c68d83e31a3f0f145e74d1b809e05440a98deb0cfe477482282b49a0f013c20c8deb008a19fc8ee82b4916308a42da90df004a0cf41a7823d09f20534273834b1162067c0c7858f1e6a20046838d1f0862359c1dc804f23760f8c6fb8043058a346c14f8adf176e025407287ac9acf13e427384310b1e3cd440287d51002063c1148025067a0d3c11e8d67004a053452689f911e6106404a80430f5a039468d4d67800a026c699c4191b8d347e458858f1e6a)) (q (ReplayFast.packedGroup 6 0x19c6a7806519fa347c64b804718ee37bc0a78d33199e009c8eb8081143a242451a87c903a21ecc0828a809a8f367468f8c9718ee37bc6e985bb1a663f346674d1f8b6a31dc6f784ef09ea017c4588dd31a9e38142568499153d16d668f85b49a6700fc21490ca9a3f31dc6f7842919bf0d3c19e814d02a602b4058803d047131ee24587371a66349a401c803211d31de63b8c7b199e0d3c19e8239193f05340a9803f015531de0a88153208a31dc66f8d4e98ef112427c84ef087e017464b8c9f1b3a374c63b8f59008e01b40148d1b8262349c2458e0499bf374c63b8c9f1b3a018c8648cfc98ef337c63b4c938916324a66fcc7b199e00f419e834b1ba60f841ef8e151c0a07e42cc848b091206e487c82c0993f112427c84ef24da019421f4c938252349a63dc091192633f464f8c7b1b3a01940244c9f993e31de63b8c9698f7327c64b804d004e31ec0364c9f992633f4048805d0b69324e05a84491d61320e2488d2698f71f1c8498f4d1ba531de1f18dd298eb14a40b54c7187c6346a5e9c5870ba12f3e6a981311c112ede283836b0eb12db608586eb1ab125de7eb83ae8f6312f40808d4687b70f848834275829a053c0c1425f863e0eda0edc3e31fd9025602481db18ea019463f806318f202543d8825f03ee320c1668c7104ea325c114833d069e08f41a5834505f2291a12fc04903b631d40328095067a0d3c13a823d008e325c638822907b631fc63d81a51002211c66f825f18e2325c11484f909ce322c218868108322f5a3d8c049001e076c63a8065012a0cf41a78275047a325c6388229190e31fc0318c79029e2c347948c7b034a200442380ff1fb90f6e63f8c9b0cea1aa213ac0950092076c63a806518fe018c1a7834504ea326c131824b17a625da13ac0950092076c63a87b100c631e40328c7f190e320c1668887102a214c2dd8047220a0f6c1ee849904ea323a4c2c69308791ec600d85bd1ae51aa612591a120c109d62c9801b069613d42de8db0812b01240ed8c75190e019463f85bb00c631e4638801b192609d41258c9b012a322c1f088911946170c35485f1222e327c2c487b08d5301240ed8c75190e324c04a8c8b07c21a0c0328c7109f20d3c19e814d09ce053c11e8c97086208a420c8b6d179e2f5c10284051bee1a8204ac04903b631d40328c7f18e209d4125809484eb31d40328c930d5209d4102497798f231fc64384ef068a0d2c27a8ca3060612d424e884d85aa2fb213acc750d52019463f8047190e16ec0e288111042213464b880f206e47a463d859f001e05340a78275043e45f40dd427598ea019463f8047190e16ec0e28811104209e413a86830756322c653814d029e25da354c06518fe011c64385bb038a2044410884d192e003c35482790cf21a0c64d8437191525de2ab818883b7076c643484d845219fc13c46a9843e2eda2aec14d029e06120edc1db191e02d427c814d09de053c0c28553087d076e05a84f909de10fc024897718fe019c63c8499096e13bc27a84ad18e20d3c19e81db0486093464d855d047a325c1148a4e8abb0124638834f067a1a244c2855d192607b493c455d8be2019c63c8499008e0f942d683d5109a214c81b889d23d2225463d8c9f0b3e07a48578c830d52328c2ae85d2930b17142f8866d00ce31e424c8047069613d4826898507aa213481b812d18ee347c64991e918f6167c15d90af0e061ad268fc5f10b8a0d141a58593231a42bc37982fc930b0f741f28d8683b701244bb8c7f00ce31e424c84b709de13d42568c71010202d4023834f068a26140e681d703b6099c68f86890176440442783db07aa16b41ee8d87992635fe2c985ec9a3f1264638834f067a053c11e8c9704522f1407f8b24976f08949048c7a930b01240338c79093212dc27784f5095a298a4bbc0490b7631c404080471fd5242e0a8814d005249fc8b58cac84bf418404ac4371935012e2ab843e8093012c2da80490127167401c83f71c71012e02480930332012a049c34f068a054c0a78093012a098c06740958126097c19e834f24da08dc04a8153029e033c3ef865d14a6242c3418dce8fbf13e427784e709ea32fc112915e81270cf41a7926d046e01245db80930fbe0894478804a926b33e41248d988fbf358c1248ce681272edc1a2834f04c20cf493682370b6a13e40a684ef09ce347c2ba857b0afe25dc49a82250126358c6738053088602ec3ef8815130a358c8a18d769a3f0124025c15102a6012a5dbc25f197d261634286370cda1b3c4c0c7830ec9097e27c84ef087e0cf41a7926d046e025402485b504be49bc485815102a600e4011926102a6053c6bb8683019e1974491490b8b6a17c419e834f24da08dc0248151029a139c1a584f50b26379c342863700720ff41e085ed03f61b3c24982bf01f1097e27c84ef196e32cc01c825f19960ff448583df198e0f0421e490b82a2054c485425f87c2461c12f42af8cba098a04ac15102a641146618049069e054419e8153046e0ad411288f1009700e40114049812a012c6458dc7009e2604661804924b213e4277843d087e26148a98d91055e444415a4985812a012c645804924b216d41a78151067a054c686927d078126060a88153208a49fa025c04b082a012404a92590b6a13e41a78151067a13bc0a99045046e499a025c15102a6) (q (ReplayFast.packedGroup 6 0x378c5e791471bbd1f265d78dd687ab02dc1ea80270052078493f8cad09163cbc85643d5903a04141ea842b24de0f5408280b70b2617c434287c9085e18d212ec153029e097403280ce8f9320741ea8105029a054c0568633015515962f8833d09ce259c3bb906e87ab012408280b7103a32c42b287b300c60194027806d0f8e424c027915307aa34ec24c83f91b291ece024801b0b2616f42f885830d0a13e41a784ef068a1ecc130866d087e116458686348f67012400d85930b7a17c42c18685069613d43d986b50d8a1b0446990b10c6d1ece00d85930b7a17c42c18685067a139c3778719124241bc22c86348acb013c03687c7108e1f2402483b9016e13e427784e709ea213c6388067217e156c2b285b319a633fc6a991bb01021ecc069812f1a5532c602480b7020a30cc655d26f020a02dc40e890a98e333ac92f87e2909f01240329153109d30ce00d8593069e0d142f886850b7a160c2f68c330cda248421b81cd04c130ce2778345069613d4377877d0e4a1ad2490c4f909de24843364bcf89f213bc0c78921819610fa485c3f523a5222639b823503f9213e6d58da0903b003c01f804888a716ec85c43b38c6a029c31b42e587ba22d213dc197007a008a05bc0b703c304140eac14d02a600fc21780ac820f1a0c8ee40b9885e432a05bc105009202dc03280b9020e075465b8d8d1fda36820eac049016e019405c8105020e07540f08027005232fc6698cad119a16242488cd683c30124023806d0f8e211c89f824b0092018c6eb8d53179e22440978e350e4636ea0eac049008e332c6cc8e19004e348a083c049001e346c0838d071b9d041e1f48888817302dc21b8049016e019408380b91b9e332c6cc80bb804e454a05cc0b7020e0124031804701722054886885300da009c0148cbf196232b424585ad01a2331a05cc0b70172041c0ea81050be201240318065008e006c19e84e703c216b485f90b7004e213c2ce8cc30176219434185c3031e41bc77e845283c302dc05c810703aa0414024806300ca36346a090fb1bbe170c0c78de283ab01240318065008e090c0ea8dcf1b1a371c0f0913e83ab012402383b903aa332c6cc80270b763d020eac049008e01ac0a681d503c244fc65b8d3b05ca1a0c0138d63147a2484505806d040a1f1c3e5881d1042344413c80d324ed07860a6814f102220840c18683075609ea0eaccc31b22009c934913e820f31c493a8dea8177332c6588cb719b60fa444840b9809202dc031800f0172009c658812f121632ea05cc049016e019408286871bc6003c3ef8d0722a6366205bc049008e041427c84ef016e167c0838dcf19e232fc04080271112475c3e487c70fa6211c8d291431b1a019c6a080b90176090c1268dd70be2171485781e103a20ecc2f8804709f213bc27a912d087e2c340ea8635096a11648e74b0d8be2006c19e84e712ce063c837496789de0d141a584f50d6a1d743be41e1820a167c02485f1215e171400d800f069613d40dc81b71d62078410f8689013644b420a87030c6a48e435a488987de371c1ee8c96820f0124023800f020e0fa42d6888900ce3f342d683e91956447c6588cf51d4122261f48049008e1f7c0138cab20e232da3efc5ad07d242fa083c049008e003c0828ccb19f2009c683806d0f8e211c0838d4b00ce36642dd8892820f041467c8ccb0092003c6838e8f1c3217c4023802700da1f1c8d29093010202dc2cf801b00d613e419e84ef09ce03ec44480691c42171485781070486063c83781d507671a2421f41d58be213e4277866d0c6a10fc22c87030e02473c05c418f8be21ddc343866c820f04140078d07008e009c03687c7234a3d5205bc049008e04141a78345029e42c493f8d1b00da1f243e3903721261f7c1dc81d5048609840eb826700ce073405b8d77199633e46a5818f2376089404087b30ab62c3408383d8816f0ee4024804724fe01b43e391a5212642c42d683d90766339c6598d37010202dc083810b12ce1eb21d9c049008e477408282e50d060ecc66147df9b9e1f7c43f8d6a83ab33f493f81051a36496c024806b04020754033804724fe041468d806d0f8e424c00d8d77199633e46a591bb1d1e22242c88e191c4230cc70e4d1ba16201240078d1b07d2341e68383e31bd5346e6e78cbf07de371c1d991589a0f0fa41f390691c0133f69358eb1020a1a2451690b1145609bc51e4cf580da475c4854ccfa0361d6264bc4272075324e6c8824919e9320e01e859f046a06da215c42b219531ee019800f009131de0a881530afe008a3e6c4f909de16d602e843e820b31dc6f78ccf18ee37bc08283f7192e0fcc70285b5026e349a2dac5b51af6011463b8def020a0fdc64b83f31c0a05440a6813b01f20ac46db45b58b6a349c0218c771bde04141fb8c97004e16d469383f51c2a162c6e983f31c0a0f740a68c7b1c52225444c87cd206e353c88d81a698f7320c2dacc771bde04141fb8c9707e6341a082c5b5020a31ec67e805d00c6324a63dc1050b6a346c6a7805f192e374c1f483e71c2a31ec7024d1f8e6e0b0268dcd1f020a31dc6f78d1b1162374c70283e5026638540fd8db69a37325c0948d1a999f34cc6674d1f816a347c6ce834f068a09841248a2c9a3f04142da806100ce324e6e98c971a9e0f9c6498e04820b16d46a38dd30772) (ReplayFast.packedGroup 6 0x41d6320869aa0e3233c46c8cbb1b3901de02e8076a09b1be47504e1581523852823c5fd047940763f68fe4a03706cc36a82c29ff714e43bf4fed8f16416a75fc0c91d7d3fae0d485fd0d6e24d27f4c5e7035207fa7e6c20904713e7e28387589edf3f643ac4f59819644d27abc151050e3f9a7a9c50706d63d4c0ab4e39818e38e27aac0f3246d3d4e8038eb69e8f06c486641e380ce078a797c0ed01e6008a794c34904c53c961bb90dc9dfb0dd41a482a9046d3bee07b818c9d7f030c01148c183ce230403284529d57133425843018602230403381789d4314e43be4e8f86920cec1a78e049cff0d2419d82be9c7303040114e3585121ad2714c2bf058201040db4e1d874e407a2fdc40f0bf5386614380229c2b14640b04e0999060b126dbc6b705891c263848db6993f13c421e44f984c6380413344e789ce13e464f84309c0b400479283549c0301948b04df78f162c326f7c3a7203937ae14483549ac7358c1624de78a2a05826edc3552002375e10b85829ba7019c4604dcf92ee4212357c6af0b05372e02e8452854f0a9c1aa4dc78a7a0ea43c04dbb81ee0582333c6670b0536de38185829b631e2c80c4dab8df21f626d0c3831fed36763e183ae9b330dec054823c9b2b02a407e4d9187420d526c6c10b0a4e05a26c3c37501ee02a40b04d7b8c0e48126bbc4d30e85336e1bb8cda9ae703dc1614d6b8b0635640ec82fa9ac70d2411f4d598de61bf42c14d538c9e19542c141c9850a0722221c5330885353e1ba81b30caf084c11c46518ca2195c2c147e18e8e1f8263cc39918f1352e20091c483c316ec0f0410587c204125e9c5af17a512060a684809a8f0d7c9284d4187ce428269dc5ad1ea5336e36b8cda9a6f0e4c8d34cb18a2a32c2215c5a9085534ce2c490de824f16440934d2b86c639fa693c3751f3d068601881a09a4700ec75f4d1b80c64672171c0dd05c5014e029913c88df0ef42374283832a0a0a3dac1950f6908460c98210880f0eec203462386ce188a66bc52919ad21b61c7886c998714b46614c8b8a5a322a5d7c379175d234e1b588d28ef314e43bc48b18a1622c20c7c5c3031d1f8e02d87e29a23146c8fa4cb780be4392216c53b196d0aae2cf842c81b70aac06d4851808a2142686c373240d341e28d922c80ff07e403f4cfd87fa442267cc0451ead33d61ca8fd511b614a466b81690dc203ec2574cf189fa113c2a346238a0a188a675c505075e3fd43114ce7a07622d411b4ce581ea058266dc28501ee4a0a66bc3950ee1334e1b585070fda3f640ab8f6f1d6d332e0e590e690db14944364cc98de61bf430b4cc78a5e0e8c3be4cc38812116c2214cbf8a16119c2ac4cbb8a523f5446d816905a21dc265bc3a5019a05e2659c5210a8932c607b86d7092532b614389669957147c28085449937196c3c580b29927332466384fa991f046477d4c8b8a16116c2ac4c87a0ea05a263fc527020205a263dc4bb0a9131e67fd83b698e31514619d0670ee106d61cf81b4979f14f41d4877c975f1b443b14b0d8cb202ca4c2c349067206a411c496784c6099c0438f46926b0dd471782be92430dd419081a91c5e3e7a469c50702b11de633286f50ef122c6204845b086122260ac87f511b21d62432c4630ab1213e3c6852f0dee1de240ec4d10ab11f363c685588f9718cc79f47c98cbe160a3dcc45d23811ece37a91628f630ea429e80b30efa194c8b146ad8352081a2b2c2711545114e1d49168885b00f411a81ba85bf108c21684fa85bb0b7c19782dc81b7036c356442b8b0e3fa21eac06103e6232a172c51108123a9a12ec05f208d078606891311e8507560a8815304f5049e14f81a6820b016c89040b988b218fa05bc4270c6902560318126809302e475880b70092025408281e1001e10ac05b804903c2321c0ea8c8f00c631e40328c7f0b76011c0828c8b07be11ec3dc88911936215465188170b861f8c121818f194d07860ea80b70092323c04a814f21b6090c05c8c8b03c231fc64383df0781078612e80b9816e01246998094809331ec08281e1017201220f0c1e103aa13bc27a806100de017402f84ad068a0d3c130814f145a284451c81010ac907860ea82e500920d14030834f00ba09841ea81e109de13d402f84ad020a053c49a84531d56159669d824919c9114e0498c9307c20fac6e543d589de13d402f84ad029e297c53187b1142907861728049020a30cc0f042e598f601d463d810508561f320eac3d5016e075417243d583aa0f5445887cc87ab460402441d587f6075212ec4f909de097421e43c180b6114a0eac0b7020a075404a42e5820a22d404a41e189f213bc02e8446816f041427c84ef016e07843e48985020a20740f080b70aca0f042e083dd0b260cf41a28ef90bda07c439883b70f66073417283d48f670f743d947c987ba30cc3d9c8b500910f0608280b7103a07842b283dd0b2601ac65586850b7a30cc1e085ed111201222b2c90b1a190f56858928483c3041405b881d121607841ea80491b8e1ecc023801b020a02dc2c98cbf004e01b43e388471d6201946c690611bae17c434285bd0c6a160c2b289208f6710543d98049008e0f5405b8105197e30cc013806d0f9621943e447b3882a012402383d5103a02dc0828cbf004e01b43e387cb108e21943e485bd0f6601940318d8d1a82))))) (q (q (q (ReplayFast.packedGroup 6 0x41be289906ea6b317f483d535786460eda9aac37326a71b3c2898764a6a319ac1314255839606d4132834904a94d2e2f58204a4330e7c0e5831726961ff44718cd7241a1b843209218a6970c5c1ca852918ea05a405a80fb269606d29a7c78f0ef94d3635b92bc9e53059c07d921d19961ddc794504d874641329a5c34919953a861d186f90f1e3a8296bd2d70fdd4d263c591d2a6470dac99140fd812203f212bc47508e60a3a045c25701154d1e0e59304a45300dc91450d38f1e406263cc38f0dd6434c436422184420cd216cc2d90eea06f43208c788f271e4c58653458d6e1cea9a1c1d704c14d061768260a67f08e401e933d8b3206e299dc28d26731b0c7a84def8cd637ba99bc79320314cd67ea88db07ae0d2485853338426401446f87f921614cc62838d2aa65f1b4c3a1532d90824cae1c183aea00b0dac28387ed1fb24012946c399251942c61ca90b0a65300d407c528d84264a326c6c38d1b194a36946866b2015401646990050eb14bae10983a525d54c9e3f681569d67011475953258fde20a415053238fda3f647f2829d1d6d418e085852705b6418c0b4532187320eda98fc2810a0e03a4695931da0220a9298dc8d70f8234aa98cc013003201ca940c50706d64a044694667807a00ec15e46618cc2199a98bc58b034d4c562f98446a6270b0402082be99770e3c65d87eaa62314a41ca8168a61f0de436e85130ed131d61ca8c74a61b43fc846530b875e3f5c8c653098a7a03343359278813f086404f840c9ec71adc7b151698a6645a2982c0cd26094c1e32080b504c94c1632e82648f6f04543db52ab8bb24aaa981d0f90ee509563bb8254a603086490552ff8336066413152e99eb24ba297ec40f1d4d4bee1bb8dbb228303dc8a052f9857a4b440db52f788ba1a6a97ac6eb0ee94ace9598772a2931d3c8a4425584aa0bea979c6630cd2160a978c8db25261d1c1c681471faa236c63a82d3016a20d41048266a5df15bc27c52ed822a043c01152eb819a10b4821806704c14ba6132923d03ae008a973c51125790b4e1c7852919ae0b4c0b44deb8e9a37aa972c03b007a0b0a821c26704c217148b0498186f21b444c0421d8a22410a045c08b04394b8e28d922b1ff217c405952e18da21e0c6834dcb9b9601d27aac51906ee3d528c7d18f2312058296fc31f03194b762388493098a22d2460c47909f503ce1bb80f311814b6e36e8f24a5b31fec96bc7e9028146761d0919c93b3276401152d58dae3c928a0d2d122820af2969c8cf0eb10f5e29483951faa236c1eb51ff874647fa968c2bd0b460b02967c3a105f54b3675f82871de545561d091549b230a146c852cb8a06181c3ad52c98ffa0cd2963c6d706ee4b1a714c2bf0b3e38a2963c3b706823c92962c7fb0fd204f2961c1ff040e0184815456d8f3e494a07ec5fd08ba03f20e0c1c1037e15b2960c06302394afe3c791d2a57b131c7ed52bb80ba01ca874c03f21d14ae60c2839b076d3f867f08eb6a56f14ec8bc52b5873a3fea959c7c111c54ac61ce8793076d4abe2f386a0a5031fd494052ad873a4ab288dc46122354ab63c98ffaa557171c39d52a99fea0eba643c527190d4a9e08a810f21854a96452889aa547017403082609ff32f3c7fc80b2a5430a1436e8d26a53f0dd40d891a0a53b0dd40d89200a5371e2492952998b8a19b294bc5390efe1df432f87088db70dd436d862f0ec5439e37080fb21cd4a5604e808ea5271904906529186d63f92947c62b08ba1a7271ac4770de21b1471a45fba36a17ec2c150dd872a14a486e920ca51b19ac3ec85c709f13f4e1ca8fd2a5170a1417c4dcb80be372a8acc36b22b122261b5850711114a0e0968e4ca50323643ad527f9d7e173293ec0f11d7d49ee36b82bea4f31024223527789ee111a93ac725058549be02f811ca4d717ac03a5269a112436c11e52678a6610f264fc533193d49861aa84f7011d497e07182bca4b7004406752598a721de43e4877ea4a3149c1ca886d0216437291cc2a906a948b641587eaa4130dd40d880f30579481e7c08f1b025e39ea902c05f024542b61b590aca40300cc11b4fd38426098480580b50c823f4c63a51f5836624d28f8c3dd0ba5475e10381ff21af018486b42b980c20ae27e9cfd32419455608a9154a3a71be45e751cf8a4a34da6c3c5191b0d470687f91f0a34f084c81251a5874a3f9a6a7c6251a9d40961d29024a343028c11b519d8dfe046417e519981fe0b6a6ddc5151b7544f629983a30e1644f28c6c529210945f628184190eb145ae2638471196145a684384aca2430a1436a8d710e9a44828b1c38306160eba8accfe51d6e36de0718db6a1c3144487043018a7a0ea4180514786be1d5a89fc70b0f0144f632c8780a26b1b443cb8d06a04b197481251318c521e5c5d75121850a35c41cf874f1ad5447e0d4823aa237179420247b1816619343d85111843617ea64fcc9f095923060d782bc860323041808dc6a2131d741614ffb8cb23fea883c785203144163138f3ea20317ac3a150f99b3a2392656c341069232b2873ccd721bb3f4c0b443d799ae0f5c0b450cb8a7619740669178a173067470c465b8cb602ca838c38920e142c6906920118e938763358e1ca15b3f643f683750a0e334c4698759208f0d240489046a1431d3c10b83548dab0dd40d986d5057d) (ReplayFast.packedGroup 6 0x41be29091ac9e4b104421f46cba2de111a327c04d11b902be00e8013015d022e29f927d0d0e197432a864f011641bc36591fb126a06cc9ce82891e4a0612837c7a50a7e022c93e868706ea470c0c68ce520dd470e0cb94229e8f0dd411c8f470479386628d87688dbf134c202408b811614fc3d286d70316030c064818d01ee4b54161828720891b2e36f86cb2739022e93e808b0a7e0ed48e1814f018603240b98735031a32c41bb8dbb09e600fc70c543187121f82825c53f209550be27684f7087949f63d2927d22e150b627f8501141950ae1a4828509f149f606480c3029e50ac29f81730f4a1b5c0c6837725aa36ec1a4834d25ca38626ddc3771b7541be93e906ea85714fca1591c2a3b311d48ec4d91829e3642675c36719d550ae06480c30a7e50ac1da845d08c21b5c0c6903b06ee03dc1628dbb007e42e2a15c3b50a7e06340b980c90186053c39a83771b7632c439984f308ea1a6c8008023078a22d2a14c239007a02b2a13c35d02b150967368f1302523ba2a11c19b047150868f08b32a83f17f40245235872a48d29f3d3e7142550760978f12a8375004548541986b62ca2a0bc1af00860b0aa0accd3144d4fde52b8a6b04da2a6a26fc4df27ed31c62908c70a8270ddc85c82c1057e065c797540fa81e284aa04c1972811504681d82c2a81f27d43118a1ea4670f3c00a8582a3b30a1c8ec41678a4648cc0b3540d94b63634531540b89fe140427e8b06890f13fc27e8aae8023004400780ce88ff121c23f4ddb86ea376a4b1c96304da2582a04c19903f9501e3f686229f4b3e2c7d283e91cd91c0e1d1870327250ab6291923302d10a9e15682a6a3ef1d2c14291f6a80b05b4070528b80c6019494554038a7e0632a00ca6104da29329ffc4ff09fa2d729fec4ff228d4fee6c68a7ea0b3416451953f989fe13f46284e19a00238641aa4d958c5611746ca53f789c610f29aec38526b94fd61858d46a7e73f648f053f1804e359a9f3d1e1144d4d761c18b2ca59b13c42235115861628c2837c16d2599416682c8a2ca0c70d6c1af8a54a0b309b4515424f8722051c127501d8d864452801c51326b93e7e0a793e702f10d5e1ab8a3a8cbf0dac3f68fd911a63e7c04893a086af0d5c29c8a7723fe2a1c32f8309144647fc5438a7705020e743be86e1073a09a48318ab28cbf14e48ff8a8714ee0c240bd8a77141214e4793865f0cca47fc543891d073a1df48018abd06e641ba801d01914ca14e41ce877d0dc209a4559836307160a04074810305b64074416435786460d5a7f2cd37200635ea127cfd5105620d40b2824f05ad0d5e9f88abf14ee2aec543835726aa2af21abc357144614a41b29251156641641db8345068e0e645328d3711be3f646bd82e515550d5e1cd817b076e28241ab837306de03a455e8a511fca401c42453f1a6be0dcc1b8836f14ee2aec55e8a0914a2141c98d8848a7df0e348cc42ef84a60bba9ced39d0b05496e02e925b00e94fb618d81cb07a606d29f5c06720554fa62ee8740a7cf1ac41aa4095a7c202529f2d3e1258146860d591a0a5c70ea40a6874b06fe400497153e38752474c13481228d630bc435853e1803a006406746af8d5e13ea3b1c62f0d9a1d8a358c0dd0d620a3a9efc28120c70e348314c79821631e270ac37b1c29339628a837b014633929eec37d26a54bd61c792f4a7b714dc88c5335873e4cd2962c38f0a5203fc9628168a7b31bfc08f537b872e4dea9bec373072e4df29ebc35905494f560a682e4a7a70eac0c553d185164eea9e7c119085901a608b8068a79b0d7c3ac46178de2185a9e5c6f108ee12aa9e4c6f10df646d29e3c5151d4d185e37d8616a78b129c38753c3806e42328ccc7fb105e46629e0c20b06c220629dfc62b1b314666140830923314ef62b7859f25854eee18d8ccaa7730c24152500f899a403a9dbc0a302c14ed60f98740a1cf0e7c0e583950a52332c87382faa7671bfc9d8c4c70e791f2e1be87caa75f0df43608764a75b0df41aa53ab86360bea9d4c1ad03fd4e9e11b85f10b3e18d29cec01f0036033a3c0c3a30a724e7432f87809ff30ea43a5814f20023fe480b536d8dee4db29d2d14b1a554e8e18482da9ff318747fc535786de4d5a9d0c5fd04750a561c58294a02340446955325a64a34aa9cfc25709f54e7629c85830e1219943c0539b807603e29abc39d0f1e4d5a359c6b308f20a3a9ccc30726554e5e82484b2a6670e641b79332a72b43fc31d530b872a4c2a9c9c28d05f54e460e5839f1fa54e3e0e5839f20154c0e1c49302a4970a0492542418e8209043a15245874a0334922526ba4d607f2925c30724954e3600e8013015942c67ea88db21614e2e1b786290f3e4e262899016a5eb149497a53878d4210dc34c534d9fca3adc071934ca70b0d946bd538186d64e029c1c30d255234aa22bc45d08ad4e0646f88e5264636729bfc197033207fa9bec79b26f70c641db53798f364d5a9bbc1ab014e08ea9bac7a526ad4dce01980aca6e315bc336536f820631e29b6c4c722314dae46787eb06c63f9414b8eb6a6d319d43b94c4387060e246215367820205029b2c7b3227f145c89f522983fe48a410253638c8209aa9b0c39926ad44fe31686cd0ec13cfe1d1913e8d8f145c79f87650c3618b4363535f872e0c5c1db535d8d9e1d829adc78323a5)) (q (ReplayFast.packedGroup 6 0x4d022b0ccb320fe4caa2a6c6450fc113061b48609199d12a61bc850d23a9123e1ce934e861f10248204177806a423203fc4c100ee1c7c38c848f00fe05dc7b581f30d4505de0bb83df0d4607cc7b341779f5a3da40f9813b1ce501fe24783dd00ee1c7c38c86a3007201fc7d68133211a3c5a03fc7190e3e123c3eb86a319fa0f7428884c103f2153403b871302ee3ef47cc8f5b053616441878801108e3f7444382c91e3601fc24992bd08ea481203fc07f04b90c3e0d18f35044e3a7c45a8fba80ff1c6438f87131f7a07e47ad859100ee0a6c2f385970b7e1bc403f84a90a6e14ac78d8887059a1eec407830f206e0eac79a818702b63a7a03fc48319fa43ac16f842508163eec74f823b0b061a0403f898682ef1c7c24787190d4633f42cb83dd0a2213040fc854d00ee1c4c1ef8fa31e920a6c2c888091002201c42388b90d7e15847a18f1102ee12a440292bc82ef0f7c7d1817702723b9a0bbc3dd1e920a6c2c888090d4605dc402480983463cd41138e9b116a3e820bbc801100e211c45c86bf0ac23d0c0298f111d8a05dc65b480587ba120c45587d79bfa378c1ef8e108d5319ec35447bb906620c4862884728c5156e2288a788a9b123c38f87191c2637fc1ef8de4891f443c26083dd00ee165c389871f0e321eec247803903f2024c2a68ea51d363a4c7518e950536164411381a31002211c443908d1d1115362cb83dd091e00e467e8415012613040fc87190e3e01dc3dd854d1e663dc40178225034a20143ea881f237e3b022a6c48f19fa105426081f900720f7403b871f0e32423403a805d102215347ad81331dfd15360178225103e15343eb855b10123cd2408cec902663aba2a6c053103e1f54408409582da0252247c7190e3e165c03b84c10f76443c1ee864b00860f3c241848f0842229c73d8ca9194e12fc09984bd09f639542a684a91565229e09d812f1c2638447cc8f6b1d3e3c6c27d85bb01b212a468d8f451d911eee1ee81f30c96010c1e78483091e10844538e7b1952329c09984fb0f763952453c13b025e384c7088f1b09f61eee25488ac89831c6438f80770982010c01c864a8d471a8c3dd8f9907c63eb23ddc3e707da3e4a351ce7b1ce60f7c735464b8c9639ec09c8e4c8c9704ec09a8eee89831c6438f85bf0e26165c260864b1f32165c38c871f0b7e1c4c03b84c10c9604ec38c8e6a8d1b04cc72a464b87ba17b433783cf082a192c1ef83e71d0a39cc887890b0d1a390c7408e83045216342f78613114e22a445c87bb1e6a39640cb933d036e0a441ba86bf047a1a8c6eb464b9cf60f8c22e8fac89830f7403d407f843e08ac03f8f5a80ef165c39085bf0e3e1c647c08eb907ba3a642f69465237639847bc83df1efa024c6a5868d1f0a3d947c384c100ee017c761864b1e1551967c0804300723b9409b8e609d333ae439087190e3e3e0474c8e6123770f9c7bc4e9983f207cc7bc8f3d1eca0f7c02d85bb1efa024c8878f851d320694400884700a6418476184371f0d3ae638c8721237639847bc871f1f020ff401c91c51eca016c2dd8eb91e16034442a881700ea01740e282491d853ae638c87212376398401c8eb8a3771c7c38c87211f025194390871923763de2a35c6ff023946ee38c8721009e46eca358f64a3771c8438987191f1235bc2f585e703da3cf42c8802b23763a6488788b51efa3e143408aa2a8d71c8438c871f1f0251ac42a8f4ca8d716ec40b946b11263b0aa35c063102e05b409b8fdd1dca0b248135469826e3b92a33c04d00d951960988f0aa16b16ec85a54638d7e15847a154619fb22eda87cd0f92359419e291854720ce335aa2fc4e90ab15176551844b155930ce2908c32a8b7114454e545981fe0e3415647a18f421d92a2bc50f02c13f6e28484c31fb5358e1ba81a91ac545362ce86350e9e45328a5d291229605a2a2acd2b229631fa9b7c28126dd514e290835f0712151c44088831116236c7ec87c3235a1d5c1d786e10d6e0c1439f4cad85124bcc65651fb8da247ea9b2c78320062f3c30d9364a8a314fc2ae82e4a20b0dcc3cf9104a85b50b4a27d40326ab1e6c9aa544d874e1deaa25c6271f931e5c80147698cca14e421e46d98c363f22316c62d0db21da2a24c36302ad4c061c98c709fd30c847f443db80aa0f6a3b1c37d0ec5049e0188126a4870d8c9215111818a4c021a7c66322210cf61a780490bfa0cf411e484b80b6212a4b3d2ff12cd45d61af917483cb018c0f250a78bba429a667c4ff199d4aa61ae92a8a7eb0e0c9fa51f58b2a47d2a23c6ff09553f1e2908fc70a89511624882bca8870da43ab544186ce0562a1fd07123c13dbe1af8f6ea5534aa40ac543d89da10faa1dc489058150e62908523145150de291909aa86b401c8f05433870e31faa11c06721c950463f688d301220dd411e834919a542661c39098a81b4784524539da81a2852966c533095949f68b382bca09713a4966408b8116412a8b7c4bf09762a7a77dcd6f095517ee2c182170bf5022e29d808b0a7e45bc93e939d0d1e1e9436b87350c7e3bea9ced27d22de14ec045853f22f21e9436b87351df73beca08527d811614fc3d2939d0d1e421c93e539d8f4a14ec045853f088e13c493eccb1031945be2f284d322dd138e27884e3092547ee1bc8768986730cc2a3516f88c210127e3cfc71101) (q (ReplayFast.packedGroup 6 0x47c464b489391260f746208dd4912716941a8833f09ca13cc2228493047a224a485c2ab108e225c0e285af11761cbc15880df0642218a06fcdc907de037a155c1c511760aac1f783f107d237341908dc910c733e431ec04506a20cfc48542b18b123772155c04d038a16bc45d906117de18f46fa868305560acc1588e331a5a1624014880d8ba24194a3342ab809a41848a18d010b5e46c46ec91e31f8a33541558e2717a6225c84990b502063554031804d0556021c713904517a6036444e8d2d221a00a4036463d97de07148a188a90b5e01348d888bb0b86218c8ae8fc5101a32bc6208d330c7a32dc1558b53198932de5a98df08c7b16943a78749056606a47158cd9085e18f2657c1c5009a2fbc8ab8862901b01347e282c91a0a37ec66e868300da00a469882b10556015c5e98897212642d424a8103101a356a431c8a90b86450c6798de11b9243ec3418d4323c6018c0268fc500da3304014808710c634625f7c04d20c207148a18bef112e32bc65b843719e532de0e2804d22ae2fba657d1331bb12fbe0269061115201140e288bb03ee31045f785c31c4e37648348e0b112a1c5c7194bef9882450c2d2874f0e9232bc5f780570d1202da657c5c91151310633f8bd297df34cc45485c9086e340c248848919c604dc40f4af99b36013470d9061102a214c7a68dd091270ac467c41c5917607dc6cd81bb192a0d4419f8321038a3534449804519f237441f383e31c0637b4485cebb20d208f2449c1f7037632546e888910262388c3918e02838b22ec18d832103ee06ec0e28c948f8f1cd470141c599f2071438e8e24838b366c6e88045009a0d4419f8e23038a333411e80271a82380c8348ded07c63f1486487c719f6424c85a849522d907166e888a90b4e0114026819712163aec70182f510aa205c44981c51d9a33ea485cded07c6432467d8063010e008c06c8d250052454a45dc1bb11760812406c06301b22032233cdd100da0f9c09a84671c05230e09d8e029177177445448a787d2013c8ab489f82763832409c027005232ba33cc89f22b512e68498e5688cf122c69242d18b0e345a0e1ce0307d232420ddc1eb03ea070c4538cb703760b441a6834705f20f7401b83510e9a13b43a584f3115a12b438785a5079e170c13188751026363c6a18dd91b9a0b3433c824b07d62fc45f68dc908ce12e45f7481387ca0f846cb8e0b1066204c33c8587113d21d66d983e51b590b46454848b05a236b46978d4285a312241f0890b069a170c456834705f21c6c37d82d1112e211c43a8d8b1b7a352c83048759b52204e02d888720c23552168c74d0e961c3c38d85c31186173a0ddccb7114e070c1ee81f503d607e467684ed09e612d401b833f069a16941e7848909160b040dd8e1505a237046ad812b1a610b4619f834d05820d1c17c82d11b1634fc6d68d1505aa127460880e915f10b4645688131a7a363c6898da505a2127414e8c1090270b3c4098d571a16350c2c4829d0d4a22ec7ee4813a3ce204c43a8c41093a34be0958d1898830b3c3a4812b1882304437686b91a5d33b64568ced1b5a350c0958d1919ff124439f4cb7806e32dc0e14ced87ca0f846cb8db31c1e20cc02d90bd0b0e19fc44f4cb787ba4232485c5870b1237e40498e2a918719e471d48a78386229c1ee93c2914f07e40f58d9b03ea36d46a682cd068e0d4401b81c307ba37441a682f9110e46fc1308cfb049213b40bc8b2d102a214c2dd805b23bd070e0fc81c31ba2070c0fc88a703d644cc6cd41c3914e424c42381f50386230c4858f4d1a85242e2d78f431e9a36b2461c1eb0386229c8498d3d115a363c02c90b6838707ac45688a7108e070c4619143038a46c4121890b2126211c83091b105920714121914309ee1d3427684e50e9613cc65b870f0b86232467f4cb7892a0f644648cf292170b240fa890b119233ba485c8a7108e42f44648d049187070c0f588a7212642dc6c741c3996e07ac45388471186016c6f18ced0386092c4858dd88387070c16488c899db0d441a38cec918707ac65b88a721260d441a388c319db242c13148c39b1e01546768dd7118532de0f581f5114e424c4238cb71bc6363c02a8cec9bc7450c02d8cf2996f352c65b82431bc6016c0e182cf1bc1378e1a6834705f6363c0b681211baf125484a4cb7869a0d1c65b4d4b9b5a016c6c54cf79b26016c6e44cb785f62322453c89703ea07ac0fc88a71b6a366c6e8913b03f207ac0fa8897114e366c6e883c103f2388c0f58d9b0496386c485c5c311531d3c3a681970b4a160a453c8a7115122b62d685af1b1d229e01b874f0e9a065c2d285830b4e170c453912b1b3e175c04986831b25229e45688a72256175c341890b22f6261e6ea80931b91242e02b80931bf5229e6e090df0b0e175c34188a6915b22b402d890b1b6637042448d331b7d242e8958ef7121620cc707868311b9242e1fd8489079e38ac71e842711ba1a0c6fc48ad9b9a3bdc2448ddc915322a482f8dd8915316b482f912b1c4e024c5a98df4914f36e40498dae9067381c0498de8906320c46798ced119a3402418d093108e450c6d1902d1b1d207e6cb914319ed1e861b987a0902316847ed48098f4a0c7c9904805889e181c66747d78fae2b043088aac8faf182c3048aae8f7716bc2e9468b8b7a1a2c2f646a38692) (ReplayFast.packedGroup 6 0x18f401387371bd9009e39180050376214431e8dfb1d660acc6fc86a51b260a440db8589239a1eea002c1bb008a13dc2768449000a00a41fd8026805322a401484490b8650ba014c0570052172c0dd90511d6502661b58ff7176d015e00285a503761394279805680fb0c5482840799bb238dc24b8e0a809b1a9489c90c70d7d00a600281bb0b4a1394279802907f6013402bc07d0dbd0136002802907fa0fec7018dd1089222a42d281b70e9e1d346da804d0f5a366a026d17b08f6388c2e18e1a8053112400281bb008a13dc27680278b6a01e2002c5a50376015c0028831004e013445485a7036e374468c85bd0b8200a46ec8cd91b1d013601381bb0b4a00144188eb30566015c22488a90b4e214410f81b70e9e1d346ee8d190b1200a4341880d01be363c44d90af1042376413c92570252090c6798d4305ce4842013c0571911001602b8c8900ae0fe40dd8851043e22a42d281b70e9e1d3402685c1215e37546e88dad1bb21a0c6418cc120be3cb401388991136227412687d310424434679827d00da04bc1d5813b000a350c6f28dcd013215540b68155030d013602b81bb10a2087c45480bb1ba2363c2de804d0d52376205dc05707f222a42d381b7037637546418cc11b5a363c0138683198a013446e824b1bc2170c6ec405788921d3c3a685a50f5a22a42d280570176224c33d8c950b7a327205dc05707f206dc0dd86830cf6052c7138da3190602ec327414b915206dc0dd85bd1c2e366c64180bb1999015e0db88a900ae052c1fc85a70376161c2de85c31c2e320c2db90be8b0f161c1fc85a5037621440db874f0e9a065c23d8e271c36166481d862b173d052e2248caf1929015e0db8057029619f6640847b1939052e1fc81bb036e013c2c391e300da009c3278c830295193e23d8cd48b0f0fe40dd8d9f1b46320c0ed8cb880af172c1fc88a9037606dc2e18587009e015c6cf8c830b6e478c0364057809e22a42e183f900ae013c0db864f28cd015e2e585a5036e06ec01485b71906015c69488dd106236e2327c1b722b916de2d281b70376009c40988310c9d161e45485c303763acc0db8c81194a016c46e8c85056632848c38d3287f3112445485a7036e13dc27683f919ba338c64a867d0b0e322421e85c50b6e3202671c4490376011427b84ed257610fa66ec449195e22a21fcc5fd19c60fe2327cccd197233743278cbc99c711244548caf089216943a681971aa61a6a1fcc3f900d61124454868119c616f46764ce3880a06dc0dd8b9e8dbf20c424943f980d6112467183f90dbd338e2688ce299db1124a174ce3867e12240dd8eb3069a40ec24582c110a2361c96f480d8b5e1a0c4064cd984963312233c67322ed10ae21592a508cd2f4e6d68347069a16fc2e08de117a6363a662c04d1e8101ce0308072996f13dca1e4caf8b7a50ba3d6d0af285d052e23d8e26829305240a587ac97df1d243a583b50aae1eaa5e9c2fb212120c6020902e8bb71d2c5538645154516662ed8582836f0f7481d8bef17a606ec0208599036e20c41ee8351067e122c6208c97085208f2620cc41191237241f68dcc9883310464683df192131061f183e71bd12fbe5e981bb1d660cfc272834d09e61b5c68f849297a72f4c4188c951ba20f9c1f181c30fab1f546f64bd39062242c5e98c8907ca1f546484bd39062242c1f483f10faa3732485d09f191a0fa46e4483187ba06ec03d47d5837618f4428472f89da49da2ebcdcd1c060f844194009916622dc3d787d50012026a233c5ef0ce2184a222c4450479071664e8c8106a20d1c131824b16ed06ee0dd8467038a07a46d6813b026a37342458d188377119c0dd8c8888cf07140f681bb08ce32542d688310e5e32442eb8897212622a42e38ca5092e425245dc4ff28a5175e87785d70b0a224a431c4a705551cbe0e2874f09ee1d3427685a5215e10f40e281e9067e0d343974831838a07b40dd8467192a07a419f834d213e0f94646872f192112e6245943a88cf07140f481ed067e0d3425c846707ce0f8c7018ded0e5f122424582c110c5119e0e281ed097207a46da804f0e5e21543e784670052349424588c28e5f22a42d3916488cf07140f681e908ce36d225cc1c50e9e1d342d683e90b4a42bc45380b78e9e1d2489585d70cde1a0c82f8df5016e389a158c04f22490aae3a6874b0b8e0bdc38741c58556363c15588bb038a06ec64082b11b2e0fa445485a706a20d1c25c80291a2612446d28589112a225c849925d05ea034424a8da71a7a170c1758263012a20c225cc2ab117607140dd8c810562365c1f4804f115235040368da7221a170c44e905f1b450ac62d282b11b260fcc2228c9719724fc46cf42b18e5e36942c483e9009e34ec44e910d00da00a42458d128557071445d81bb05560c8464482b1213e0f94646886319210ac615581bb038a0ac444b8c8900b612e2449c74f0e9219bc341867f191a02dc64c42b1855606ec2d281c50b5e1d3c3a482b12256175c64c866f0d0618d42138c8c85630aac0dd88bb038a16bc1ee82b10b9e161c2c48c991942325c3978c8d07d63242158c6830cfe323464b8c988557071415582b107d2013488e42b18556211c44b81c50b5e22ec4858893056212443948dcd026e34d2158c2b101bd224e4498bd30561224e4498bd38e523792449c5af1126)))) (q (q (ReplayFast.packedGroup 6 0xcfc2768347069a13cc6b084b5093a01fc6d4830311220b541f08dff012608e47188227178901fe79b80539b8a014c654807f1c4a37940028d890b1600ac1f481dc80ff37140298ca900fe04ec709407f9bf6041403f8dc5000a36240298ca900561d3c1a684f30e5638fc7988801108e456c6d481990b82429c8b041059bca04140cc874f0e9a2ddc0028d890b16014c65483e91b8a00ac0eed0ef027604d444c8e131a6a40dc798848d1c7d04161648dc5000a36240298ca900560d1c1a68da9059a0bea03fcdc5000a36240298ca9005601fc164810503ba36a4166cde51fba203c81b8f31027638fc70987131c364c5c71241dd80fe00146c48053195200ac3a7874d03ba379485d85970fbe3892082c347069a0bec03382fc80ff37140298ca900fe019c082407f9bca36a42dd807f1c8237140028d8900a632a4015874d0e9604ec70987151c7e3cc440088470fc63d0c6b08063094e342438782510b8638ea03fcda9008e37140028d8900a632a401590bd101e205481b88531e6238fc03f8de4820b04bc6b0407f99520bd42448e1280a737141a884ed068e0d34279805300ba018402f8d0904c236a46f28d6105f20924166807f1c8212d424e8bec80a737141a3834d00a6041446586170e3e0f5417d48cb800a362414d872b1c7d185e0828053000a371419f834d0e560afc465871f1c821d3c1a684f303e6429c4cb8da8820b014c0028dc50e9a0cfc3a5834d1c4a38cc6f285ad1c3638dc38a8dfd057e37fc34183e1020a00e460f899b1b524aac350870f0c2e42aa70dc0051b120a6c14c8e1b1c7d38de71280531c6637942d680051b8a0cfc1a687151bfa0afc6ff868307c200e460f899b0d4233248554e3380a6122439d4e1b891a34d26fec0051b12162c6fe90371132173c33f80931c6137f60028d892116465469a405380a636a40cc874f0e9a13b42798dfd1c3612ac2e38d6f0b0607cc9974e1b9c2637946708dfd0556390424b93b5173537f67098dc502663582670c1990e9e1d341f28b779c4a221e2e081e18b2e160a029ce131b8a014c6b08de5110e0784407903716ed014e7098053102a214c40790371bca3d345bbc0051b120f7c1f28dff1c4a443c0498ce1034a38c203fc00516ee2fa403f91d68bab170c3a6874b0e1e12541ec83e500fe3892029cde50b763f743f180530592090c4648d08820b00146c4858b0e9a1d2c6f2805b020a38ec2e181c70baa0b249e28d609bf71c7c7204425861a33520b0c161092600fc2d08425079d37e611e8239010e408a0a9c39f04260a146b88f5702a60cf4333802325164d0a6fac34906760af26f4c01321f9378e14283d69baf1404659907f1b4936f68f5888290130d644044da586ba09e23fbc39518fe12ec3fb4d45872e35126d1c311209d367e2908d369b270e4c2a64d558732402a6a5c7891e4d35161888f5e9a870e5463f4d3d8646476a69dc4ff288534ce1da82069a5f1e94696c5e50e8134a61b993789a3f13fc91a4d1d8bca1a7a68bc7a50d391ef63de87589a27001411382b499f30d4467c4d1186fe1e5c9a94d0386464ae23e9c36d0fa5161e2c392429a034d540c34cf9800a08e267bc36704520562676c00506a20cfc11c4ce3826a3b5266ec35f1af53366280854299ab50cc7eb9264998b13fca2c425f86da097a657d45d089e516a646c3ab030d320e25d810105592be683f83ae92d7501c44148dd86fa18a49c448cd8756500a454c3a904d1150e2a1889da02a490a44dc39128a9224e368879b1a0d20863148d109027189c6884809861a0eba401c6290cad1f561bf81608fa70c4476e467d86da1b5c33e47ad86da19f23d0c37905811b7e4c28d268d533fd40ab467d850a0c44160464f86be458a31ec285062217461cb82f88b6f17943504599864206a41614587a02a152225cc3931f8d123e1c48c7088f714ac25644458732427212ac3a304a910ae29c848e836f06dc94843fba86a188a1fcc193032a20621fbc36d10110fce283883d176d0ace1b682850622334a158c6b71ea509f614093a284f30e241d7425d86d606ee3f68fd922fa234a0dbd007176d052e35b80e31ea5037e2b785770c7102ee027802b100502de2c585d080af50244b5404d86d2182427f8758805317c49b88634804f14343d040058052001402b8daf004e37a445484ed068e0d34279804d1bda16fc2e084ab05f604cc09c8d450276347412e8c8c809b00a400280571b5e009c6f481bb009a0aec09c8d1c809b00a400288a90b4e06dc6fc8ef7000a00a40db88a903763acc14880271bd237e42c4804d1bea226486286bf0d4a37ec2e38dc9119a364a02bc02703763acc2d284e509e60acc36f404d8b8a170c6e48cf7009a37ea022c6fb095500a601481bb0dae3aca014c1bb004e00a42d2883109ca13cc2494029915201142e385c300520fd41fb81b700ae2be464a405780520fdc45480450b8e170c2d385a5036e015c05b8897108e02ec6c792711bb102ee45485a7036e0ac202bc67d1911011601483f503763acc0139050805306ec19f85a510a20d4464b8444804f009c0dd8eb3067e0d3425c40278e6a00146ff80270e9e1d342d290af0e6a38ec0db81bb1d660acc022906907e61cd481d84150052214410f8e3f1c62162421540299152009c2e080050fa9009e00281bb10a2) (q (ReplayFast.packedGroup 6 0x15a02dc74d0e9e025434587190e92160c0ee80e503ba0d441a385c104c6176427984ed09561d343a780950e96016c620910f00fe2dcc5b38b7116de191403c405b8bb217041a8834704c61d343a7809516f22f4c2ed805a812b502404a412586164c2a082c005020a35a46c1829d1a1d0416468829b053e3452072c5930249012e02c874f0e9a012c0cc88868097014c012804b0e620d1c1a680e50e320bea072c71900be13b4279908d002612ac091404b81ca0d1c276817909e60094029804b09ee13940829035196e155c0c24105806a041403a41258d2218da082c01b0e9e1d3403d80958bba453a025c4f709da0d1c2798033238a01ec03a801b00be01740bc8095095a1c64082815b00960612082c347069a0be40028105024a34fc69c82991a15049600281250266348414c8d74834300146c282991a6104961a8834704c237046778db31b16126c124884c820b00141a6833f057a0d1c17c81051b8236cc6c58d3f09360b546084105820a04ac0998d20820b342c09c8d48812b1d3c1a684f3214d01660128053000a0cfc1a68db500b202540ff8061020a049415e91811a4a00146bc835109ee0cfc27684e50e921d2c2798ccd046e40d411281a1177e2f0456f8807027204ac28388b91c0635342aa88631776388c290854511063f6475b85912149049602c8005012a07fc0309194820b0164002809503fe01846bc8db505324654692409580f601660028d791b6a0cfc1a6820700b20afc70f829b000a35e40ee8b69044e089404a4059992a36d439388c2804b014c0828025024a325402c80e580ba464a02cccfb024a32540028d7906a20cfc1a3807b03de366c130824900b2017c8c08ccd046e039202cc4ed068e13cc6a68179142a040402c8a62824b1c747118dd10f8e00146bc802b1a81025666688b51c2d009604a805303b6014c0928005020a02540358201004a1d243a58ba117461cd41754095824a0094029809503ba1ca439a80bb059a22b422480050072024c1748d6d1b1e375433f85cf1132225c81b884723d2450c6608cf308524362174c039115a0f94419867f0b9e225c42391bf103d02de0028d75044e20ca04ac125020a014c45684ed09e61ca438e8735017612ac05b8897108e424c1748da71c1e37848a187e31fba03446828243059202546ad42e989e613b425582e9000a02dc44c8897206e211c17a8d6d1b1e47a48a18cc11d1a33ca17ad09305ea44cc6cb42f5800a125c89c90b5008e35948c091e919710ba600282011912324424b8b9a824b014c002871d1e6e049463e8ca51912162c2d582cd0e6a43bc6488897092e424c84a42cd99120f94166412580a6076c17481bd05ea0094224830500a600141a8833f0e921d2c1da8bef0aae1a5418d8321047204946328c37189630841af8103249504961ea8389024a0ebc41f884511b6217c4368c7b18690f5660a936f18550bd60298105004a1c7422484ed0e921d2c27987350956318c63083b50aae312445d8c5e85d3014c39a874b00a604140128f3705d2076c5d1874917420bae22483b50aae2e7445d8b9885d300141a8833f19122fbc39a8695192208e417583e516d5076e1f883e90e6a3732083c02b211d02ee002858b0b12360a05bc7bb0ba616ac6d3404fa7e62102012c02509ee13b42da9193004b04140298005020e076c05b82b51eba35e46be8c7d1ada013c6b3802508a902de05d890b016e226444b9037212621fc000802b1cae322205bcb531be2372433f85ad016d02ee6f68e17192a37442c783e30175076e0ee874f0e92167431b8687285d041e0ee80050e9e1d24083859d116a18dc337868705d20ad463e8d6d196a076c6c042e9844a333463991dd1981041e00282e905d60bd46be8e17020e375217ac2eb00fe00fc00282270d0235e46b6804f08a90bae0028c7d044e3262174cd131be10b3639a8c9080ff0014166807f1af90b36113822519a107760028351067e08dc45a8cf8820b1ccc029407f845232d202dc00506a20cfc11c84f309da12ac64e8e0b00f2016c1f38bd080b700146c082271c4d016639a84ac80a701fc7128de500a613b427980590e421cdc02d84ab1c2604141f38ca903f641b2082cd611c820d1c1a683e719c232a46d4830303f60b545c7405980fe38946f2805300b2016e39087371c82125c709405980fe38946f2805303ba041471d85b300b2215440b82cd1b52016c83042cd89da13cc35581e1896a1c8c2564059a16a0f646d480590d563582082c07f1c4a3794029874f0e9a16f4082896d03c1041600281051b11077603f8e251bca014c0028d89173604160f881fb1b5232a485a802b10aa1f3ca33407f9bca00146c4858b00fe384c1f281051c82071e24b9128820b041471d8de500fe384c02983e50b5a00146c4858b0e2e174c71f8899112e40dc849812701a240b469a8d611a12036417580631096048c6d484952396497465441059bca01fc70983e50b5a014c3a6874b020a36a42e281c705d2472c38b870f195238fc24a925d224622520e3c74f1bca01fc70981051b5217140cc85cb203a1ce2082c3e5000a36242c5805b020a390486f91232271041602d80051b120f942d6858b0f76071c44b82c92126175203fc0530e46379403f8ca907d200146c4858b114e43ba03fd12f1c8237940028d8906a2) (ReplayFast.packedGroup 6 0x16e3d185e70d3d011e294804680af1fac46780528097141c954804b0131014e4698bb7009702442fe88b0808f0e547ea88db18ea1dcc05a8641198500c629591268013002435f4025862a413a000c00100a61c6c0238025009600c42e5800503fe015c03d890a80af009400280310096172c02381ff00ae01ec64083e91b1d015e0298001004a0014018804b0b96011c0ff834d068e0bec03d805b00ae32141f48dac80b7009400280310096172c0ff807b008e32941f48de080af16bc2a880050b9607fc25b82cf0e4e02ec02b866f0d1e19e40e24057800a0d3419f82bf0e921d2c5bd8b95172e2e4c5c883650cfe0162023c0310096172c012800503fe0004029805b0e9600940188ba30e922e8400084b7068e0d3427f85210a8a220446d80470dc20bec5c6886d098e2e6a023c74b00622e8c2908001096e1d245d084ff0a8a220446d804706a20d1c980876d26c62de2023c74b004a012c01885cb000a015c1018ba30e922e8400084b700a60d4419f8047046e2dac03f83690bfa016402dc5551739016627f85210f79011e0238025009600c42e5800500ae080c3a58ba30e922e8400084b700a615540ad8059173a2b5c32f84ff0a42426a02cc03b20b9011e02585cb00620094002805704060004029833f069a011a02bc025009600c400085cb00a6001419f834d00ba07fc8cf8047857a015c5bf40318096172c01280051e76081c018805903c6171407d80470e922e840298001096e13dc276805b016a10f42a88b9d09fe059c0b68b1480b7012c2e58025000a3cec103803100b2078c2e2872e80b3012c2e58025000a3cec103803100a61d3c27b84ed068e1d2c1a6802f00ca111c21f868f2531015e393810480ab05b492d40479e7600c40298025009600042e58005067e0d34103890b213e15440ee8727057e011c02a8b7516fa09b45b44047800a0d3419f8727057e1e9402a87490e962dd45c28b8717122e0c1c984ff0a9900c6018804700f6190400080530aaa00141a6833f004a1c9c15f84b700961d243a5805716fe2e1c5c48b831216427c29084ff0a8a1a3c0ee87e111062e145b48fd910f5015e3938054808f009400080530e4e15541a8834704ce02d40188005069a0cfc15f84b70e921d2c066804700ab122c0824047970e2e245888d1f170500c60e6804b0b9600940029193040d00be05f82fd03bd0006017807900ae066402585cb004a00143a784f70e9a13b427284f30002457c2d6803100b2016c2e38583222e161408290ef0086225c84980d107b234e4023805503ce0bdc06c8ce91c72409a02dc0051ad21cfc24881391a1d016602b802f000213cc27b800509da13948af8031004a012c03c85cb067e0d3402c86e109563074a22873e80b3015c017800109e613dc00284ed09ca457c018804b00f206643a7874d1b0a171c2c18585225100c60028495092e12646c282ab1a710006012804b00ae01e40cc80050e9e1d3419f84ed0e960d34279858b000216842488583057a169c2e385d30956226481b805916fe308460e81a703a600c460686eb1a610166025858b004a015c03c874d0e9e066400085a10b0612442e3802f00b2071c6d682991a3101660d08dc08003012c01280570332172c3a7874d000216742c185c70e7d0006012804b0b16015c01780790b9601646dc8dd51c5616b4877829b1132225c81b90930e7e069c06880011aa20f6424a82aa80b300141a6833f004a0afc025858b00ae00bc03c805b00b204142d690ef0086226444b9037212606940688095197a34fc06c91ae812b0a6c09d8d57012a328202dc005069a0cfc01282bf00f2089c67c8bb4805f01e40258025000a13dc27684e509e635d46d9858b1b9a43bc44c9037211634842488e0d00b63cc40d1802f192622d41138e06812b019c03a407980a600940258057012a1adc002858900f235d402d85cb1b9a16b40e185d7016e40dc44c867f0b9d02de6e683e10b96070c0028d75016e068a03cc0950d6e00141a6833f057e16241f883e507d635b403c8c891b92024c6ea80e51bb216a41688899206e089c0d140e5800a35b434781dd044e19fc5de409590ea03940f7809507ca0fac14f8225130d0a7e1f2874f0e9a37746ec85a1215d089604a83e5000a16a46ee8d6d09223464168903d2115025607281ef1c1a00146ba858b0332172c3a7874d0b42124485785831a42175c70585a7211619c475e40578096025402b80e503df32441f28c8881cb0fc41f48dcc80af012c2e58025000a0254101833f069a039415f80bb16fe04140f781dd16d6089414d805718f908960028d69190a362c0158227101a36e46d78427080507be6df889f19410396012804b0b96001404a82030e922e840298347069a1adc38882fb171a03943d187a5173a2e6427f835f03de451a072c04b0b960094002809504061d2c5d1834d068e014c38882fb171a0e3c35b8b9f01ca2e640ee827316d507be46c81db8f86458a072c74b17461d245d0804b00a60cfc3d38b9d09fe0394026909716d617f467c40e58a42233c46b88db10be1dcc33b8546812b0094002804b0b963ce203cc05b07ca016202dcdb30536383202ccddd053636b202bc13b1ae9012e02c805300961cc402980250b2e1d343a78095000a0d4419f83470d16016c2bd92ff0bda1a443d2823912c6))) (q (ReplayFast.packedGroup 6 0xeba354cc75260e4832343ce7b1e3604a477740ab8d0e11a41828665002a007c48288f10d920c4c48086a90156239c0c686ad0dba249a354c4690d920c4c48088f10cca241434386b70db2249c327883f10823f547ec944309ae13fc84286a911d51b6636486dd0d0d1b2647886650d0e11a447e89050d6e0c6c05d8901123a0e0c40488411fb234ec36789268d5b0e0c04c8ceb0bfa22c448846a982fa247234ac4ff0a891a2e0718fda8d0f11a419080bb06360c14332890511e224040c6891d07061a2c4938d4704e61844491868712211a2e68387970ced1a1e0cc80150036065c2f38201077e01d233fc3a7055f06640cd82ae8cf3146c3ea4677920a23c413989228ce30da43048451199d1996477832308d118e63fc9310849709341258ec08c6f12fca2c4617899e07122edc9b50c1226ca2ebd31b0eb517560cd819d06de470ca0f83548ba718cc1be91c28b230c8c8804277863209da08fc199003600840ce811f259e048a152c52d0b2109de0cc801b004206741cb82770549174618385cf8cbe4cb22e5c7ed1fb2014a2d6c1550305163e0b1818288d3066400a801b032e49ac9bf40bb8042005405d818101f205fc2348199003606742d6811f11fa172c49789590b1e254418c85d08b1f03a418481030b1e3b422e5c17f0f4e16b40c08927122e239c2839455072a0e34495807f1201171e28394548b671e9c276c4d10a120712152c199033a174205dc8fd017611a400a802109da0d6418685b3029e05f418180f90b6a142495e86b7054a25244f8931f13710a9628492bd0d6e0c341ac852b0b8e25144da80e905020a9441388411b49171e1c48471061a0d640ef83af10823f648a38503127a0efc2e2c001061d16d63c688a88b6716b405d44ed817613b42d645af871e46648c645ad899614ac00d80211f0651ac01844ed817611c42848469138e0d942658015004205f418180f9126e269c24980e909da0a0435b931d25210ac607482b0817723f405d89048b571bac13e45a989a2322a05dc469017605f44938365122e109447545a789a214b443240bb88d2249c47388fd030624140ef80bb125516463d188648177006c01080bb0f1a4f8c2838d2b0fda21041b293830c9e0e14216898a860706640ce83a102321bfc181458b8bd61cfa2c4c509103913a629584cb235511a6268922f0042005407c858b0f3214342ba80150d9e124c2c484e9079e11a42ac458f864625322c5c799191516262bf857526a6400c1be86388b0b1b3c95e455186c64e0a2a1c4ab095a1b8407d90a289eb23643e1880889df14d49b644ed86120c2c4cc442f833a065c93d4429829a1d241bf9000869b423417f42a98e161f6213bd3d905f5075637a86ef24763f220d8c1cb209d00f63eb8a4d14a6181c52a403b84860eac10f803d067a0d341cc8f5704260db41a5866712ce0edc01d82c1057a06a439281d52546065c0a9871104ee4b44214866b0e2219040a684ef069613d40a7836d03620aa458d8b97175636343fc8cd30f362eb2214c4ef09ea12ac2aa855c85531c4427784f5029e0aa458986eb162e1c9c25542778092328c7108ddf07d216b4895867f215209da154c64109de13d486e933301f612d42148b6d05522e52214cba905531b2497941b195ba2b1c56a90dd24a203ec25a8ada807b0d341cc821306da40047f381b1055200f21d9c3b31ca23c0c09a8ed287670ecc724812f1dc10ece09581291cb90aa61cc836d076e00ec0d882350586084c6f5859b069a0aa429f842907663d5c4b380a3019a47ca1d9c2350586166c3ae90011eae17c434383b30c6a38e405481848853099c92a8260855306c401d839906da0edc1548429046a4422214d30f055306c41cc834d1fce0db48008213055200f67e881b3007a32b2154c1b1085e00ec0d882350586166c1548399069a3f9c109836d1eae0edc31a85770be250ac4b3929d0e4a1ab2154c1b101220e64109836d1bd60d348008f57076e1e7c3d48d4f0ca243544b380a3014e4b947a38abd14121adc2fe928083630d346b883991fce084c1b68ff3046e06c415490b9018a410a154c36d042608dc1cc834d1e56167c6f5900125e643540328d548077084c1a6836d073200ec77e833d06a900ee1a6839904260db41db815b00763f441548355029e4a2201dc03b069a0e647ab821312ce0db42fe85f1009237ac217859d222610a2253c92f1fa625221a6c34d06da001493d448d800a1d3c3a681ff26fe073c2c1445584ce4bfc71c4429a15e0982213c017001e02b2201c53301710f664bb816887ab148c28084bf0a850bd63198d9885d7086c36c42e9907e202216ac78325c50b468b4844101f6190486e40958976151200ec0950ef9006600e801928250b3e38387010b050b3625d8caa85570dfc28d80f5246d0a7e1c488088537084c04e80c524150a662978795073a1df2119c35d0d523692118c7ed1fb24d32113d263092508967ea854a83df11c487a41df8712071e1ac85072705071622f919a838714ac7c141a7a5b205a20d1c7ed1fb24a447f78756834314bc286877d012a1dfa0b3c6650f910416118823306a9039629c908281a3421c87a40bf8dba4b7498740bb8f1a474a05bc37d275e1d8c80b861d0b0502562e1907d202d01fe37c8cc680f34d4c7e48339066e41ac3bd86532475) (q (ReplayFast.packedGroup 6 0x1bec10d85331f0614cc8138447081e445c27141898bce086c32e8471098e14cc0c493870e561a7c2fe848d08c610d402484fb0a2a06120c4c0cb018a179c9bf877f0e2206243d8c51520424af20c4c7a30f4a086c0c4477f88e2131c87a421b8cba11c41d2842d019a469c08b81110efe02ac9828267247a008c0e78349043640743dd86b50f611eee37887b1879a160a3bfc42d08e2131c2998efb26091d8634f85f10d410bce06380c100464bb49e84081840a00dc0ff405185e60bb41aa400d80a2020400647558516484a397c5130d9e1e5c7e486210c2a1d9439c83390bb23d442c1447388e60c3a395c597265d1b6682b82a485cf11c492742e186fe3862009c5950b261d82007c013001e048a070c2e705c20382217c42f24850756976842c80f31e0c0ea86cf00f11a8e1ae883f10823f543f6854b025a055a33fcee30252397a332c16322e118b60b185fb8a7e4f4a253c39f094d04160028104817f144c05f442586b210922f4c14f2349176e1a086a28bab0c249b745858a261612018c4c30061174e1b793208033004c00c45d1872e368a2bfc5170c5909a61a1826880ff1e3403f41c1832207022bdc39f1ad515d61bb9140894f4bfc97444699aa617ea214c59327790eb618a912085d7164c8fa42a7800a0a9a034c0c900d10abe1be8ff884ef0e8c94b426986a23a3a125c78b0f6109261b9839d003908ce23881a1898a4b3200ec789003a352a0cec74927a9066e3c1935283331f6433582eb0e11065e29f93550315047e1ce878f04d102ee57c8544815b1e1c0d0401f91e215fc2bd81990336067405680bb06de470c2fe80490466007c31483030cda0ec447b86d904963b3c1248f72803f0dbc8e1811f003e065c0bd8276832f06040bd88f71202249c47585fd01fe0e2c48e84ff0a4605a43fc88fd1fb20d943ac401f86de066c0cb8237023e02a40ce8197003e0c7c93e4233833606743a5839d06a9047e493819b032e0dbc11b8091238617f444488e6817723c40cd81970176470c7e8837d06f6241447e811f11ce065c493891d0ba208cc48040bb815a23c448282af07020eb42fe86290c56066400a801b032e249c48888ef06be140c3ac80bb11b21f0c1d7830500ea07f2157c2af075b23dc138892286071d249d642af8bfa18a431589110092066c0ce82af06aa0dec3aa42af8e96000433280bb924e23bc1af85030bd21d649bf88d9060a3672056c2af11e200540cd8021032e007c1d68155085211a44e3865f1106129c3fa88d9176e3adc2fe86b704763f4405680f90a2202ec95e83031385129e283819b032e234c69580911fe22662234c2430baa4914944800107ba06646d483c11bc910a63a485d50ba50eb647883ad0e92175421443ad91e206640cd8197075a0e646aa85d506de11143a58ced046e15fc2ba81990cba033431a80a9094d0eb648282af91e2066c0cb83ab055e0c141d685db0852239c1bd91c3046e17f405489270e56233c2bf85750c6a19fc182830b08d225d44b493350e5e25322edc2af060a0eac0aa85d30efe176c493477f861a23f22e9c1970ba50abe1d58197055e05543bf85d386fa200c2e9477f855e05541d58755823e0632157c3ab0afe15d40cd81970852239c1bd91c3046e02a431a82af0afe15d41d5842911ce0dec8e1819b032e08dc05486350cfe17f41cf83a50efe1d541af89268eff25744ab89510c9e140c7b78840885310a4473477b874e0d522e8c35d0ba11d560cc92650e0e21044ef89f11fb2140c9e6472f83364092395c015003600840ce8197003e1d549e686b709fe140c15f80bb13b11c1e3839264849b31d4126920c8e4b1414954471f860e0a049eb45d58732175236cc01b003e05cc06744298db247242144677899212c2332c389070a26522e9c015003e199433b85d301591b6625480ba8ccb066c0cb86650cee0df411b45b586ba14140ab45818c8a4372181c2cd137d08ce119811f191908ce47e88e7060608cc0ef924313d210be3f68883059908ce18188fd11ce1be436c823311160b344b842338fea490a08fc11f0986249c47380bb046610bc1ba82910b0202ac38f458191ce047c11980bb085e0dd42c083ab0f4619da2c0c3fb075614ac33b80ab197e25ba119c581023e239c49380bb062a0c1405d85070a560d7400d850908e21b5c95e8231095e038c8138841046616d499589b88d171adc34545818afe15ec2ba85810e3a322c28481c524651c7e4b289610bb70dd42ed411fa26e047c6fb811f075216041d580bb0e9615d42bd819d029e376c33b41b1862606c208fc0bb023e0c142178375015623ba2edc19d032e08ae15f814b0579047e05d857b0b02047c3878315085e0dd42ed819711ce02ec493838906ba141c38f411f817608ac19088e7023e0dd44b980bb12560e24392411f8176047c47389170bb60e241ae83af107e236c43689008e4b0d740ce81970a0e1ab46db8232845702ec08f88e706ba065c2178375045627944d889e90a0e0e0c38fc6ad1ec608ca115c22b0bb702ac4ba422b87120d740cb83af107e210446d87ed10da26d44be809911a608ac2ed87a31e79047e0cc8315023e0bfa38bc52f24291c5637090f48e2713441524707907e3f5446d86a883df1bdc0f7470186be36843ab46d9833206741d193aa8d93148c84246ad9fc2) (ReplayFast.packedGroup 6 0x245c4768d0d0e8e14a42fe88388f5312bc4a7891d128a1ea442cd355128d1ea60a383bd07761d14281841b10b220dc294811f129512be4a787cd095e112449287a909d1255e95a892492a3102c246494f8f4e322c489494da522141c8f24949825a4a424a2c5fd0c0e34344a3491780421f3448988e9122e12bc1f9892891cf239c4a3850513b9249e1de83b9124d1a2e7ec87ed25221a2c75b42a58a560a9202bc04700ad24f636e84b29277279c25e89d2926f250425e893a925741cc24f402189a2008220ec9050936335a010c021083923e6367822691d71bfc3bf463f800213ea20ec52d124a107448988eb125a24ac47682710c7e23e249ac52d0c7f033431f492b8f9a00041c4841d1226011c41f8273101223cc47f84a906ea24a432788f704e2240c182815311f123ae20e891308b6142c26888c28ab31e643e544df8f2214bc32c846309be1562430c09721e520f62828550883b1c4c20e89248e271424389441d883a051c41e852910c224a40b1922f226d21861de83bb11d520f6430883d125627cc3c6901904e2264a495d22f125520f61dd883c925f149c45a9073286524ae20e8163226d107620e892b02fa23a2495c7cd07762554226892b107a257a495c41d245e24c220ec7cd095e10741f989290a0a12a449688ff12170e242a8441d883a21863e684af889a243220ec41d07520e9c138894e883b0fcc28283bb125202b4257837d06f2242c430841d012e23ca485c35d0f861fd4311897f273225ea1f9c3bb07e512be257827311e523f61d380ac907b0d7c281883c8f9b117c26787cd11fa24ac4af850d121524ae26787cd0a6224a4491c50d0f321562477c285233920f6303883d1af5232e9668c9f22d211dc23c8803078e1f5a3e6c8fd11da133c28485310ab205f44748507028a248c3e6892d07121e8c49288cb0a4a246447784710616493c48147cd91fa23b429884cf0a121f32491c90702fe248a493c87b10d6127a491c8fd11d924760bf81811261245e48384a7125924461bf80ac91fb23f428684cf12171e640e24905828e0ef41dd84dd0ffe05a247ec4ed02c60ef41dc88fd0f1a27cc294890513ce04043d387a3139227b4a19842524a243743fd89a5136e19143df8285062a264c2528273073e1b844c4904f05fa0eb436a80671bd24ce463b857a920b155c47e878d13e6133c294839505a30b4405a816b1be61ff437088e32526117c480d18b24cd23f63c688fd0a5224b247ec7a70f1a163c0a3874511fa242c43d8503070e0d7c48283d906160c344804905820203fc07d84cf1209242e1c384cf0ff242140b48c7f01f6241648c910b120523f64e58745028e241447e887a920b0e5446f87f919ae05a463f86e101f619dc4e048fd8a0623f2480c901077e2682480ccdb077e26ba47ec3bf137923de1af926491e34c440b48387139523be1b586ad075e026435b88410fda0efc94880e31fb6278c30389d691d7140c303917491cf141c281893e91a3181c5db43f38c0e0fca465c745077a0eec412917511c64da2461c52f0f9922ee0c08940916b0ef41dc8101093d22b629b8f82854f08bc153489f8d6e3f649fe42bd8faa05e2044c0891b760a141bb92fb0cce027440a40899b7603dc1428377062603cc15e80051b22022444f881523b1229e98786dd1c11227e142831301e64554011427b84260ce4145823904f63ffa44cc39f0396098c3838349060a439a44bcfd511b6093244ac40906fe15fc155814d0a261d2427d8473100e11d43ef92789123053429d80cd08e6201c93c47a1850a1e82314c6290f0a48aa443c36f26e921fe695922d04f921ee1dd83bd104521d622d903890cb0e7c90d486386d6333a175c5dd03523f441758935042e1b14246401d873a0dcc28b801c8c7f116c31f48558936125c780485380824cf2426c52d08b646da425cf011e12125c78248478be24c520c4c5f30919007e00f818885e7007c179472f803e1cba03cc01f00f1007600f801c8493007c1244199803e06620eac01f03a9059e00f8166859f007c16740b7803e02da056c01f0159054e00f81529067007c6fc481f803e4d92234c01f08d11abe00f86ae903b007c7974817803e407240ac01f25d9203600f93c88f03007c3c046c7803e1b1a403c01f25e5198600f86609007007c6a947e3803e49623f0c01f24fd09de00f82768fbf007c7ac47d7803e3afa3eac01f1c71092e00f824a875b007c1d64709803e1c223d9c01f0f651f2600f8cc88f8f007c8da457b803e15ea328c01f0ca11ef600f8d588f77007c92047b1803e49323b3c01f2475160e00f9020895f007c8d441e5803e0792253c01f0ecd123600f85828047007c01140ab8bfa41d200fc8ef0156087c00f44358986322a152c471098612ba10dc1ad0cad062680e87b0808b11c426384ac802b062432e8533002a11c426382651df63e0a00dc471098e14cc022401588e2131c00a86ff21e900560c4865d0a66006c00a834706a2098a00ac4c70042005208ec35f0249008628482a4802b005406280cb0042086c0c2402188e2131c299814d0a2a1ec4753840f0956011488b401b88e2131c0228e00802b086c32e8471098e14cc010801b002a129c08e84ac8313179c32e877f03121c74191869f08c6086c0c541898bce1dfc263865d26fe062413281cd0dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b6425f85430fea34ac03684b70f4a1cf439c831f0bca2672036c4a50a42001c28083bd077648fc441854708921d1c0a28ed9096e237c0368585059a2704238924f13520e3c00e4585894a14840038501077a0eec91f8747028a3b642a187f510821612004c29d19ee00222ecc7970e7a1d0434e86c10bb21d9a036c5430fea0ef41dd84a5000e48fc42085010e8e05142908ed900da16161ae8389075e04e47e7406d894a14840038501077a0eec91f88830a8e11243a381451db212dc3fc88df12a648340368c752622335c32089c1016a03ec37081988a87001c2528501028a0ef41dd87470a421372072c39d01ca1cac3f144f5902e1cec2f0933b091913ae39786210c2a127e37d86f10919110e0038145077a0eec4a6441d86ba042c29383d8883711c429e84b486630f241e58167103e49e2003c021000e247a196c02111890cae0b084fa85c314dc3dd817883df13d49e64007800e23a20ccc4eb088500763b987710c821b844804007803a001c0cc82e113e612dc25d81ef13cd0b861bf819b097606244f54199803a001c0cc84bb123206261bf907b0e9214540a6877f00363a9c2ce86f1031106769aa8163093d066629084b70332257c0bd89c9071212ec4f3847122d614dc92789a5136e0c3414085428333066425d89e6833312dc09fc4710efe43dc966410d8976256a05fc30d11ed0076003801d097612dc49681ef123101b61de83bb028e2354036401d800e12ec00e406d872a107200ec919000e12dc25f801d08e2148427f85471102236c1dd83bd0e8a20dc19887150ee1007600e8471089214cc48689250efe48c400a911b095a1bfc476803911923c943dd401d889e244c1df890c800f00744748859094a001c27f87470f521f3448384ff077a0eec3a385211db20cac2a288831fb21d5c44587c3066231c42b485630abe1a5432788bd0d7d002e882818a800f007448c800726aa24a2003c92910b21294474801d0b0a239c0ce83890a420eec003800b09fa1504441885b083617f424882e08017152444580bf0f8620244d040078712038c0038471017e26841868809107e210c46d87e920de050437080fb0a6612d2003c4fd089614843a3832d0ad2002c00380030ac615142478199110a0c2c3f486ed118e1f3c3f2806d021a04fa473c859094a23a447389bd1a2213f41bf85210776271422785411106216c9ac841a91cf1d249ea88e891c3131487a40bf81ee02fc33c48bb85ca244a45ac51b116921c61c180ba90b3007442c892c90d7279c08f89c890b324643dfc6f70efd1ea61de83bb028e148c76c467b88f2044407691c685bf14dc3a4847105be41ea1dcc02103190cb61de83bb028e3b6200ec01d11d106661de83bb0a8a0ee4440832d065620da00ec4a5003a066433d890702061efc3d484ff1252053408180fb0e92240c48983a1055614ec2e6881f903e0c3a240c53b09011ea628f87a88f7f147c27e89070f53240c66d88ff0d2b0d6418683b88cf700740cc849f8042062a1dcc3bd077602ec19883331db1066608087cc803b12940cc801d07720ef428f849f0f7e22142a284ff0cf61ea41dc83bd0a3e127c3df88850a8a13fc34a88ed06fe1d2428f83b9077a127c3df88850a8a13f4470817b137a272c2bf88591a22271242ccd9f1122263234ac7a911da14f412489068cf712941dc83bd0a3e127c3df88850a8a13fc0cc867b0d2a24a240fc4750fad1a561bf819a8cf7129428f83b9077a127c3df88850a8a13fc0cc88e110e21f0c33d89f3071221b440489b719b6269233dc4a50a3e0ee41de849f0f7e22142a4819911c221c43e1867b1a221a5233dc92d071219ec3b9469593de0e2443688091512336c4d14199803a0ee41de851f093e1efc442819912721a544a3881f129632cc27e86cf127e12cca25893304e6250a40fc51f07720ef424f87bf110a1a544a389310a8a13f440f893e83330ee41de851f093e1efc44281990a8909262898248833313fc42c401d87720ef428f849f10e21ffc0a3892f02d236349888333124e13f427f8199129624e449f89470a7200720ccc16907224c440cc88f126aa27ca0ccc86b033122d629c8248833327244d4898d137a0dfc2bf819890d70dc44898903125215fc3c4827690c3038c07a80ef028203ec3f04839937627444e6910513a5208e18a87a08f9b05ec47647a992be05ec4e444a5923e008601084a5120d12be3c39018894b1ea40c0892d02fe23b414c86e10f2a129c25787cd077a12944f3893b0202321c1c8901913251296257891905321b842938745028e0ef41dc83bb0202129443588230a0e23a23d4c7a9095e00843e683bd077220e44dd89c1127214940be8953072a040425e892b18fd20e63d4891d072a21843d48839095e1f3408081690ff61efc45a8181126d21863d484af117520e625785250a5225040bd895a8f5320e43d3935509a205540bf87a91916239a3d4c1450e8e0ef41dd87a90a4a208c3fc8d4311d920e601089068f532464257c4c30042241c0c0894f095e1ea43d389571072250c23184e890731e9c0bf83bd0776051428288390e8a2494476892d0a520e5441b890508c61fac4a48fac907314140a2817f077a0eec4968929124a23b43a38d0d0f3a14a42fe886111e51ea60bf84af129e1ea40a2850507e610541de83bb1252) (ReplayFast.packedGroup 6 0x281c2a58a9304462adc1088a4f04e6042455a8563a8962aa2108c223156e158c1088797156908461088a750a96159e5498085060e28e49c88a848ac7088c9ee8ab68423088c55b8a070a962a4c1088a4f04e62ad40848aa905a7189c9874109872a33ac311809702120c143f59335150908461088a068447281c2a58a9306ba14a41ca8223149e084c1088a7527021dcc32082d3200a4c8c19b8da5216220fa169c3950ff2210463a83af016a0c1c133839f1509088e503854b15260d741ca8747028e13bc51c8fd511b61aa40e58a8520e20b4c5db8223106908461088a388a97281c2a58ab70abf28e41cc8d28877b0ef4559454b87320dac9998a4f09de4bc45428319266913be28387eb119e33dc5db44e38f4e2aca17ac3990a52084c17a90b11552220467844dd8732084c6cc90b10bfa4b4a252c4ff06ca0e6429482132162220446785470eb211242fe865d1a2d110e9aa8ab688330efc54f43f392d633c21dec16323e50eee18f803a84230dd4109939103523fcc5428657012217f44448ab70c662aa40848a93063a00ea084c505072a1c9465d9426810b090c1c382731472293c9c88213150a021453a81a91fe6024408483750cae281c2fe872501322aa43198ab6821309cc52782131472090c9c88a85010a29d47f9852901522aa4092908506be3f5455b8881042233c455940858a521d1c1c3814706b20a04981926507b2190c41f81091faa20d40428c7484231e7455a827114c628e49c88a85024a0d642548a74810b0214108432d86f60cb455b8629077323f455a833384e2298a196c163065a29d403f878d150a048407f830b1e160c8451c432d86be1d141c3816300fe2a14183828124ca20fc7ea882b01fe0b5c0b2824f037a02d4912939c833b05f4503415983022aca086c7f911be335c98886e101f63512036c17f156500863d2937a80130dbc2818ab3255a2ae42908bb7119e235c46d885f0a8e11242258a9f0f4a4dec2f28a850d3e0e3c8e8400786ba458a001c007000605541dc4003800601b449640038042000c2528009023e0432004c021096e001c9aa892906d61d142528501028a0ef41dd800902b21374412887b08861fd446b888301c6234c75b87590a8e024435b85fd0892438448941598042129428f84bf023e275c1df89ce804301b44969355125205640038155004206120acc4a5000e14041de83bb0e8a051476c80090e96147c0a788bb1231002625280070f26249422783f28007001c25285010a4606742c280030f5215143a283331102220c1568fd50fda03ec19689c9020234ac84289e7134a26dc3858d448007000c3a28008800716140ce84a50a46001c2808145077a0eec26e88250ffe235c0ac80030d6e3adc20c8d8d136e1be436986c30f011066003814507760ef425285010a46209446b815900061adc75b84dd0ffe16140ce89e70832152c07d84ee88330674003814507760ef425285010a46209446b815900061adc75b886b0b0905660038145094a148c280887b11060eec1de84dd0fea16140ce80e308863f3c166886a8007001c25285010a460eec1de814509ba1ffc0ce800306ba0d8c1b589c9134a1eb484289b68007000c003814507760ef425285010a46209446b85fd176e00260ce89288007001c25285010a460eec1de814509ba1fd40ac8091096e138c43d88830a8e112441288d7033a414c0018bb71251000e00384a50a02148c1dd83bd028a13743fa815910f6220c2a3819d0832277400189bd00120e344d787ad24862682004c007094a140429183bb077a051426e87f502ae04b44824003800e05141dd83bd094a1404291882511ae3adc43d88830a8e13743fa81590832055c3e1856b0ad2000c2b1855f0ace0e1c00483ae8b0b0674252852300da001c2808145077a0eec4f9874506d6110c26e882510f61ea407187f511ae220c25b81591d6e1d642a3809122fa1adc2fe844921c22782108c2110fb5150e25b819880db12940038501077a0eec3a381450a423b6425f85430fea34ac91f8883059a12dc2c28395071e01b433946958dfe3512036c007094a14042a187f5064e05640ab80e300da14841de83bb247e220c2a38747028a209446b9355077e1a5433e89a522fa268234ac007094a14042a187f5064e05641c78521077a0eec91f88830a8e05143a3882511ae26dc8be89ae8ce7273c4aa82e71355161625280070a020ef41dd8747028a148476c84bf00da48fc4418547104a235c46f87730b0a1a544e893550ce62edc4e946958b0a1a541de83bb094a001c91f88df0a421dcc2808747028a220c166806d0a8e209446b87150ce62edc397935513cd1cbe00384a50a0205141de83bb247e220c3a385211db2151c22484b711be007238ac3bf13b5161634a83bd07761294003923f11be14843b986410ee21b842808747028a3b6425f806d0756220c2a38449104a235c33787a50b0a1adc75b8d1d10711a561de83bb094a001c91f88df0a421dc437085010e8e051476c84bf0a861fd4695806d104a235c34a85850d6e3adc38a935513a51c5603683bd07761294003923f11be14843b886e10a021d1c0a28ed9096e34bc18f88fe8d2b129429080070a020ef41dd923f1106151c6788747028a3b641668449096e237c00e89e28b0b12940038501077a0eec3a381450a42)) (q (ReplayFast.packedGroup 6 0x298c11183bb14e9035e55c8159149e281c55b836b0e8a0514a1680851442469c531839301fa2aa41718a93052e1124225825d153e237c42088830bca1dcc3b883af0a8a19043708247060a12dc34d873f0bfa1adc4448bb71ea6105c4678837106a1a9c06b82cb052611bc14142e38f4a002207ecab9010a28840ac8a4f234e298c1c98a07156e03f422e88db077109163c5800882b32adc50383fb1552106455b8a0707f62aa400480851442432c53187a5048900260428a21077a002455b81591572144c1574159877a002455b87cb155250b40428a21029e056455a8cf1089e220446d8d3714c6084c1d28303085a03341718443952640cca1842e38ba6111403382e282b3002455b88dd077900260048ab90a960564549844309bb09c455a4443810a288400484dc852f0e14503836b285a151c441888b0cbe1f0c51c83af03524c8c53a4159810a28840048ab9140e0dac2b48aa9100a2c3455a4009940e0ef4a16800915260a5c2a381591106222c53187ed1fb21f0c80292911d6e36941ba829d14e90a5e0048a93140e0dac2b38aa9100a2ad4a16844b153e097446f8841110646b46d285450dc20c1425b8d2c82b30e24503836b0e8a0514a1694310a8e091c4408883147220d43f68fd90cbe06a49488eb7052e29d2004c53f077a281c1b585671552201455a80090bfa110c224844b02b21a82221c53f077a281c1b792b9285a151c44187ed2486110a2b3c53f0ad62ad42af8a63031a0ef42b385d28abf281c6cf88df11b63f642048bb70bfa157a2b5c56915260e241de8a0701fa236c3b98641251d15a61de808514420dbc1cd83b70acf088c221c31f14e90ef650380851442293c2218a93077a2ae42b38aa904da0fcc531865b15690ef62218a93149e0ef455b942d140e0e242b38aa919d6188c1f983050fd61fb455a88db110646b43b985470a8a1b843208449096e17622b3c4431526293c2718a4f077a512c55b4443949e110c1deca0707f62aa420c808514420ef426ecb0d15710ef650383fb15520ef420ccab50982114420c43bd810a288450383fb155203f422e90cb11b6298c1c983b98ee60be632091b8848b09b45494223940e50b492187ed1106088a042c085048a1e0c17c82450772021428d85668773137454982f9048a0df404283bd0f3a0ee22b3c779016d13760b18085048a129c0c24245848a148c55980850ace2a4c2b48ab504e213722b4c2450a462acc17c80850f22118c7a786590dde1de43e384690bc21a5a2b3c2f9065a0212029c36b00a50cb69ab8a38848b2adc17c80850ace2acc122832d03022a4a122c245156a281c1b585690ff2014e3f68fd91af6014c5544569810a01fc8428a84848b09142c74567956e058c29f818b0ace1e3c04245678ace2ad427f856911021514678916f077e2aa22b4c0850a723f5484291ff1509159e12286648abf13fc3f5888111a6151c048844920a5152e80c8a6289c709cc55a44dd94c60dce3c6901885f3293c17c8a93010a09cc55a878b06e6298c80c808486e70be4549826d149d0be617c8a6321a6021217cc245156a0bd61378a4e848b4ab404242118966124470a41598bca2a7a07ec7eb119e234c07e8bb682130db41428cd30219021655c808514c614a41ca8747028e225c0848a750422293c137826d156a2a4c51c82f5156e0dcc3cf935f150a0a049e081590c7108461088a93010a298c55c8897107e042453a8395101108460428a631572091455b938b156a19141084245821229d40428a631572225c46788810fd614a41ca8747028e0d9426e8ab5241e19146bd8a3911be238c86e8aa90ffa03ec63a80b5048a206413f828126d62a145038397062e33940548e1505f203bc0e880232186482a26ec3652662281c6ca818115522acc28185450a8e1d648b784490bfa1e942db4109810a298c55c88970a520424527826f04da2ad454982f50ada2ada17ac8cf110247842778aa9140e060455984ff044715141df916e821302145318ab9021244c455a82710c8a2a4c108d0dd02b34df41084109810a298c55c8ab702122ad4138864514722a4c86e80fb02b2084607f8a8482b30c7414287d31a8a1c446934109810a298c55c8897119e20fc1ca8109140e3654554850302b22a4c1af83af279a451c51c83051fd5056655c808514c636545548897110214a418f8181156615142a384b70892112c54f87a51a5e179435090ed0d3e170c3e34109810a298c55c8897119e1fac4698bb7012217f488f8a38810b2ae41088159149e021455a82730abe2a4a042c08514ea056452783610212157c5498a390a962a141838707039e1ec20acc08514ea04244108ab50ace0bd40ac4085821202145278223156a09cc4498a92844744d408440858e9204240a68d7107762a145499131156a0c2c04242119572042455b8223149e0da41088ab504e62a4c51c83710732486454292f1119e4d8402684e28423293c08484dd152628e41b482110a9714a41ca831b1132439c32083490ee606d447180b50ffa31d226ec39906e24dd451c44a5850a0c4c8734223956e2ae4084822314ea0d942528ab50ace084c1cc90b1119e35ec55484dd030213fc55944a5956e2ae41118a7506ca04242528a9304224e4451c44a5894a0562111c3bb15260d7c084814d075a08460928a848213) (q (ReplayFast.packedGroup 6 0x62c8b586a88ddf202453d46318c62187c246440d881a008a369c4c71159080e19082028d9b1c9c39a82c08d8f001491c46c382623dea354cce5098e1dfc3548660857b0e9415e46c19f023c2c0988e608d6b0c2c1868c128d530dec0a68111022e05bc0b687bb0d62430c04e92608d4f0f2424f440da186103234bc2130d2d11de23b86b48d2f0dec8d04673a0964b32332c3592731198623892cc8cbf482c01140db813a036a09fc4c7027d1966370877e8c87430c1aa443b846e08ec2c9843a8773430c1dc463988c2232a319c31d257118be6fa8faf058518a60d48ff304761d7473f412982523b92313c12b1e3502be28d80ae8c3b48bc0c140dd81ba09822edc1d308d11766410818c81b7028c01140af8bb60e9c1bf814d0e924b843c185d91a0e48ac36086cd01be1984702905b01b60a3c05786788bb30dfc3c18d07227e1b1c36085d88bb71e0c3b180b7275e176633086f5289917463778660813f027c40a404b829a1d2402545cf8a7622522dbc50109fa2c0a2d4c62f0c3a1232076c31303520a140768d9088e70c6c95040ed9bea4554904821501da008a22bc5e708ad003635286490c8e00348bb43318e9614f423983308b1f13fc2a3886f23c1080e0d49275040516163d192ae8adb1974231805a8ad7179c39d4569978a049459245678b1a158e35f88b90a39157e3a690548a9b1d34239454b980a09cc5d9400d914a152a001c0030019052600181488383000c0e0454b8006215a29cc003111d1476001886689c7000c3d744dd870e0e1459840898d4217f43e4808888df0dbc01044558f4e16a2221c7911ff50ef61d083bd0b9910661859302882f0e2c13e43cb84260dec1d2814f1a9e37ac94f865104ce11540768f57050e13cca0243bd902a4a9c1dcc41125290cce1c28550865b0ffc6e542f586ca2012176c7ed1fb2334c4699047176d0b8e3c7839b04bd0b2e1cd82978f4a097a149c30b1b9d0a0e802888284ab0a14669410986220422123c0a9202508ae0e58255016a3ca2111c5e518b106ce1b88020833b3514a1185d081fb1f1c13d40ad86fa02b2044d3450eb5014e29c8052810b4fbc84240538efa1bbc3f1404b903e4512004c00901fa014c0258a6280a72ad40048053152602145108e1d0445012e0298a93001203f426e400980962adc55c80090a422acc3cc808881af0f2c3eb914481130214510800915721484559804b156e05f4503805315260e2426b855124a629d2025cab901ae281c0258aa900121484559805315260e2404480990c0e1c4c55a404b80121484559805315260e240258089860a014c5498089149e077c1858a7514722a140acc37503520a1411540d780122ae42908ab3010a05f4510405380120214510805302fe2acc2908ab90a3a0922029c085144205fc0428a2100a605ec503405380122acc2908ab9156e021451080531c3a4c2452783fb1551014e53180091566148455c92ad156a0bd40298ab280db0dbc8fb83110e1206cc73f4053801214841968ab88013021451080091566014c286817f152601b455c8787055e293c06b84e280db02145108009156606740428a2100122acc0bf8a9300da2ad40ac822384e6293a0acc009156645fc029406d80a600245598085144205fc5498389095229d42a885050ac5014e0428a2100122acc0ce8ab700122acc0368a930112293c0298ab904462ad404281591441088e283808514421c5c53183850aa229d41b5807f04962a140d9830b0b9d014e06b8ab507120224527800915660214510805311be34dc3b98a630c82048e1d2901e81af00243898ab2811309cc55a83fb1552021451090cb1d2101b60428a2100da00260428a210012022411180d7048e293c1418a9302462ad2108d3970f95048e1c4814f04222aa427e844f286215343208a63074a084c21680cd060609ac17680dd81ba048a141c2d51571091e06b8a9309c6088e0448d11001102260448ab9156e021451080d715260d7c07e8ab5100a2aa4984833281fb02146fb8a20815713fc02c80ab1f8d022655b8009010a288404480d715260d7c07e8ab5100a2aa41388a63074a10b40668e1501b2084c14d80a906f6098411b8067208903f606b8a93001202145108d95234e2aa453180fd0892112c54f85e5071228e411185fd0d3619043b988df11ca3f643e193fd0d6e24844048a74844717941c4835f09fe4f3402c8d47119e12dc18288db235a1b8439f86d703de29d207ec00307120d7c27f89150a8e50c444088831116192432388db1fb21f0c51c91ad27fa4f341d786a50d6e16342fe888f124222fc53a83070dd9022655b84ff001202145108a4f01ae2a4c1c48273156a09b453190cb085a2aa430881ef1a8e29d4182830b01122a1206bc009010a05ec510400981ae002407e878915261e1455a80851442088c52781599c3a0cca07ecab901fa2ad406b942d140e0214510814f02b22aa41f98cf1089e293c44088db1a6e298c10983a5085a03341818443048b037422285db0247019c091415981fa035c004853f0446293c25981592091088e07e8ab502b209cc549415981ae1e6c00440fd81ae1e5c00440d781fa2ad406b8159149e02145108e1d14c6088c1388a928447035c3c7800881fb091406bc159149e281c55b836b001214fc55c80d7156a1eac4028aa90abe) (ReplayFast.packedGroup 6 0xd1420793c710d501463a792fc806f20dc354801106de0c8c1db83430a7e05844354035944a28546c98a28802300441df8837002100ce5608a27241e2b12014c9fb01d22962008c6a906de14fc0bc8033062e00a40088035006e01943bb926d000a0bbc0288eaa806f4d2c02e80cf0eee49b44608184806b05e401486a906de000401a8065019e1ddc936808d0a7e4f1c0c2403580521aa40198317006a01548c84035800205e401480110d5200cc18b83970a7e081438c82fb05fe0d2c0f28847011a4f1a014c6a906de00cc18b83970a7e00a401a807100de15743aa803703d608dc1a4835100a21bfc17e403786de0c5c1cb806f0eaa01c41298037035a046c38682fb07a60a2c32f411b8a66094c08d848d042e1f2a01bc1ff047610ec2ef85a8806b00a4354836f00660c5c1cb853f006a074c0e881eb006e07f48c081e7104907f623590e3088100de014803500661c2c0e886a906de0c5c1cb803705fa0d244628074806f1aa41b7853f117900d629f846b00521aa40198317006a00dc22081fd0e1a0d32129c705272507f601986a9062e14fc01a81ad03fa14cc235866d0bee10fa0fec5331e7e1c0c0b3403586de0c5c0ff871907a60bfc456823680531aa401980350051079e11b823b069222643ae85a905ee11da01ac5eb006906667588534806b0c5c2628856805314fc2358033006a1aa41b78317072e079c77c811f0e321e6c398843b115a225c014819883cf000429f8033006a07440e986a906de0c5c1cb81791a6606b40d5926d00a222643ad8355091a0a2c2098184806b1aa4019831703fa08140d580348237046c382848d0b521cba08dd39307a6232a01ac6a9072e14fc38c82fb07a60bfc14588ad0236197a019c1790d520dbc01993e1006a0194129926921b61ddc815926d1fe615e414783b1020900d60bc8033006a239c354803302f201741b78777019e023441c926924da14cc29f846b03ce43c43b48512806b20e40fe80350409079e1b792690be243c201ac1a902f200cc29980110d520dbc38c87310f9a0cf425884ab0762018c4374033907205e40f385cd057207ac0f990d7258615bc019853308820ffc365403380c21aa41b7853f00ea00cc01a81850cf220922e6c1e70b9a20e40bc86a90a7e01bc038836f0762157408f86fb07fe10040ff81ad035221bc87a92cd0d621ec23cfd03b19ce08e22e6c5330a7e11ac0f38179210e4c3425645358a6611047ef90870fb5079e29a85cd099a079a2e6c839269614d641c86a90a7e11ac29983b10b9a3ac47ef90870882491c94c8dd30a69173623582050e62223a1d9cac3089e2ac20bcc6a90a7e0c8c0bc85cd0dfe46741a4828b0d520dbc1cd832302da14fc75587e108d632bc0d588c50765173629f86a902f205b429b80c90f3e1f5c23c84ac82f30e6c0bd879b023e14dc0bc8c8f022e1e7c418839b0a6e05e408b81112186323c0a7836f0822489c014912d19da08e40d485cc8f3f1e6c191836f035621643cf902b1a6615bc019882490b306ac0fe88590066178c41247af9c2a02a43d748e7a7ca08ca3bbd08921b608da289c51300511d6e1cb855e887314cc21c875a81fb075c07e926d06a914d629a877709690a362fe8cde81fb0a340ec80fc91bb075c22248d588e221ec87a45138e92144c75348cb8b5208f2463cb5f28b230fa462c1ab240123060468005278d22ee01c88bb00e922f664788ad02ee379c0c248bb80be3e0a456c11b0ea922661a4821705fa1c14246489785fe0bf40f68e2e912b3e7c35984aa8eab323c0c2811381b6056c0898754911f14cc220843f2316103c44745f1885217c431a87890cd9223e2e190c090f71c44249486f88f2430c359486b86de340a344d33f0479186630c886a879b053c299868919da4f2c23483cd0b991d86350876110d7203440b873890cf1d343188cec8c97192c73094691f0104a60948f0a90b74f3c9754859835607fa321c56f1d1517361b7839b0b9a0444147864290af08140f3c53308e23e0c0f390f4908f05b40c24839876a1aa241bc00128a1202e0a8880a906306141d882e0904b38b411d4821835239fc7f947ff830a05b49ed43b3846e444c1d947e58a6e079c255469f8a6613342f28461068f1a7c35093cb0caa1f1a0b0c347029a11c426385151d4e05840ad903b046d1bee26685330df51f8e2668323201e44042f591d70b46127a209c2170046104c04747cb8b3e08f442386348df703443e58441210e1bec3edd2470cd91f3e58d8b0f1b262c623e6d0db00c612c23e5c4e1259a43d47ef86ff27c91ec6850849e8f5f08dc418859f847a167c11b46b389e61acc1aa44f789ee499a047c02301b6023a3d4c515098e11c40a685330cc21dfc8a687110d62124c850815b093e169411d44ad896a1c6c25640518226430c028479f8e621c642e093eb09611e4e14080e927711e462278d928eb71d6c3ef4469803611a23c2c6b712411e0623884c7249d1df62f193a88ef7131c35393da8ef31e2c454443d8812117421e425184a23daa31cc3c508c214cc31c87bb01863c923b3c03921551d8e1af835d141910363eb840c8eb7054446046a98d52500a206c40d0142008a397c21704791c9e3a582130ef51c1e3838e148e2b08f411d804121851c2603190268e0f053420490ea8deb0c5447746a98a7e)))) (q (q (ReplayFast.packedGroup 6 0x28a2225c17900d2112c12d839309620bec55244b18a42478446788db0cb21dc215cc523072205ac0b48545016a03ec25c417980d2113c225801114960bec52940d189fa0ae2034c0d10022096c00e811f00d103460bc825b003a12c4008811f01a113960bd93e68963004427e85211b26151c4418fd9051b2b048f08a5282f3004412d801d02f24ab4034c06914d105e600e811f09620a3417d8178851b13f414644b1803a096c258854911063f643d2811f002213f426d93010dc205ec008811f0a92220c7ec84db0a4213ac272831f0dae4ec2275c54911061fb427544b184b6004400e811f0a92220c7ec88811faa1e94a1c84db27ce421425884f9948e21f454544eb8c4621f450644e593f2161c52244db958a478452b44cd96c2478459344b9896e45a225ac4bf165d12c61cb831926f60ce41eb434799a62b4a18bc6070c162ca2147d4211639096e9aa801c83a3282c3118a52818b03144fd4199941e025c52b40d194ae007e1378ac2803b500c12d83170332007c3df80d1003a07449ff84ff051d07461a381d1096212fc09f8b50896312546598fc718e2220c44585b11fb21f0c2589147279a193c2c686a50bde1bb445f88a30a72119c13689908963300413686a917b107461a38c6d18ba2d7c1af84bf0a4602ec18681d0803b034418b81990f7e0d1ca01825b003e112426684b10a42007447287c3101211c4658813f167112c66368b5f06be148c14988eb187d0346a0180d108c3000402ac14d0a2a118421d8051022e104402a40d18f7e007c22482fb099a03440b68460895b0d6c1af8bd888ef04ac6de446986f61eba047d0c3011d1186263866081db0dec076441d871a1072229c379114d0bae19082ea888b14043514199882a066221dc14d278d10e61b18792856f0adc3634331829e0cc2057d107015d0ec61c783b0883f0044004441b842606d20d8c39f036108c61b5823088270d7435643d9870e0f621d8c1030b55070e26881c282a70dd40a941998332007c2258317002249cc52f4199803e0c5c17d844f0761034622081990b8603421ffc38507120e1c59a43cd870a0e2453543b18022299c1368a5286a30044526434d89fe0d7c05d434b86be0d745834347870a0e2460140ab86be02aa1a2c52311be1fe44418cd7241a4c4463a85450dc2190407d80b50a850c5e548801f062e112c5474317803e0c5c17dc4cd05f50cf6074914a83770dac0dd8882862f2a5c2278a9085f711c4299846121ea4f2c1e1849f10063f2a177c60727990a3e09f8c6c83cf0dd43f68da51f9e0c1418580e305da2d1c36b918481a700440f3400381a6000a0f3c1e71521007e00f917084772b346958b36803f096c008828f14d2007c034ca4314c208ec535401f80d2007a147c8eb05de0bec27f8011051e096c18b8841108a3f6442f93cd0a8e148452b861115610c5e136815e85f70a3c008825b05ef09b452a42ef80220a3c00f913d250d007e00f88a8851f0a3c52e42b98b1e478430884db083d0a3e12d93f90f7e2a6c146c3930cb230ca12dc53f03120632129c097149108ee290858e842f0d6c8b141fd8c9e2a220f3ca990b1e29220f2c4c709d63f220f0c5e703fd0776688818c83a345ac61441b9955a2ac43228a6082bf06e452a40c58c46290a00fc53f031a062429f818b003e03143df87aa818b133431c401f8a7e062c0af80c5003e1a3c29f818b031a14cc223904b0822103c256811700a906e63278a46803f14fc0c5801f02bf232436940cb8e3a1cd4258401f818a14fc0c5818d0a6610fc22090870822103c32a84ad022e007a062c53f0316004423587ab0dee0c0406588c9019212c439a87310189032e44784530e6a1cc408b80c5a0b207fc439820480ab006c00f40118a7e1aa40088055018a0dbc1cc83b704264d843d7885b030903160628015002103163548055018a0dbc9bd40c58d52004402a853f03a203340c280cb018a14cc2ae836f07320edc109831f26c21acc0af81b91aaa13e48a8856f0aee12d431a9029060506e6008853f030a19a4331801e82bf0e64109836f202633b411c80a302be10e497781b883a3015400885330d5214fc2ae836f07320edc10990d5088a19a41cc831f26c21acc12d81e081fb084c07e4119951640144ff40558d521e9402a406982321c2c20d40558d5200441dd86a9002214fc034805482370124146833c80ab0e641b7879b0aba01540c240698a66033421693cf024619a4331817b029e11c41cc821306de131c40b822709ca225201bd16b03090046008811b0a7e01a401b818480d31a7c00d8533098e11c40a6851519ca365402888170926077485588ab0b2e43ac1a384330d3100de354836f02360e6c1db831f0236004434f86a9002211bc3548011023614fc1b7839b076e05ec2638323006e01ec03481d10ffe2034390938683a30dbc1cd83b7064607442f0872d08d207943908f5106921a220f2c6850d2611020e8c01b098e1d8430c83cd0d3105e625f8aa682c328a4a2c8a8c82371aa43d28010806f14cc00d8036819f19147e3408d9512516451240118a7e157429986a9023e004403884090036219c10e4071947a28b451b8a4100cb13f43c84055898e11c465885150efe1ea402886a6808b191425c403783c60112008c0370d520dbc008935f0a7e0c8c3f183b70e9e) (q (ReplayFast.packedGroup 6 0xef667283bd02da032406187d70b063f020b0c035280504663688822806b00d408c8015001212ec28f84fd0a8a220c7ec935509b5046627e80150232002425d8161158611dc28f82f509410586237817b02c111de53e817b08ed0b36071867c823313f400a8a0f00120b344418fd902322b0c46884a1a6aa2b1223bc4bb14520584068822d14d5046650782cd11061fb46958a7d059647ca01ac11926aa00d2225c8811106236c7ec886d148e478454542b38dd6128212eca891b3e296a01ac015001213f429084bb0a8a220c7ec81bb006a1394227800909fa12ec0dd825d089500d627e8521002a002425d854511063f640dd84e5002a002427e85210976151444088db10da06ec1228015001212ec27e81bb04ba14840bd84fd144e289401a82f5045a285a12ec00909fa14842a2888111b621b4237824582f6286208cd3550232103c25d852109fa15144418fd9048a09744fc91e1141909763f6825d0c462952122c40f09fa148425d85451102236c43681190489078e0f186d72555091627e854511061fb427c84eb0be227e41598a54827f0334122842c82334d54256840f0232113c560813f141504662078521097613f42a0888111b621b444184ad06de11dc08c84fd1512364c52d4477881e12b429084bb09fa1504441836f098208b423b8a0b141a0bd44fe44c18a4212ec27e85411106130466c83190b9a2b04305cd9314d117367ec88d104aa29e2260ca0b1b2627ea256d38b095a103c25d852109fa1514440888311b621b42378a8b04ba27fa256c40f23e60e6c2378521097613f42a0888111b621b425d852113fe336414b8a6c88ef33648028a7a881f0054004435389764d9a156cbed210a2cc212dc3150da21b5498987bd102a3d7a119d1e1164106ee1ca8c82827f06ec16640d18722320a00ec3ad06a6096a00ac01d243e0ab40c480d1055a04fc2078011002a08cc0a685150efe014402a849f07870f0c0004233898212b423b85cd0a4208cc1858bc3059f09cc544423389fe0ebc41f8841108a3f547ec885f059e01342a3823316b517de22885488bbf0c345c045cd89822d7c61f852305250d46186835089830e241c38b5e88ef30f45ae812518d908ce29183d9210a03ec5448451046630c220cc387052504fe09f80d11521103e2e6853f027e062a156c13f280508961ae85010a460e1c1128545017611dc15643c79a56305a1e2c88311161fb43e18fcf1b4a0c2c09c8c3d178633dc02c43518616303a1a2cfd9009904fe08f80d11562007409f801501a20d140bd852100220e6405883c506a10ece3cd887886a30ecc1a843c5995e033488883c505c10ece2609355155d0d1600a80d1155904fe09f811f01a22ac209fc0d1027e287a167cb23210a2f0a13cca051a5629ca08bcc0f24862bda088cacf1a562ce2068c345003a14fc06881110ef20d12088c42d0fb219ac0668441244e044408b846b081e104401183c7059d07964688a5282bf306457988d1183503461a2801d002203440af8449089e00541d98a53019a4f3c290835b08822a24320841882bf03440af81e504f209cc56142798022295a0f2c15f01a213f4290854711161f0c2ef81e506b609cc13c858f86162a220f2c0d109fa0d1400e85210a8e222c3e1829f286219041d580110a7e2914066818d14560c842fb415f81a20d1400e81e502bd0fce1ad83591489057e00893cf02be295c5628a8d0c224fd20afd06309fa14842a3888311163f643e1815f04f247841858a8a81a300441a2801d002a0344224844f07662a5c29080cd279e05ec2208a8903a219041c792b281a303440c4944f01a1034e9aa818c81a30d14068817b01a5034600a8011007a182c1f985210332034456243f38b1e2b041f98a0c8c1727e452a860b14ad034e54d852101a5182e29088628bef0e94133923d069203cc17045f193f234ac52245df868a17369e7801c8b570d7c40245a98036205a2c3c31d264115e61a7848c8aef2c9c3088b60868b0d1429f8543823e062a1a2c015068a150c2278a248a870d1400a8a29002213f4290854711063f645128a1327ce4d541398a1a868b00541a283b3246232ba1a2c015068a004429184fd0a8e220c7ec8ac309b6295c139935515350d1627e83448a73503454c4535873e42ca289c9f5012e284a25ccb3b04e62c7a222c4450616193ca0c932a888b2c842c78b46868b196483342b9800a03f212dc31502a508961ae825b088a49943f581330449096e7e7835d088a04e4932425181fe0e3419e4015802a0072116c311007505e6227887c80d30da430887450c46025c3f587f1250220d440d822c803b01a4530825109fe01a400e8179057205ec09f825a85734d54a05425184a201a41a8826f15590946034801d255a2ac41288069003a0ae425f813f02f60bec5a842b98cb24c02128c01d255a01a45588393003a01a43d2853f08e20bec2638a9d097e4c047e386e1030a1ffc9ed8ec90fca09420bcc11f02f1096e9aa93fe82f34d546364069803a13f412d80690892113c0bc821f068a2b04533828d07f6233c46b8a0b1faa217c15c844b82f628921a2c17900d2112412d84fd003a112c53483fb23c24ab44fd8fd914d60d140bd8a14889705e410f80690892096c27e801d08964ab456284db07f6233c46b8a0f1faa217c15c84b182f6) (ReplayFast.packedGroup 6 0x29e446889fc805300643a5853f00520a14036822d1ae217a40a6818680db00a466d806d280503f67ec87ed22b101b6014837500320c4420792b101fa01b435b817b116a13f425d851f0a8a220c7ec80c7144a3c8c513406d87461d2c1ba8285029a0d5410a90a10622482403694131a8a019c82740fd803200a420780fd0f121b6c13b40fd80320dd418892b109fa12ec28f854511060a1406392bf282a27d2063c51f09fa320c068832714d220145334029803200a406380fd081e147c537917119362a5c17a80af153103f61bd80c4818f13f400a82170012147c25d854511061fb407e40298032005401480c70012147c0a1815f26b6474c3c58a6f03da2a620afc009060a0dec0cd84fd02c21be40af8fed0f16194c32684f4818f006427e840f0a3e12ec2a288830fda3f6410b823b26b6031c8e9423b8a3e12ec2a288830fda08ec0b080d124862ba210bc01904074afc8f9402989fa005401481430012297406883bd143507b617a8a9682c32cdc0688be282bf13f428f84bb0a8a220c7ec815f01a22fec17a8bf882bf2d349c28b4e82873a8400c4029803213f400a80290012147c25d854511061fb495f80fd940234ac53740c78f16057c9218aff270a2c02014c4fd0012147c25d8545110a1fa444187ed005227d46958a16805303440148352818b1e3c9bd403587fe202200cc161003200d427e8015018e0314004851f0976151444587c314ae085c54640f3897602ea062c4fd01e603140048a8d0a3e12ec18581030a8a02ec440888506520d7c41587e905ae2b140a18141037a146c03580e31482080c43c40f3818a1ad427e80090a3e12ec05d835914f9031e0b08019006a13f400a80c701fa0ddc0f680090a3e12ec2a2888111063f547ec94331452136c3a48d91043203cc52041ed818e295c1368a6a81fb005401a801902c2031c27e80090a3e12ec2a2888111163f543e1943301fa29ac5148a57148209cc0e59305158503f61c2826d10122f02063ccdb001213f428f84bb0a8a22047ea943311063f640a680fd073e084c5148a7d06b2031c56283030516290434b87d50835031e9c28759018e2b0a07ec00909fa147c25d854511161f0c53e83cd101103161c18a8c81170a141d0814f060608541ba90a104b5006607e803509fa006420784bb091e32cc375808b19b6112c5239135059d022e27e84bb1966220c3f6848f0dd606eca07808b148e188c4ff408b89fa12ec65988830fda123c37083a1011609b431180c5036227da045c4fd097632cc44187ed091e1b841d589f9062a3f3c82780e30dae28ac16181b103da07ac942808b0e75097636883cb23f5048e3da851c80e31e5c929401981fa00d41c484fd002a00640388009097606ec2478cb31f8e1bac440864111b644c412e8123143108be0d4903e81db3bd4249407180321d2407e803509fa005400481bb226208bc0a68d7107a603b403843d389fa0f4c22784730f9d0f4e2398b18845f13f400484bb1966220c3f684730232038c2da89f68033148401a84fd002a08bc00c80090976123c3758a8b0b562a221dcc35f100a07f200cc035045e03f427e8015001223340a6801915820eb4227860a803312ec65988831fb2123c37081bb0712148400c4269a54e0722117c0fd006a0e2429084fd002a002425d848f19661bac4418fd9045e2a2c1af93fd0eb202ec35b85fd060a1b7c88a423d9fb20d7c9fe875901761adc2fe83050dbe504456a422f801213f425d81bb047a0a1427e8cb311063f6424786e10712148400c8a27147e03b418a86d51fd21d342ed4019850a0dd41af93fd0eb202ec35b85fd060a006469382bf19da08bc6c88a10847b13f465988830712148414287ed06ea08f45068a3f062a3f3c0d4925e847b3f641af93fd0eb202ec35b85fd060a349ca0889f680330dd41af93fd0eb202ec35b85fd060a461400c823d0e2a0d0c1e980671ebd031e2fe80c681fb00d41c483ab09fa005429f80fd04d2002425d848f1f8e1bac3208a6d0772176453c844f1b2629649c78a2e87730e247e38641091e1b842908a4507e609b405d8a59060a219451742698712148427e830d06b202ec0bcc4bb001103f601a84fd002a002425d8cb311161f0c14f88831fb2123c37386e307121bbc47d835f00b21d5c301860d0ac500d601a80fd153504560d483211ae503f600a8035001212ec27e81bb01fa0ee4134811502f10f2e6c883150bea40c473f411586f21d2400a8c57001213f429f8a4914362a5c0a7844f04de150452e888111b621b453f8535085a08640c68115103a04620bcc3b901fa005401a80090976315c0bc4269877203f400a80350012315c1e5874909fa06ec25d8a4914362a5c537844f04de175466c8a5d14fe28041d2837f146614ec06693ed0de63e7c83d80df0b3a09a21e5c4bb02f3292454b8179153103ce142831301e6205466543b982c203f400a80350012315c27e84bb0a8a220c7ec8d110a71043e5248623140103f627e8015006a00240dd84bb18ae058408784fd14362a5c22785411102236c43680fc821f005400484fd037612ec50d847714de0f2c52e839318e21b843758a7f062a0a141d08f5f2412045408788150fae0ee223bc4fd0376286c13dc5d501fb0ef453f40c784260e841bd814d1ffe08e4676809d01fa0d5413080c704f5))) (q (ReplayFast.packedGroup 6 0x3f1a0b0c1bb0032287a038c1611a2201c2111c86d02060aca0b0c48700e234440b0821980322ac20b0c16100e2006400a82230452002425d8095091e220c37186e70dd63f6410c8cdb1879086624786e107123f1c148852100320d7c9fe93cd01761adc2c685ef060a07244d6856283930ddc1d5814d07420a140e4815f230a4c4c15f8815056e0864a0d42298446006400a8229097606ec24786eb19b62d02114c3890a42319c5ac835f0526336c61c4223871219bc00c80150446103c25d8095091e3f1c441888b0dc61b9c3758fd90f860a7c613899f181e0d7c9fe93cd075e16342f785df09c64d1c4508be504da184a111c0090376025459c888b03cf1f0c14f416180320584629807102f61e940388371002a006463484bb16be231c06883192642300a0b0c0710032005400481bb143e05ec5484071803201c403ec501140901c612d8019002a01f40388b03161212ec04a8389091e222c37587c315ee20243cb8af522620582038c0150032096c03e835d03ce12ec04a888311161fb43e18fcf1a56458c0718071185230fc36e87a106262e9a038cdd7091e1b8403883050bbe1b3c3cb856a83cf31a41c4855100e2308a03ec34b00fa2c0c584822b160e147c25d80950712123c02c888301761bac2fe8fd9061a2bdc3ab8ad915ea1adc9a3892115da09b4571407d8696089403e80951106222c3f68fd90f86509c695916303ce31b45af8c29187e4f3413b822917b5079e1a5809511161f0c8b188830fda34ac7ec84bb0a3e0e242478fc70dc61b9c11181e704fa30f411e83c484fb3f641c48fc7044609dc13e8bd9174a09b49a38c0084fb0e247e3805904d21d5c2f789830acd09de36b815e83cf08945ae81e704d22c8a111c99f184e01643ab85ef0acd01f64ea8c6918ce14841c481df00fa30e4185864f0e024c0c04c883f0b1a17bc46d906f0dca1ba42b1407d83be308c36b822516b2057c5ea84ef11b641bc3708269096e12fc111807c84d332cc02c88830fda33da12dc01904b61404a05935515f9096e8f9801904b60b2c54841238e8e0e4c980883b0dc61b9c091425b881e025444182558fda006413c4243856e0864011423b878e2bf2119c31504a908ae58481bb159d085e07492d683db040c0808b3c83cb148c128416186f21b445d78315050a188430a8e290f7a15aa0afc375029e0e8418a8285230a4c4c15f90a10daa0adc3de826880f3040c43f40298dae35da00cc4fd002a079400a80190052057c0b0807909fa14fc0f682d50ae2002428f84bb012a2204441882b10d23f6410b8243085a1f6433590191b5603ec37087190e360a34251844f1f5211ac1ee83c109f20c2c16e4217803200a40b0801500f208561d5928483db005400c802902be058403c84fd03da147c04a888111063f547ec9433042a4b843c1822b203241349ae421589fa133422782ef088a36ac10b41ed83da1d443c19019042907b60f6864f0466152c6d583b90a462d0a119c26d04e22f72115c809097107b6637827317bd01e66fb878b09fa3fec03c8db1209a0e040f284fd03da025464188831fb2085c327823283db07b43278bc504da2fb210bcb2904da0a3a10ac4dd101207b49708bb904da2f9a0f6cbdf04da301a0b0c4fd002a05840f2c84510be02540044161802a0064014815f02c237dc16a8e1d0012147c0f28a691bee002416a851f030e07961de83b88147028c04e88150579061e1388ac0812b147c04a41618bf600a20afc8cd0051043e36b8598815f0e14404406d8206105a014c0290032005403680af001212ec08792e109fa002428f815e821f13f428f84bb0a8a220c3f6810e82870a1407b8dbb25b60c4c22940af80da00a400c80af253605ec00c840f0976147c95684fd0a8a220c7ec87ed03a2113c27589f903ca2952057c01900da00a4207929b015d031e0818101143102be27e84bb0a3e15144418fd927ce00641b692ad09fa12ec28f854511063f644408fd519060c9c01e828d018e1d640c38311147e0e74115932080db00a400c801500da02bc0a1800905aa13f428f84bb02bf15144418fd90a71050e014806d22e202be0bd8019002a002445a84fd0a3e12ec2a288831fb24f9c95690d3018d01b6014801909fa005400480af0a3e12ec2a288830fda3f642f891e10c46050c5064029803213f400a802900da057c0b0800914fe147c25d94590a8a286c4418fd903da2a5c16a8a990c0e1d4c35b80f70b3228ca0f6c4fd097629fca2c8df714350586014806d2806057e00c801502c205ec27e80090976147c2a288811faa057c9ce803b063a4a320b0c0192536005400c92ad09fa002425d851f0a8a220c7ec83750a7e1e3c3198a3f147a23444fb406d8052006427e801500da02bc004851f09761514440888310563f6453f8a6f28b2286c0b0838b1c3a29720b0c10304fa1b8416a8bcf15321e2c9c28a96815f0024500842f14dd02363c193dc80db00a400c806d081e0584057817b097613f499b808d09fa147c25d854511063f640c38a17270a289a0c3c4bb0a3e13f46419459064e20145454161803238748f9406d8052006400a806d001213f40bd84bb0a3e15144408fd5273a057e0689357142101b600a8019001201b40a1d1f30a7a0922036c4fd0976147c2a288831fb21fb4956806d24864d5c4fb406d94f6) (q (ReplayFast.packedGroup 6 0x14fc0559349079a00645348a7b158a1bd400484bb19b650b47e3826d0c8228fc22b8a54843b00340a7821d158229e43a48a890032145c4c08ac300fa09561728008843b09545458019043a37dc562421d8616053c290807d0012107c29b90632606190422e840909ee087212ec93d2509096e0a782de84ab00641d5853f0155050e22e825c8157204c0c6400d801a02ac53384ff14f21bd4004809511063f64943825b27f902ae006835f09fe4d240558a6b079a296447a86f50012025425d888300b231c47e38fd90dce1b8c2f7856727f902ae0069349003213fc1c280ab14fa09b4522841f0c5612ec7e38a2f0c82179c97b40ab870a4d2400c84ff07561bd400480950976220c7ec826d27fa1adc0af905914ae179c055400d801a2a2400683ab01e6107c942400d84aa00340a18a5a81571174055414389fe09f404a88831fb209b40a193fd1462291c2fe878484fb107c1368a4684f30efc5f442559bee0952079c51f07060d7c27f830b01e5095612a838306be13fc185864f1a8e1c0441f88450bfa163446d885f14d614842b0930320de151c25f86410b6217bc35284490d361afc2f288b3131e138a12ac00d070613fc00c830b0c9e10546a38701107e211446d885f04aa13fc327884510be02540048841003209e45078511046109e627f864f108a217c04a8269a2d6002212ec53708121f5c21f42558b1a13fc290877320de151c35286bf116e22941368466801b29b412a830b14b213fc1af932b107e236c422885f012a002400a8415083e0e0c6a387010b1a09b45e089790a421dcc006906e84ab37dc53c424d8fda4cc211ed0530792254211dce6f1f4a0f94731422f80860f3a115c00f0c7508a69d2918c8443147445c86bc8283237c3fc824c80f31b8403c40a381d2050405180ba841f11c411340a381461f9a103c10121b906b60a2835b01d206b20e0c41105c106b6282809728821fbc41487c1060e0a0411082a0832b178c0d6820681cf0dac3a2828101ce1ae414e86bb10320b5c10781c08327064c0ca8834844b1e2c8ff4069841601a210cc39f03960c6c3de9392842f142424941a386d6068a0a5c1a91fe620840a58df484070d6ca1f41e58f1a488a0e4c6ff03734c440b0c0fb054904661ba822e822f17842464111861202ee10b8d2a803301c405d801925c20442051c4d90f89006600c8aaf0032028c00a8009021e2a0c27f809511161f0c3278a908223500c087c071017604161ce80ed8f1e097a05dc0710a7e02ec07682d5116a062a076c015001212ec28f80a3003203b40828c0f184e305c27f835f023104160048a8315221994422885f021d03b605d817b002a002425d80a300e2006409080fd01da1e3c78d8a8306123c2c391842a8177028c0388019002a02ec08881050012045c3708783179d04160888071017614f4082411180320054004940b02c102ee08880ba822f12ec28f8117181e2bd460b850106ba04661a88870822f10bc57b8afd020619949248876822314fc68040fd820604045a040ed981e2ce46628c268177028c00c8015281602ec25d809511061fb40889459022d02ee6338c3916062d640f28c22814702ec66d80bb00e2046416a80fd023202ec0388019002a0024087888311163f643e180ed01462abc0a1c4ff2799028e9a481430bfa00f429e814d06f61c9c7ff828b0145050e0a18c2504e22f920a1c809070a2982076d349021e220c7ec8c51077a03b208cc0fd22e1043e2438094820b092403840fd9d4201c2076cc4f009a2f2205dd403040601c610c8071003200540048a8300fb12ec290838f0dd6088c26c8c7080e301c407e80bb0e9201f428d837f081e0414076808b04b903b603880bb01fa006403e840f020a0e840878a730976146c290829f06b20c34421884526061fa442f81b90c8231ec3678449195e218406684d301d9043e00c8a90820b00645488143003229cc2128a1e80fb043c07e80bb0e9201c400c8119029e0e84082801900fa058604a823d110504660b0811901c607242808acf0c5a2bf20e4c22b037602546de8b4a82c305842808acf15fa109457a4161845606ec5a5890b1671043e07e80bb0e9201c400c8015189a16dc5818389044a15445ac8c23029e0e84082c379050a364418a930f0dba17d415f8105206103f69aa80bb890e058400c8071002a002425d80951102220c46d8fd910da03f408780bb151230f41148c2c8177006404a888b0f86220c7ec888111b612ec05d8d9f03923144600848f053e1b845d281b1184d072600c80950976220c7ec888b0f8602ec0268229077a2f2205dc521189e31ac1c4835f091e02ec9fe829f0dc20c1435b81c91849043e07e817b02c103f600a801900e2058400480951102236c43688831fb21fb425d8255021e03f461682291875043e5838c6b18a234ac7e78273184e038c5ec810f174903f67ec87ed029e09a46cf804d04522bf411d8bf717920a146b88375000a03f2134cc4f160a0d2c0ef826927fa30945eb825b8d6e057a12ac015003201c400480951102236c43688831fb21fb412a8af7187a30ec4698849176e367c0488bc30bfa404c5f54255803201c400a816100122abc00c809511063f6444088db029e2ab46cf804d04aa0db41198ae3075a2bb211ec7ed04f105862438161081d08a61c493cd0cea) (ReplayFast.packedGroup 6 0x2bec0268a888173201c3ef8266807702e429f818b01e20a4400f8019017214fc01d83b5007606740948184801714fc00540f181e2090a12ec4bb0287097400440f181e20a441fb801e81e3006429f80b903160a1c0788143057a002425d82cb158213fca2c8cdb15110b2e07882bd001212ec1438291003e0b2c27f81bb012a51644418fd9009a336c8698bc6859703c415e800909760a1c0a18cdb077e0b042a488811faa1b2454542c188a22a9215ed16b01e10a1e05c8a2501e2050c05c828709fe45ac004809511063f640268a12850f02e451341438032050c121c0b922e103c605c91f281bb4c9c44140b980320a4400f853f01720efc00083c9112102e6204814f024614ec21680cd0dae0e940c6836d063e0edc078824301ba02e4160800121d503c614380f084870db41d2814f050a1edc3d682bf2626090a156c1cf0bba081214bcfad1e2e12647c9429387c63e52094c21308d102e629d80b8819f04a406742799e2612747c541a7881611fa06ec34901b906761b6858681ab15cc2b7870e8067338c729401f852612ec00f8037001a03540198397034e19f2019c4bb02020e4406884d9190e1b8463f87fd11c6140427f8019028610ac01982cf15f601f458540d58032007c006803705260c7c1b684950a7e035414282790f4a4d7c14b81850a323d542ba92f9033a1f243dc42799d420a1400c8143063e12ec1b684950cfa336c0ce82790dc202541569301068e220a06ac019003e003401b829302860c7c25d836d092a14fc090810505960af43d28297059e0b4c5658b2101aa2d22169c4ff012a217c4418745071601f40818b2b15a63574105836919a609fc19a42cf8f4a0c7c9634297852e0d0c9df8184857b0b2c27f809511063f6425d836d057a01140268b2b1b0e0bb456942cb968e01f45b242bd968a01f45b141a781c60e4428f849501a2040426c81a7190e0c143708f5f2846413a149c009001a0a4c8f942b382460052156cb61008a2d92149c25d002909e627f850115a108c69aa8a68821b13fc02684511d6900de52c800d003e00dc118810f021a0acc00484ff19060e0414b40378a7e00da134c1390266452a118c10f021a0b4c1b68b3309fe08c459a8521055a45ac598807d19b62cb2118c36d073a4dd4587410d821e050c15e8a1504d20a4c25f84bb063e043c0a1826905960db40048a6b046209e4086823313f508c625f86c90ff2144411883bf15d50a4e18f82cb09fe148c2a29459059e2fd414981bb083d0b3e4418881063e0db41cb828504660f5c57842cb8a4630246058aef072a0b2c2808c831102301c2a3845124622ff2134c10f05660b3c25d8268859f13fca2c852309fe15144408fd514d60e5463893110dc203ec6a28a5a85973f543648bf3072e378a156cac90a220ab42a283bf09690ab6290888111063f541198231055a01f459642bd8a7e0af40c2429389fe148ca2c854505262ec45f8907911050af615e84ff021e285408f800909760254a2c88831fb23a845f8804d1b0e2ec215ec10f0567050c534429395922bbc6628ae684bb0534091402f805e18f200fd171001b007c0068a5880230dbc9af400d801a097400f829300e2050c1b68a6b14ce29a427f82b3148600440bd800913f6025403e88830466296a159c14314d213fc026836911ae1f0442f817b13f6055c04a80e3015702ac004429385c6003212ec01f001a0b2c52c400d803e003452e402583a6009200fc01f043b0cc400c417982f629ba00fc01f077e01c200fc01f02f229c425f855b0a92220446d8a7d1b3e29e2094c129026a04bc76b4179829e0a4c03840cf9caa39840958e4c803f007c17180ce81af0c7c3c783b6819f007c29f818d043a37dc942401f803e003406b80cf0032050e28b83b281af006406782d304b9033e06b801902f2500c7aa80cf0286002403e82b3097600641c984ff1f8e19047aa814f077e000429d881f256d033e06b8179280609a41c984bb15322a5c27f80ce8567336c617417981ae2a6a0a1c67b0285035e0bd8179001212ec06b839b052e50b413bc393019e282a0bcc2b70031035e0bd8a0e8137048c00440839416283402689f8803f01c400682b3056e035c041801f0dba12cc9aa8bcc8107140415b8179001232ac44187ed1fb209dc561851f0a7610540a2814f158a1d141b588d325221d6401685ff077e0004187846d1db2020c20387d1013509de562804d1585035e06b83930a0209dc36e84b3001212ec7e3864526aa2f2a13bc3930a421d1c2808145001205e47e393010a8a191c32486450dc61bac4418fd904ee0dac02c875707f2159a13bcbe104ee311206bc3930a020af492980d71f8e19143cd8a9681af14ec0a78749061e11d406b845922dd0af61c98501001205e47e380d50c8a2b0215bc14f02470b941df800081ab0e4c3a3820b06ce14040a28cab1f8e4c0402c88811106222c32386eb0c1e20d43f683f9024603540ab42b3829e0a4e29d843d051f15341e4880284fb12fc2fb40f18dae11d407886cd115d08766c38018822b2b944368ae081e71b5c08a400d801a0064079821d14b224f41398a42843b09c400640f3801a087427f827114b209cc521841f01e6025452d8883113e057a10ec00d04e229a2055c6d725cd003600683ab043a02ac5608a7901164a12055c0190756))))) (q (q (q (ReplayFast.packedGroup 6 0x27e1b18501021e10bc074800901ba4f3c5b24083808a02e41b280a1014e016404f84ff0a4215144418fd9001a002c087853f0106051c038409f8bfa0034005853f013e006205cc0a10149029e006810f141d027e676809e814b003450640a1a6aa011204fc185012b053c1cf821306de404c1aa80a701420a2c3ea88dd00450196280804b913a1512022c00d280501068f9800d821e01c4005804121960254006803b008a291420f806500950116006803b14f209cc0224095801a00ec03ec10f14f901961de8040809701f453640458082003401d81788083010427f800d0076043c038814d14fa285c0dd809a808314fc9e9800d007629bc9aa8a7a801b002c0878071008a432c0878071029a048c006830d0012147c25d804107120a7c1a6884510be012c1218ac08097043c038800b0b9e01162fd800c8083043c0208ac3001a043c0cb8ac48083010401a810f00e2173c00540418c5a0036005810f00e2019400680950096010402285d50489025602281b300c9012e025804109fe002c032810f00e206ec006c0090cba0032032c10f00e209740228041021e01c4005804b06ca01642fe824702f613fc3a88521021e01c40a68123077e00240dd8a13021a2872025c04502f601149aa8a27008a01040878071029a002c09180090baa2a2c90c8a3e808b0114005810f009601c2022c0450976050a022c04506ca010402c853f152e1824524841f04f6062a022c10f00e20114005804ba19645c2022c04522e2043c0388a9900120dfc12d40458082175453f810f00e2002c0258a9906fe0aac2bf907b0c361ef40228a3280970104087807114362a5c3fb8451077e2a3a020c04100ca0dc402584ff021e01c40bd8a29077e00845538637151901060208065009613fc0878071029a2a3404d810f0976516425840418096043c038814d1586026c27f810f00e2002c04a804111060d1452b4065821e2a6a025c10f09422a6a020c39f06f60534109855f1c2a02a411b859f000a010440580b8808b0c6c179809f243900de109839f0abe1944109839f0abe402c0ec82b90f8e08e200fd25114fd0036299843c8017002c022810f00e2007c006814f006e27ea022c00b021e01c40bd80450a42007c006814f14ba0f34186829f108a217c1598009097631ec1a68449009629a2022c01f021e29aa00fc10f00e2002c0a7809b0016043c038806502f650b4022845d003e0e4c25d82f91f8d0196a01810f00e2002c0a7809b021e01c400580450902365403284ff05ee2a62032c00b0a7601140878071029e003400f848109760a3c8bc8d950a321174204809511161f0c14f8a4915320efc1b08059000217f415e80a5086101160878071003e002c006814f008a05ec04d942d085e12ec13b4045821e01c400f8393001600340a780450a0210bc92185510fd6236c6cf812318a901160228a0104e2282a022c10f00e2002c0a7809b250a002c006801f021e01c402284ff077a01940ce404589760254022888b03ce2a5a032c10f0a7e084200fc00b001a007c087806500e1007e005817b003e043c0388d9527ed007e00f810f00e2002c006814f02462a6c5618009032f0874068c27314ad007e00f810f00e2002c0068065829e283c01bc42f0135007e00f817b0015007e005800d006e50b400f4037821e01c4005814f158a2a6c04d800b001a02bc422885f021e01c463d84490095007e0878a0f06662a6a005c00b142a007c8f94035821e28a200fc14d021e01c404d800b021e28a400f8a17287200d403e84bb143200dc51382d30366286a01bc10f00e2204c01a400ba3e6002c01b814d021e019404d807080cb043c53482dd14d500de0a680370076002c01a822700ca4944068842509fe2a640d98a8a80cb043c1028ac4806f0acc004400b8032002c01ac037006a00ec50b4035821e00dc5128a151452019450f8035144e13fc6c98451077e287201ac037021e50e45128a15145234dc47287c3006a4d5450d4037807600da0a1c143003100de00c819714ce081c004810f14d600dc0919231029a297c4fd845107a9081e01b820709fe10941188a5c840f043c0dd8a6a832f00642918391032e081c53c8d370c8a238c86e87fd10be05ac05a81010012100c13e8a70840f006429f82070aba026a103c19704de081c16ec4ff0375081e1038ac084df081c2129355152d081e3228206832f043c5618197158a081420f826f14ad0b069fd8a1a8487006463d83bf0581087627f851f06b2006418684bb012a3854054834d1106038c19788271fb20a843ac819f2741043e10e9171021e1e3c1ce83c900a501b6370806c81cf0e2c0734227942e29ec102c4ff01a1051e86581848037053c2888051003611c4263877b102e089a08bc147048502ce32d93490602092c2f0853d210602cc3268bcf0b860c8c21492c3040a020408b832d0e821d0c2d187b2822f1a74350864d022d0b56081811085a70c341c2834c84471494111404b8a76012a15ec53b057908662b98218803f0a4400f42cf898a2352165c37d0c5d012e155804a857b053c40f40e58f1e0392143ca7b14f219c4538410d944a0434513426781c6452a06ec52301ba1512121c281259236320ceca9901e22a2a0ccc199156104a678a8fab09323e42078c86d0fe61992026cfd9009a2a2c4248a88809b) (ReplayFast.packedGroup 6 0x5fc54b830b02ce0474561853102061bac254817d035629e45058aa3097a028a0b3ca8914a603740288a2502fe2a5c556817d1416021456080dd0f320474561838f0e8e02145609253035a29e208ec0dd010a2b042868051144a14c41248787055e12bc94240bb89a20372051c0a309ae02ea042c051144a03740d78085108204741268a78823b02144208fd90ea203740b3828d155a04742e58a0a835f05f45054167810a21047ec87ed023a282c9488eb701c61adc2cc8a3c823b0144512817d01b902160428a9701ba0474561807f03f904760428a9706be0e241d7858f010a2a5c1af8389075e0c140288a2501ba202453c8a3d02fa1bd450580090a4a0474370877111be236c0d9411d850a0e8482781b103a64a1401286d500e1021602881bb144901460288167001202142128a96810b059c004852700a2037408e8ac305321b84042807f151104760b38009023a2b040288395035e171c50541af830203720b3c0dd02ce2a5c10281af151203fc1c68167152e0474560805101ba141c074887f22961b842948299158506be0b38a9701ba1e9c0b38a9701ba0474560805109961bfc18c81810e7a0ac4505416781ba14ac028838702ce2a24404883f08e2130c67a807f1585059e028811d15820c3407f828106ca1d1406e812522c62b0c41f81e5049e299a08ed35502c6187406e405194f206d454481db01ba0144561878d099638d442786f7147a0c840b381ae80a303742548ac100a2047454b41db81ba12a45608051152e0d7c0048527036a1064544405183c2076c56183950a520c7c06e87a703ce0144102c1811415014606e84a91582452c07186d709a20b0c39e8743006616941fe85bf00a1079e07f810115121a5400441e181f6058c0ed8ac3072a14a406e84a91582078409081810cfa099c50541e183b62b0c1ca852901ba12a456081811416452c07186d71fb506d60f08ac301ba12a456081b519b6282a0f0c07f01b9076e06e8795073a0db451e831d076d06ee0bf80dc82cf1cf42ca8166836b0374043800924a22a2418a8d430ff23f540d9d0ad09de294a012c313050a0e840a7837502be428436a86c50f7a00946ed41af86421d02001c1450c0e000a0d5c4d508ca248a0d1c26909a23c6a03ec07d014a12a452a407d80fa27e40d1817d0149068e509800924a20eac9428a2b094a291a03eca53075601f40d18a13250a129451541a386be15a40d18b21020250cc86e87f90cea51820d1c35f034501f61af807d0012291c0d1c86d03b6239203eca5300fa0eac0048525235a1b8494281b1145501f618a828511be1fb47ec823325223adc19d827101c61adc1618a43145606bc9dd807d0369067647c81c28107132422f808280171e6c0054197a1d222c2072c4d101c900ce0cb8033027604e472241979c9e3c1409b8ed083270c5c591860916b9061e2bb8b5a82f3370c708813b194d05ae0b58175a6aa00320b5c16b255a05ac0bd80b7021a029c28a830901fe0d94140838d012a4c4463c87f90ff60024413882f05ae06f40ba80e3257a1adc151819f013e0c8c0f04175850203fc18493110ff2209c96282a100d6067c69e809e82d705ec05b810d014e058404a85af0baa1b840b4c77f001105863c7800a82a3043405385d50129051e06e800d0c0e02e2016c607036d000e1b588d1036e2224467802d1faa064c0b4800302d5050e3218d7e827f001c34588408017002c1ab41158016310a088c00b07b5043e005891a821b002c54340f98016299206ec00b157503060058a948173002c55540b78016288a053c00b14ed02960058a508143002c504409f801628ea04ac00b157d021e1ca85290d16237c3fc8cd702d21b840b040838a520b4203ec0c110290126024938f010601f420d837b010d0126024839f06f6084c0a6855f271e072c18d877d100d012620d8049010f0dbc0668182810719749c740498836021c1098083285200de2fe8625009200da041d38f0836072c1098087084e4e348669373106606ac76d8593040101f610993a71ffd01c63a6874f091901663c6805900c90066286801880cb0e9c0ba40598ba2485a028c1f90bd9013602885a880971454167404580162a54528826d14c901060058aa08077061c53440358a5a13ea00cc799016d003655e800b8076002c087800d00e2432c020401599da0252006c00d0096148402280190ea200540878071006a29141df82868097005403e4035883e12ec05c4019802a028453d400d801a27f400ac04b002a028401a8019009a148425d841f0012140492187ed0fea220c46c8547176e11242fe84e70565013625f83bf1549012e00a8019001a12fc1df8a02806b005400c810f097e0efc5534015802a148403280150a42028400680a509fe0d942a288831fb21d5c35b80350012006428892bd008603e40a88122806b02840258015014a13fc1b285210a8a220c44088db00b2002c022800d021e21b403881bb159600d408a90cb009900d60a784950bfa002c1cc821306de33b409f8354802b0284025800d014e1404041842f0012005423884c70a22068c44185450a46006c01a40838a02002c0878c470222516407d842d16c9012e04185010096028404185010016027c2178009002a11c42638511249e068ca1b80348173002c20f836f050632aa025c5210095)) (q (ReplayFast.packedGroup 6 0x11c48a64057809e0604547404f80ae403402084d10082013c26f8aa280af010402b804f809e2a9a02bc7170165013e04280890082292c09f8a1d009e2a7402b805b140504fe0448a4b010a01040c28a0307f62a7449a826d14bd016e0208a1d0ed604fc538805b092a058a042c0851549051e1898158827f0d640508040811302140208aa506be02240ef8a03034e02861c48809107e236c1868529084a335c05083d8811329c40a5805100820eac0448147030a1bd45018085154a010409f8a80811329c402080090a4a05d450e8089010a2a940008909002a2a040128a3482eb1dac02d8040829728d40ba818d1406052c020900d126a28720a5c1a9035a1fac41f88cf04e642645528a4b060a234c9488eb701220a740a541ad808e01020d4c04104e61564525418d831a05d20d3c17d1439063600080410a5a1c1c7f14175810a05d20c2c17d008105d63378389154a2a741af8d7b11b240347fe87c300920ebc1858a808297052c5384085810a010200ac30b07120d7c0e38099082606ac00a930282c701042878377029a0004004852b01ee130c238832a814303ec37082a50011013e1c48175009d02168bf81531ff9016e0b18aa7072a002463f81010ffa238c0c6830506162a040c280a121ba335c32086e1010a28d43d185e700b6154c3a0418d872a31fc7ea883f11ee061655284a914e105d618291e104da080c4678a81266a297a0b8c4e128bd05ae2898a1e82a71d4433781890f2e14342d3414789961b62088cead1e023c1c0888f02816715941b98a5e81432874004800106be19bc66a8425060a3ff4806815314e1022e40883ce811305f4501406982d6002a017c285072e00ba005c18d0112002c0348185014202cc053808b012a0144086816f077603e4322831f25ea237c9aa90ad001902ce03481850112002c08680a1052206b499887eb1056006c00483b1012a022e9ab809e811301a40c2818d0736221c04f40158d4a17bc374856680170634034818501424afc18c846f012a01440cf800b001a022446f8d3701f208b405380e9036e17f400a814681131fb48569331014d002e0c2806908de022c0054069811201a4006937d031901a6044806900a202940c280a102e203e405992bf012a067c8408d3682e302240c280cd02e2190413281cb013d05c60c280a500d2014404480cd0142063495f8095033e212446788db0eda1b840b0d3ed013d02260348185011205c400d816102a200220b8c06901660292076c38107060e3c06080ed012902ce02880ab84e60302044c10d00d201440528185011202541d4827301da0302044c06900a202940c280a1011200340c6839b0f36097a044c60910920fec0db88cf0172038c46d886d015501a60c680a5016602540c2814f014205141cd87a501121b840ba83190352029c04f93470bce4dd469480f90e761d0419c833f001a0e4c034922905fa02e40e98171034e13d20d4c3190f4a0e6c1fb836d209e3d7c9ba81e282eb02240c280b3012a0434375816e81131e940c280b3012a067c050808901f20fdc05381af02ea04341c782810612027c191824d035106be9a3809e81131e940c2839b014a02cc04a874701420d9c0a2820b0726027c19185e71a52097c00680a700d2141c99880b90fd61fd414a88d9021a117404440b3830a06343c580b3013d06b6005800c8353237c41682d8833f14940b74189801a05d40ee805082e7404421c41078542041c09e416f8036002207ec1ad036206bc0d98e6481bb037407e8c38824701c470240358a16102401a40c38036062a026c01b009a030c220816f0aa619ca061c173009b006c026812301861f5c3dd847909864b32091c04d0a6e0704223404d8036048c284814f0099048e0218fda822b142475340d381a6045409981391dad04563138eee81a73e04772812d1e1501561bd93b68037006c0c6805505f6118202ac01b031a0304069800d0352029c0a7847102460154263924f0172051c3a581150a0607ba00dc0d302f602840d480a701d21e0408682810612006c08f8095071e02e40068507028a0d943a29291036e4c941fd87eb0bfa067c052883506de3f32069c18901a5074613880508353053c09181db03a2053c0bd809f01420db418e81a925720784048938d084e07942fe8889001a1d24165875f1a463a9a0f2c1a90472261433390c283c3052c314800c83b702e40e8817b0142029431187f511b20e6c8f0800d1a52027a027c35b009e0eba0e8d16b0319000e1b5811d0a521d1c00141bb82422cfc01941b59e061b0c72e41b383620f8473a41b1835a06bc1f583df1ccd06be1f783ed0525014e3c68052835b08ec7d283f107ce3e320cec8551eed059e24b84991e3d04762948fe481bb03f407f8b588177149c20c40a38952132c28684710339014606e8085158245fc08e8ac301ba01445128085158202ec0bf8a970712028c0b380090a4a1e64367900326a60ce40d681af0eea1b8439e831b147906be06e8051144a05fc54b8a530c8206bc1368a66835f03740428ac101461e649a9833b00a228941d091f9147906b606e8051144a0214560817d0f32294c46f87ed03a209b45568a3d14ce44fc30d8219063615ea0d5c38921f1059e0288a2501760b9a051c051144a02145608749029e059c12a8a8901ba014451280851582) (q (ReplayFast.packedGroup 6 0xd9404c8a1f001602b40508a90815b026450f800b015a00240c08087140902b604c8a1f0a520e540058101067a0604502409981322a0c056818b156102b6005817f015a2a440a9879927ba01441398a4c830f2a441868186815b002c0bf8a9101322a0c0be8a05155e077c5398a37028e29341398051268e500204cc00b02fa28140bf8a91121e026455880ad155e193c00a88410a4a1a2c00440ad815a061e0528a72815b002c0bf8a9101322ac40568aaf001617540518008815b0264558800b03be061a04cc3a90016064c0cd8a4d015a2abc00388410d160264004419b9bee09cc0284193801628140c9817d143d064e50280bb83262abc1af87bf017600220c9c00b12220e9c530818f801609b4526879d03a106369568df70b5902660c58a8307060c2c2838751038e1074003870101324aa45398a1f10821adc2fe809107521fb494880e3031a00f46b18a36831b110c005418b80fe002a0c4c78d0015061e0be8a04827303fc54184250012002c15480a1156104ce7bc81331cd604ec09a8f9909163b9a099cf7902663b9c095912f1e2104ce7bc813309163e62099c13902663b9c0bb8f10812f2abc506809714a905be02f816e830b1c44077821682f705348758411219d0206040804882eb4454519411f82fa002a04dc09b023d05c621090ea82df01d400784c31175059e7438e9d02663a5a0b2c4d10e85052e19d833704c610dc0a541639bd242320b0c4ab0e3200320adce7701723e5a032c78700c905662958efb08f5054618a86d7276502be0068557023a02bc06180c51f6d02be7358f931f3a154c0578f98814f102422d9267099219dc0c78c8a81030c6c20d80a703960bcc9bb80810bba18c20a5c3372305052668d826a827f14ac2659446825304a413c849b092e3c3209ec15b004104be3a18095257904b600480d71cf5047e5c5830916f9047673d8e7d018239aa08bc78d00c9043e06b8008821b1ccc645410782e211ea07ec84b01fa3dd424e8f7e81fb12640ce40f98e26002a07bc181001503b60bf800a811700e404540e58a12465a013c3ed004d035e25e8026818b0fa401340c387ce009a060c3e5004d02e61f18026816f0f8401340b587be009a059c3d1004d02be1f8802680af0e3408b404f80ae013a017c311005d02ae1c3914a814748bc05140a78afa0862052c4a90015010e02183cf0906171204fc0710d5d026e186830b16f502562cb822e80db37a431d401b803606d2034c4c30019015e0b38f19093a3ed2027cf0f1f2a126c7cd402980524ca2022c22b0a12083a020c193030d00ce284800a804301040108032808300cc33f812d0262391a00dc01b02765072018d425006204b409b8e5080633ba476981311c9100ae2268026804304ac099812f1c95006e73681331ca1003620280fd004d002e005802119b6006c00680088037006c2a18030801b043401080ed006200ac006800b00821b8402280c106be0c2c66a80b7075e2f3c6e388410f163f640288cdd0172361c052826d0cd603e2022c42b00610106005803100420ddc020839d01ad010600580210dae03dc6dd810d020603b4018802b001a0ddc0a680c103160d7c18583af075220fc41582db04fe4b541628321054e2142018c0950062002c010810d02f602dc8b59251001100c604a802b001a03041af8031021a106405b8041107e236c436816e808300ac00680c10c9e0432015c751031200ac05580a50042002c079809e806314a4018402b8016224c010c02103160104005802b003600241de81508057002c020837b00420304053819b0a7a003402280f9015e20fc420882b1fb200ac70a80b9270a0144910878b044a00245e7806d021900ae01080c1014e002c020837b075214f402280f9015e210c3f488411fb2209c41f819b001a1d2c19880b9270a01449108225049600242b980e31056008406083850e8a002c1bd821f014e0c341ac814d021e04342fc82810e3e040c1aa82a10d760b5c09e8209020e06fc015829502922002022ce1d0083008406080a7061a0d640228095009e002429281ab0dc2335405b81510082015c0b6816080af008406080a7061a0d64027800919aa02dc2168040809f008406140458042062c0228051014a008405540459936010601080448063067c05b402180160dc40349355001a008402880a7018a02540bd80b706ca00c407c9219013d00c6005814d0c8a047486e80b90202026a013c04f151e01040bf9355004e00c45384027804e015c5019331008234ac282845518b500c602087a700ae280c013803101c64a449298aa4806300c40204089863e0392018c5090f4e1b5c18f867d09a24af43a182c3037607e403d402780821fac7ea802700620222013c0b30fd63f54004811f004e2a048c68aa6804f01043d387d30dfe047c02080270fd63f540dc8c20804f1fac7ea8041004e02cc00480319b1a350c01840b3808202260bf8a1c80632a0403f8aa6804f01043d3803115020104044805714060d8c3fa88d90fde20a408f80b308721adc01380b502fe2d545a88d7b16ad02d602087ef1052015c50184390d6e009c8fe836306120a043f5882b1faa1f040a280ff071a463412782d7066a05945ff81bd041202d41cc8260816710d4020403180821bfc01840898e260102042d38d2735015e02b804080b7) (ReplayFast.packedGroup 6 0xd5412c8475011d001600580630a56026400284710062155c0b040318016018c2958099224e11c401b80310a1e0534395849f248e099203bd2070d8204ec34640378016018c0188099000a00dc0be80770e12198203bc00b0a56008432592c10aae11e40b04063801605f401b812101ee00240188099000a0dec0a6802100c601dc06792511a860e547ea883f14fe202453640cf80ee29f42128a9a80ef28645148a1b01e2285a031c00b022e480c393403180160264002803701ee0c9403b8e150062117c031409b8d0e026c9418e54813704dc0988ed68063002c70a837b28ae084c0be879f0bd6080411a8585013613a4018409b80161ca47ed80318012048401880c700a21a043418f1c80ef002c07b8037064a0264002837b042605f403b9173046e07dc00640778016117c00580f706f6084c0be9173046e325c7ff406f8aaa002a025c555019d001604c800b006e03dc002809b0d2e012c8df887500c70dec109879e8097002c07b8037000a026c34b830505360dec287806f038a17ac01181ff219e515c11a834f08ea21ec2498063102d0016005803702fa143c03b8697000a0374937805f01b201d402581c481bb1984002405d843615e2002c00b02fa00dc09080090426017403b8697013a0dec00281f503f615b481f86570152037476d885d01aa1ce4027800b0aae033206ec26504c61f7c1a091131de501761d39350800b002c03b8697006e027408291bf0a1e07143ef805d001205f409080fd0a5a0dec2f581ff000a05ec0c2945704ae0372082c00b001205f409080fd0a5a0dec287814d1bde099443a80d50cc619a432e8edb013e195c21981f9018e044203bc00b006e03dc1bd817d0a1e0c9403d91c1231e117c02e9169001203f406380770221037677980da819b04a434180508193130c00540bb8aa6002a04ed22f0015018e33485c8806f002c91780631c2a0124759800b06f6084ca2b8e15013a00dc11c402b8056007204cc4d1001500de1cf8213006e098c2ce8eda80c703d400580bb00c603240a68213073e0dec2af850f09a203bc06e81050212026411f80cd0c2e35fa084c00b01ee05f48b94105801602ec03184d109221d0a06ec85305761d0a066c00b09a20e7c37e82ff0e7a1d0424285bd027e0522064c00b029a084c1cf837b0abe012480480a91ffe187c31884d10f7a4fa2031c0bb029a084c1cf837b0abe037406680490836032403182ad077e4652066c00b01ba1e8c05d814d04260e7c1bd855f01ee05f4082933d090604fc872806304d616f406491730199041600584d106f6084c0a68cff073e157c178914906aa0f0c2bd40dd80161e8c05d814d04260e7c1bd855f01ee05f417f86fd019201248b98eb309060336005837b0a1e053411f854f2299032600580a90c62155c11e40bb80160c6c07b837b02fa45cc05540ad8a5a4532053c00b0aaa029a055c2131f723ffa053c00b001a11240574099a01619443128ffe8113017c06540879d023ec405c8fa0807f05f42648403019203340b680a7010e22c40cb803f0819021e23c847a805700ac028407f9f7a3e8c0608fc280cb0e3c3b74045a6aa03e4028801d0a0a002c022807f010e0e54032808914f603a4a2494550fd600247ea81c881131e9c3e9408780164d540bf808701c603a433e8a1680ff011418c800b00fe4d5407c80510f4e00742828ac506d6181c04480092766054435b85d714f9022600e80f900a24d54005804500fe2b14303817f14520c6426887a70a0a055429381010112174c53583911136452c1668a7c811302c42b881991d3a16cc06b404580164d540bf80f900a2011400e850514322a2c0328a8d0f7e02240048a6d1136434c52d4065872a000a022c00b0e26002c26893550a12014407680650f4e0074022836d063e1b5c0b2873d0b7e026427483f5025d026600582c90e1e0a2415f84ed207501160228a1701d2021a022c00b09a21424164850502aa0e3407f8099000629f4a2a817310fe002435b86e1257a01141524099958a08a453d4087805a289a032c01d0a0a041403287bf0012002c3d3817f09a2285c16a817301ae1adc2c88a1080cb1efc004838d020a0074282945518fe1fe43f68623148a4d5c517401d810e2ac404c8a1f003a149c3df8008803b0194539800b003a2a440438ab1094e2abc14c879501ee281404c8a1f063e01fc3df82c715060374785838d0345021e0328a73014a2abc0558a83003a2a440058099143e03dc5029251010e0022055c06514e6007454880f7140a02640848a1e803b0194539801d014a2aba00ec099143e02ac29480ad140a243c00e80151505007605580ad140a026450f806514e60c5405d90ad003a050453040bb815a281404c8a1f015601945398315149a500499a84ee8157002c558807f15622a0c0568a05031a01440328a730132287c00580a50f7e2abc00482730a4e042c5268271083a02ac530830501c6406c02c40ad8132287c00580ad156201fc05d8a82815b019453980a5155e026450f835f024a336c5414065815a2abc9aa80ad155e054c0288099143e2a441ac818700ca2ac4294827107b204e453040658132287c54880ad155e061c005807f0f7e2a0c004818f27be29843708064815b026450f800b015a2ac403f87bf150600242938251140a064c0c08a90815b)))) (q (q (ReplayFast.packedGroup 6 0x1f74399872d0e42026400b80a70d5601a4028803d00b60074043800f004e396c74286050c0e18040c885b90d4a0882027c7dd0e66013c04c80ad001e029a027c7dd0e66026409685e30bba01c419187dd0e661cb413a80990152029c04a80ce80870e54041401981b2005e03f804f002e00e403d8075237e018400c81fb0102010c245806a8103013c01c85a101020f3a021c0431e923b9c7b38ec51f46024c7ce4043808602dc7638eeb1ed23ecc15a8093826e450a021cfc31d963db47b08ef1024e16ec7a54019802e036c00c804f007201d403091bf00fe005c02280bd00d6122400481030202010c7548ee71dbe02cc881404382563de47c480431ec901ae0278039237e005c08a4019809e00e400b806b019241dc24581330012035c00c829681030374027406b80d6013a03fc04f207601ae01c80dc802f02ec02780930072011403a801700c2019c064907720760f3c00480d7020616847dd8f991ed63d6c7ee807f101e40dc0d281271d3e459c777404f8132029c027804500d604c408e406b9cf63edc0628f98809f013c73d8067001d013e08780a900ee1c8488c4045809e3c5c033804f1e2e00dc0278f17008a01ac79080c11e2101ae67e804f1e2e02ec0278f17006e395478d80c31e21013e0278d5f1ac201ac78880b502523c6a035c09f0159013e06c804f1caa02e4788404f81b23c4405b8cfd1e41011605d8f1a808704dc7ee403f819a013a01ec7370219005647d85250ea209c452c811f13fa09cc00a8a4514da0204517403b813203ba018c0f511bd000e00e8a3f13ee28440018a40803302dc7db401381da0482007c06900d6003c03180190026021c09140138062018c00980990e5a00ea00cd355003100ee047803a803300c4031801300d6023c04c8019007705e401e40198bba0064031803100d207c4396876502964a12007c06b024a01a4035803b0ae2046c2f18055011e0264022831b001e010c04d400f80d215c408d9077007e003a022c0690ae2046c02a808f013200f6021864a807701a4028801d004e181c0228a99007a0bac09a80fd007504d60348051003a009c30381350079011603480f7008904d65628a7b003a01a454c8389107a2834002803a824b00740348051147e050c303802681930324092410584a6280206fc099020902ae08f89fc810f164c0a185ed0156037a022c051008a00743038a0c804f009c09c81350172030c0438fa6804f04e409a8f8f004e056c043c06f010d04d609c8e691ce202d409a815a827304e405d80591f42030c7dd409582e2025209cc0591d0104de4468126826b01bc740412988fa00d202dc05b01ae05a202dc05b19fa39e202dc05b026a025477640a7814e04a473580b51ce504a601380c31f25029e7d68e7b01723e6202ac059014e164c348805500c646f431a40a78ece029a092c0a9117503768df80dc80b73dfc3998fbe807f02a4019805a801700fc0054123a3de002a08bc16f0015022e045800a820f041c005410d821a002a072c0e5001502be057800a822b47b40054113827e002a050c0a10015044608a800a806b00d4005410b8b12002a084d17f0015020e041800a8147028c005405380a6002a082c9230015006600c800a81fb0dcc00540f58b96002a078c935001503be461800a81c3213400540dd90ea002a06dc4e900150366276800a81ab07140054047808e002a067cfdb001502b6645800a8157434400540a98a56002a04fc4cf0015023e296800a80e71e8c005406988c6002a033c45b0015018e3cc800a80bb1e9c00540598aae002a02ac54f0015012e287800a8063143400540238a16002a00fc01f15350016005850f029a05f4109837b01ee001401180590062463c02594571c2a015406d8063073e157c0ec828b02460d5427991a301c235bc033805d19d9019e00584d50001018e0059161064a04842b7813d099e0f3a02ec5930b361cfa025c0310536160a018c00b009603dc011800503ae0c94030806702fa134404780308097002c002806100ce03dc01181d7064a0dec0be94570096023a02cc00b0046001407b837b02fa143c02c945700aa01cc02e81d700ce0c94265808e80bb002c06d811308f245840ac85c10aa601a202cc00b000a016403381c280b303bc06d803180460dec07a80aa8047008c2b6800a8047002c00281cf0396143c0a680230062016402e870f01aa15f4296809e80bb002c1bd850f029a1d2c297939f0e4d0166005817d000a072c01881210046073c00c81cd01ee0dec02e80a901b6018c10d805922e60572047d1730041018e00585f306e6035431a405d801600140e7801906f6084c7ff859f0be6108c31a40318016008c00281cf00320dec10986f1006210ec02e8fff0b3e18c48d9405d8016001401181cf003200c421d86f106f602a402e800b09e214ac287814d229900c60e780710b3a33b2011c00b0062132c2958005039a1a5c14d802308f212aa01bc45f001500c600584d1006e00c40028063001600dc0188117000a073c00c81cb06f6143c0a681f303d61cfc120903f0cae166c054863500e217cc2a784fa80c7002c0be81cb0242073c1bd8213029a0654038803500421e7c248858a806f002c0188005039e00641bd850f029a07a481f8657015202b2018c0050396073434b837b0426053427884f304ae) (q (ReplayFast.packedGroup 5 0x296201ec0f900a2002c00e800319ba235c3e093310077047c018400380762a2c0c58ac50006283466d8a7b007e0d64050400381f200ec545818b158a0e24005801d00a2055441e827314f6295436b8285062a057c69380028077002c00e8383061600ec3b18a0d0a0a1c9441e8007012e29ec42086d70fda055c0718599147d00ee08f8a2701fe0b2401d8ac5061614a492883d900120d648b58a7a80771efc0c4811f007900d613989f8806303e4028800b003a283466e88d90f861d8c139916304e227dc4fc89ff009227ea011c9fd000a296200aca310232296a005c0230016019c01d400b877e002c1d58275000200542048111021d00561df800b0756000401a80f9011e002404c80ad00c6102400583ab0046014413a863f08da01041c482230062047c078804504e227ec5348a2d14b6071c0a38014808b03e410a800a806303e4047800b0756000402881830e0e09cc07c800b00fa00c2020c0f9011e002c1d5800100a201040c1870701a1010607c800b00a203c41388a6a8063002c1c48a13148a011c174400b8132002c056402f8d6e1b84017400b8022018c54c80311436002c02080091536040486e864101c100c600880f1023e280407c8041001200440058a9b00a2297401891ce808300440058a9b00820adc0218a1a8083004400080348017062c008800b153602640c480ac806b09d4172400b802209d4005800104aa0044005800114fe1dac00f8a1b029e00d423680d70445002e047801114fe019c0208a1b023e002c500800910da237c07a80df153101063b58043003e002201fc11f144d00a60a2802880730264022402f81321cf2014c0eb01cd00860108395070e2a6a010ca1b071228a2009c1050039004602e801101b20032008c05d0032023c02e810b006e026405680ed0066004407b801321fe11c409780e50dae4e52008c8eb00ba0264056808f00ba004401480690215004607680390132017407b80b1084e174c008802f23120214010402981da00e402e803f0022013c04c805d01ee00a403b403f81da00e404c805d01ee4d54004857100b6059c01f804080b705ac01f8008809f026402e80d28073013c04c805d0072058c325404f80ba03dc3e9806c8053023c085807b263210040144045801a1d0a01fc101008900f60908009018e011201cc05d01b1005e04c80cb020d003e07e9284801b0264007803d001a00e403a805f007e01cc00b403f8132003c01e800d007201d402f8017001e026401e800d009e002401c807500be1c7401f404f801e026401e800d007201d402f8089020d00f601e8059225e005a01ec099001e1124057400f809e) (ReplayFast.packedGroup 4 0x607c808f013200cc06a800d0022000400c800b003a0144001800f1532181c0aa802d1112060c07180e90026192c5378117004a01ea007c03301320044001800b013a028c0848009002602c474f80d501ad001e001809900222a6c0c587bf031229fc0048007002a003c025811f024207b406a800d01ae3c14184817501e629ba00ac08d000d003e0478011000603f452e8a9914021efc00481890316042c0078a6f0dae00541d48189006e014c2cb8038802b00440c1400f81f2000c53f838b06d61d14005801d0a0a01440078a1b03da0b04293805722961fe43fd820d1fb220bc01492ca801f01e45e7400781f20044007400381f201441d5800300c604240038273250a406452b400781f2002c001809d000e042400e8051071220f401a400781f2000c08480a500a209cc52240038756001c2d680310006001c07c80510016007466e88d90f86233c7ea835f0756458c13880150076062c010880904e6008c522403b81f20144005801d19ba23643e1835f22c6286405f8a6c802b336c8b58a1928660022003c0f900a2002c00e800319ba23643e18607007a00ec1398007111209c404886d7002a291c5158a430636505c88881d4802b057c00a403d807a02ac07c8051001600740018cdd11b21f0c139800704e229145368a2f0092))) (q (ReplayFast.packedGroup 3 0x280400080511fb20032002c0f9002209d4005800f00120004003876b000600740288a1b0042060c00f8c7f0202018c3fc85811fb2297429c83ad0009003e2388015001e00440038003002e010c4708a1b022601343708a7f0c82019200bc0f9001600740288011000600040318a990c0e005402a802702ee022a00ac0f90016000402c806f034200ac00b80c90035003e07c88e30ffa237c7ec80010022001c001800b003a014407d93111436047c500800d91a2018c54c400181f2002c00e80110006003c54c850300a2181c0198099000e035400c800d01f60004500811f14364c443fc87fd1fb2238c3a9802f19ad) (q (ReplayFast.packedGroup 1 0x1c001800b003a014413a8005023e280400688df239e21b452e8a7f00c62a64303802d111203a400983ad14dd003607c800b003a00440018005023e) (ReplayFast.packedGroup 0 0x1f2003c00480010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36285 : (runProg 6 (evenMask 217) (s36285,get4 s36285 0) p36285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h20 h24 h64 h72 h76 h80 h98 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1038 u88 88),(R (R Z4757 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,Z5557,Z1863,Z1863⟩,⟨Z2737,Z6630,Z2737,Z2737⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5980,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u24 Z2856 24),(R Z6877 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4002 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1411,Z5146,Z1411,Z1411⟩,⟨(R u45 Z2333 45),Z6156,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3037,(R Z7344 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u80 Z819 80),Z4330,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1553,(R Z5343 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2519 113),Z6388,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,(R Z7717 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1096 24),(R (R Z4778 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u98 Z1951 98),Z5616,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2771,Z6666,Z2771,Z2771⟩⟩,⟨⟨Z283,Z3810,Z283,Z283⟩,⟨Z1328,(R (R Z4863 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2212,Z6020,Z2212,Z2212⟩,⟨(R Z2892 u88 88),Z7029,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4033 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u124 Z1454 124),Z5210,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2385 45),Z6208,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3087 124),(R Z7387 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4435,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1591 93),(R Z5380 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6434,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3306,(R (R Z7790 u64 64) u99 99),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z4798 u8 8) u20 20) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5696,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2787,(R Z6712 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z340,Z3854,Z340,Z340⟩,⟨Z1356,(R (R Z4899 u8 8) u72 72),Z1356,Z1356⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6068 u99 99),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 Z2973 124),(R Z7106 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4167,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1489 93),Z5249,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u64 64),(R Z6258 u99 99),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3103 124),(R Z7532 u99 99),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z954,Z4531,Z954,Z954⟩,⟨(R u98 Z1751 98),Z5442,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2605 113),Z6528,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3337,Z7835,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),(R (R Z4817 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2062 103),Z5777,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2828,(R Z6838 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨Z1388,Z5090,Z1388,Z1388⟩,⟨(R u109 Z2314 109),(R Z6100 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z7240,Z2999,Z2999⟩⟩,⟨⟨Z722,(R Z4254 u20 20),Z722,Z722⟩,⟨(R u29 Z1505 29),Z5308,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),(R Z6292 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3205,(R Z7556 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z984,Z4619,Z984,Z984⟩,⟨Z1824,Z5504,Z1824,Z1824⟩,⟨(R u124 Z2665 124),(R Z6596 u99 99),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1042,(R (R Z4763 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5582,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2749,Z6638,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 (R u98 Z2176 98) 106),(R Z5996 u99 99),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z2869,(R Z6931 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z529,(R (R Z4009 u8 8) u72 72),Z529,Z529⟩,⟨(R u12 Z1416 12),Z5164,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6168 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3043,Z7351,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4363,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1557 29),(R Z5351 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),(R Z6400 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3294,(R Z7731 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1111 24),(R (R Z4783 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u98 Z1963 98),Z5624,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2775,Z6678,Z2775,Z2775⟩⟩,⟨⟨Z293,Z3817,Z293,Z293⟩,⟨Z1341,(R (R Z4870 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2234,(R Z6028 u64 64),Z2234,Z2234⟩,⟨(R u113 Z2921 113),(R Z7052 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4043 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1469 29),Z5220,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),Z6216,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3091 124),Z7494,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z920,Z4471,Z920,Z920⟩,⟨(R u93 Z1595 93),(R Z5406 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2576 49),(R Z6448 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3310,Z7799,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1154 24),(R (R Z4802 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2030,Z5711,Z2030,Z2030⟩,⟨Z2805,Z6756,Z2805,Z2805⟩⟩,⟨⟨(R u103 Z344 103),Z3861,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,Z5059,Z1360,Z1360⟩,⟨Z2273,Z6076,Z2273,Z2273⟩,⟨Z2979,(R Z7157 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4186,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),Z5257,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6268,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7538 u64 64) u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z962,Z4547,Z962,Z962⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5455,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R Z2626 u99 99),(R Z6572 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3352,(R Z7848 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3716,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1199 u88 88),(R (R Z4824 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2073,Z5806,Z2073,Z2073⟩,⟨(R u103 Z2832 103),(R Z6851 u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z3979 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1395,Z5104,Z1395,Z1395⟩,⟨(R u109 Z2318 109),Z6116,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3017,Z7265,Z3017,Z3017⟩⟩,⟨⟨(R Z747 u16 16),(R Z4266 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5314 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2502 49),Z6360,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3209,(R Z7611 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z1017,Z4690,Z1017,Z1017⟩,⟨Z1828,Z5522,Z1828,Z1828⟩,⟨Z2673,Z6604,Z2673,Z2673⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,(R (R (R Z4768 u8 8) u20 20) u72 72),Z1065,Z1065⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5592,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,(R Z6650 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨Z1307,(R (R Z4850 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6004,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z2877,Z6953,Z2877,Z2877⟩⟩,⟨⟨Z551,(R (R Z4014 u8 8) u72 72),Z551,Z551⟩,⟨Z1440,(R Z5195 u20 20),Z1440,Z1440⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6182,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u124 Z3079 124),(R (R Z7369 u64 64) u99 99),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4385,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5358 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),Z6418,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3298,(R Z7774 u99 99),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,(R (R (R Z4787 u8 8) u20 20) u72 72),Z1128,Z1128⟩,⟨Z1974,Z5663,Z1974,Z1974⟩,⟨Z2779,(R Z6688 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z297 u72 72),Z3830,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1347,(R (R Z4875 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2239 u99 99),Z6038,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2934 113),Z7082,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4123,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1475 29),Z5229,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2412 109),Z6228,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 Z3095 124),Z7498,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z926,Z4490,Z926,Z926⟩,⟨(R u80 Z1642 80),Z5419,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2586 49),Z6506,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3319,(R Z7811 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R Z4808 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2047,Z5723,Z2047,Z2047⟩,⟨Z2817,Z6771,Z2817,Z2817⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨Z1370,Z5071,Z1370,Z1370⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6084,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u124 Z2985 124),Z7177,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4206,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5268,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2478,Z6276,Z2478,Z2478⟩,⟨Z3158,Z7542,Z3158,Z3158⟩⟩,⟨⟨Z970,Z4575,Z970,Z970⟩,⟨Z1773,Z5467,Z1773,Z1773⟩,⟨(R Z2651 u20 20),(R Z6580 u99 99),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3372⟩⟩,⟨⟨⟨Z183,Z3724,Z183,Z183⟩,⟨(R u24 Z1210 24),(R (R Z4828 u8 8) u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5954,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2841,Z6858,Z2841,Z2841⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z3990 u8 8) u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1402,Z5114,Z1402,Z1402⟩,⟨(R u109 Z2322 109),(R Z6134 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3028 124),(R Z7282 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4290 u20 20),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1529 93),(R Z5323 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),Z6372,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u64 64),(R Z7626 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1024,Z4730,Z1024,Z1024⟩,⟨Z1838,Z5528,Z1838,Z1838⟩,⟨(R u113 Z2708 113),Z6612,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R (R Z4772 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,Z5604,Z1940,Z1940⟩,⟨Z2764,Z6658,Z2764,Z2764⟩⟩,⟨⟨(R Z268 u8 8),Z3794,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1321,(R (R Z4857 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨(R Z2888 u88 88),(R Z6991 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z557,(R (R Z4027 u8 8) u72 72),Z557,Z557⟩,⟨(R u124 Z1446 124),(R Z5204 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2364 109),(R Z6200 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3083 124),Z7377,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5363 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z6426,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u124 Z3302 124),(R (R Z7781 u64 64) u99 99),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3595,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1143 u88 88),(R (R (R Z4793 u8 8) u20 20) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2019 103),Z5674,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2783,(R Z6698 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3847,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1352,(R (R Z4893 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2247,Z6052,Z2247,Z2247⟩,⟨Z2953,Z7088,Z2953,Z2953⟩⟩,⟨⟨(R u12 Z581 12),Z4147,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1485 93),Z5238,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6240,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3099 124),Z7515,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z933,Z4510,Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5437,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),Z6516,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3327,Z7825,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3671,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,(R (R Z4813 u8 8) u72 72),Z1191,Z1191⟩,⟨(R u103 Z2057 103),Z5755,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2821 103),(R Z6805 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z5079 u20 20),Z1382,Z1382⟩,⟨(R u45 Z2298 45),Z6092,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2989 106),(R Z7206 u99 99),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z695 u16 16),Z4230,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),Z5279,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2482,Z6286,Z2482,Z2482⟩,⟨(R Z3182 u64 64),Z7546,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z980,Z4602,Z980,Z980⟩,⟨Z1789,Z5479,Z1789,Z1789⟩,⟨(R u124 Z2659 124),(R Z6588 u99 99),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3382⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3738,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R (R Z4834 u8 8) u72 72),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u109 Z2122 109),Z5966,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2847 24),Z6867,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z3995 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1407,Z5132,Z1407,Z1407⟩,⟨(R u109 Z2326 109),Z6146,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3032 124),Z7312,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z776,Z4317,Z776,Z776⟩,⟨(R u93 Z1533 93),(R Z5330 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z6380,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3258,(R (R Z7704 u64 64) u99 99),Z3258,Z3258⟩⟩,⟨⟨Z1031,(R (R Z4753 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u98 Z1858 98),Z5538,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2720 113),Z6620,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1039,(R (R Z4758 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1864,Z5558,Z1864,Z1864⟩,⟨Z2742,Z6632,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z201 1),Z3759,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1278,(R (R Z4840 u8 8) u72 72),Z1278,Z1278⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5986,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u24 Z2859 24),(R Z6880 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4003 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1412,Z5159,Z1412,Z1412⟩,⟨(R u45 Z2337 45),Z6160,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3038,Z7345,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4333,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),(R Z5347 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6392,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R u124 Z3291 124),Z7725,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3559,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1099 24),(R (R Z4779 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u98 Z1956 98),Z5619,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2772,Z6668,Z2772,Z2772⟩⟩,⟨⟨Z290,Z3811,Z290,Z290⟩,⟨Z1329,(R (R Z4864 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2214,Z6022,Z2214,Z2214⟩,⟨Z2893,(R Z7030 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4034 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u124 Z1457 124),Z5213,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2386 45),Z6210,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3088 124),Z7390,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4455,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5381 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z6436,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3307 124),(R (R Z7795 u64 64) u99 99),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3616,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1148,(R (R Z4799 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u103 Z2027 103),Z5701,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2789,(R Z6730 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u103 Z341 103),Z3855,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1357,(R (R Z4900 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u106 Z2269 106),Z6070,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z7127 u64 64),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4175,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1490 93),Z5252,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2457 u16 16),(R Z6260 u99 99),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 Z3104 124),(R Z7533 u99 99),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4534,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5445,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2612 113),(R Z6530 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3339,(R Z7841 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),(R (R Z4820 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2064 103),Z5778,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2829 103),(R Z6848 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1389,Z5093,Z1389,Z1389⟩,⟨(R u109 Z2315 109),Z6104,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3011,Z7241,Z3011,Z3011⟩⟩,⟨⟨Z724,(R Z4258 u20 20),Z724,Z724⟩,⟨(R u29 Z1506 29),Z5309,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),Z6350,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3206,Z7559,Z3206,Z3206⟩⟩,⟨⟨Z985,Z4679,Z985,Z985⟩,⟨Z1825,Z5510,Z1825,Z1825⟩,⟨(R u124 Z2669 124),(R (R Z6598 u64 64) u99 99),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1044 29),(R (R Z4764 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z5586,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,Z6640,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5998,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z2871,Z6946,Z2871,Z2871⟩⟩,⟨⟨Z531,(R (R Z4010 u8 8) u72 72),Z531,Z531⟩,⟨(R u12 Z1419 12),Z5192,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2357 109),Z6172,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3044,(R Z7352 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4374,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),(R Z5352 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z6408,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u124 Z3295 124),(R Z7769 u99 99),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z4784 u8 8) u20 20) u72 72),Z1114,Z1114⟩,⟨Z1966,Z5653,Z1966,Z1966⟩,⟨Z2776,Z6680,Z2776,Z2776⟩⟩,⟨⟨(R Z294 u72 72),Z3821,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1343,(R (R Z4871 u8 8) u72 72),Z1343,Z1343⟩,⟨(R Z2236 u99 99),Z6030,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2927 113),Z7054,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4046 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1471 29),Z5221,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),Z6218,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3092 124),Z7495,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z921,Z4475,Z921,Z921⟩,⟨Z1606,(R Z5407 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2577 49),(R Z6498 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3314,Z7801,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1155 24),(R (R Z4803 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2041,Z5716,Z2041,Z2041⟩,⟨(R Z2810 u39 39),Z6757,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z345 103),Z3866,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1364,Z5061,Z1364,Z1364⟩,⟨(R u124 Z2274 124),Z6078,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u106 Z2982 106),(R Z7162 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4187,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1494 93),Z5259,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6270,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7539,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z967,Z4551,Z967,Z967⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5460,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2628,(R Z6574 u99 99),Z2628,Z2628⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z1200,(R (R Z4825 u8 8) u72 72),Z1200,Z1200⟩,⟨(R Z2082 u72 72),Z5812,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2833 103),(R (R Z6855 u64 64) u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z476,(R (R Z3982 u8 8) u72 72),Z476,Z476⟩,⟨Z1396,Z5105,Z1396,Z1396⟩,⟨(R u109 Z2319 109),Z6118,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,(R Z7271 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z748 u16 16),(R Z4270 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5317 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2504 49),(R Z6366 u99 99),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3211,(R Z7617 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1018,Z4691,Z1018,Z1018⟩,⟨Z1835,Z5523,Z1835,Z1835⟩,⟨(R u124 Z2674 124),Z6606,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R (R Z4769 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z5597,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2757,(R Z6652 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z255,Z3771,Z255,Z255⟩,⟨Z1310,(R (R Z4853 u8 8) u72 72),Z1310,Z1310⟩,⟨(R u106 Z2185 106),Z6006,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2878,(R Z6958 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z554,(R (R Z4015 u8 8) u72 72),Z554,Z554⟩,⟨Z1441,(R Z5196 u20 20),Z1441,Z1441⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6184,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u124 Z3080 124),Z7370,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4415,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5359 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),Z6420,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3299,(R (R Z7775 u64 64) u99 99),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1139,Z1139⟩,⟨(R u103 Z2006 103),Z5666,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2780,Z6692,Z2780,Z2780⟩⟩,⟨⟨(R Z299 u72 72),Z3842,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1348,(R (R Z4889 u8 8) u72 72),Z1348,Z1348⟩,⟨(R Z2240 u99 99),Z6046,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u113 Z2939 113),Z7084,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z575 12),Z4131,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1476 29),Z5233,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6230 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3096 124),(R Z7500 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z927,Z4498,Z927,Z927⟩,⟨(R u80 Z1644 80),Z5425,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2587 49),Z6508,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3320,(R Z7816 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,(R (R Z4809 u8 8) u72 72),Z1186,Z1186⟩,⟨(R (R Z2053 u8 8) u39 39),Z5724,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2818,Z6772,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,Z5072,Z1376,Z1376⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6086,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7180,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4211,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5271,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2479 80),Z6278,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3179 u64 64),Z7543,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z971,Z4583,Z971,Z971⟩,⟨(R Z1786 u39 39),Z5469,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6582 u99 99),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3729,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1216 24),(R (R Z4829 u8 8) u72 72),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5956,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2843,(R Z6862 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z502,(R (R Z3991 u8 8) u72 72),Z502,Z502⟩,⟨Z1403,Z5116,Z1403,Z1403⟩,⟨(R u109 Z2323 109),(R Z6136 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3029 124),Z7285,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4306 u20 20),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1530 93),(R Z5326 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),Z6374,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u64 64),(R Z7629 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1025,Z4731,Z1025,Z1025⟩,⟨(R u98 Z1855 98),Z5530,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2713 113),Z6614,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R (R Z4773 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1945 u34 34),Z5606,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2768,Z6660,Z2768,Z2768⟩⟩,⟨⟨(R Z270 u8 8),Z3795,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1322,(R (R Z4858 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2199,Z6014,Z2199,Z2199⟩,⟨(R Z2889 u88 88),(R (R Z7008 u64 64) u99 99),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z558,(R (R Z4029 u8 8) u72 72),Z558,Z558⟩,⟨(R u124 Z1448 124),(R Z5207 u20 20),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2365 109),Z6202,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3084 124),(R Z7382 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4430,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5376 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z6428,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u124 Z3303 124),(R Z7785 u99 99),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z4794 u8 8) u20 20) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2023 103),Z5676,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2784,(R Z6700 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3849,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1353,(R (R Z4894 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u12 Z2249 12),Z6058,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2964,Z7089,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z585 12),Z4151,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1486 93),Z5243,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6242,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 Z3100 124),Z7516,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z934,Z4515,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z6518,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3328,(R Z7826 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1192,(R (R Z4814 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u103 Z2058 103),Z5759,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2822,(R Z6817 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z5082 u20 20),Z1383,Z1383⟩,⟨(R u45 Z2303 45),Z6094,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2990,Z7207,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z708 80),Z4231,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1502 29),Z5281,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6288,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3183,(R Z7551 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z981,Z4607,Z981,Z981⟩,⟨(R Z1791 u39 39),Z5480,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2662 124),(R Z6590 u99 99),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3739,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R Z4836 u8 8) u72 72),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u109 Z2128 109),Z5974,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u24 Z2850 24),(R Z6868 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z512,(R (R Z3997 u8 8) u72 72),Z512,Z512⟩,⟨Z1408,Z5136,Z1408,Z1408⟩,⟨(R u109 Z2328 109),Z6148,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3033 124),Z7313,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4319,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1534 93),(R Z5340 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),Z6382,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3259,Z7705,Z3259,Z3259⟩⟩,⟨⟨Z1035,(R (R Z4754 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u98 Z1859 98),Z5540,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2731,Z6624,Z2731,Z2731⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1040 u88 88),(R (R Z4759 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1869 u99 99),Z5573,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2746,Z6634,Z2746,Z2746⟩⟩,⟨⟨(R u1 Z206 1),Z3760,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1281 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2172 106),Z5988,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2867,(R Z6882 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z524,(R (R Z4006 u8 8) u72 72),Z524,Z524⟩,⟨Z1413,Z5161,Z1413,Z1413⟩,⟨(R u45 Z2338 45),Z6164,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3041,Z7346,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4334,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5348 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6396,Z2522,Z2522⟩,⟨Z3292,(R Z7726 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z35,Z3560,Z35,Z35⟩,⟨(R u24 Z1107 24),(R (R Z4780 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z1957 98),Z5621,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2773,(R Z6672 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z291,Z3813,Z291,Z291⟩,⟨Z1330,(R (R Z4866 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2215,Z6024,Z2215,Z2215⟩,⟨(R u49 Z2895 49),(R Z7035 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4035 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1460 u76 76),Z5216,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2394 45),Z6212,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3089 124),(R Z7492 u99 99),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4463,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1593 93),(R Z5388 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6440,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨(R u124 Z3308 124),Z7797,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3618,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 Z1151 24),(R (R Z4800 u8 8) u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5703,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2796,Z6748,Z2796,Z2796⟩⟩,⟨⟨(R u103 Z342 103),Z3856,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,(R (R Z4903 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u106 Z2270 106),Z6072,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 Z2976 124),(R (R Z7144 u64 64) u99 99),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4182,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),Z5254,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6264,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7534 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),Z4539,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5448,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2614 113),(R Z6532 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3341,Z7844,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),(R (R Z4821 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2067,Z5788,Z2067,Z2067⟩,⟨(R u103 Z2830 103),(R Z6849 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z460 12),Z3886,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1392,Z5101,Z1392,Z1392⟩,⟨(R u109 Z2316 109),Z6106,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,(R Z7247 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R Z745 u16 16),(R Z4262 u20 20),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),Z5312,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2498 49),Z6352,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3207,(R Z7587 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z986,Z4686,Z986,Z986⟩,⟨Z1826,Z5512,Z1826,Z1826⟩,⟨(R u124 Z2671 124),(R (R Z6600 u64 64) u99 99),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1056 29),(R (R Z4766 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1906 109),Z5588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,Z6644,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2178 106),Z6000,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2872,(R Z6950 u99 99),Z2872,Z2872⟩⟩,⟨⟨Z538,(R (R Z4011 u8 8) u72 72),Z538,Z538⟩,⟨(R u12 Z1425 12),(R Z5193 u20 20),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2358 109),Z6178,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3045,(R Z7362 u99 99),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4379,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),(R Z5353 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),(R Z6414 u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3296 124),(R Z7770 u99 99),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1120,(R (R (R Z4785 u8 8) u20 20) u72 72),Z1120,Z1120⟩,⟨(R u98 Z1967 98),Z5654,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2777,Z6682,Z2777,Z2777⟩⟩,⟨⟨(R Z295 u72 72),Z3823,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1344,(R (R Z4872 u8 8) u72 72),Z1344,Z1344⟩,⟨(R Z2237 u99 99),Z6034,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2928 113),Z7057,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4047 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1472 29),Z5223,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6220,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3093 124),Z7496,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z922,Z4477,Z922,Z922⟩,⟨(R u24 Z1617 24),(R Z5417 u20 20),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2578 49),(R Z6500 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3317,(R Z7802 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1158 24),(R (R Z4804 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2042,Z5719,Z2042,Z2042⟩,⟨Z2815,(R Z6763 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u103 Z346 103),Z3868,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1368,Z5062,Z1368,Z1368⟩,⟨(R u124 Z2276 124),Z6080,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z2983 124),Z7165,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4190 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5264,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2470 80),Z6272,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7540,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z968,Z4555,Z968,Z968⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5463,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R Z2649 u60 60),(R Z6576 u99 99),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3357⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3719,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1203 24),(R (R Z4826 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨Z2835,Z6856,Z2835,Z2835⟩⟩,⟨⟨Z491,(R (R Z3983 u8 8) u72 72),Z491,Z491⟩,⟨Z1400,Z5106,Z1400,Z1400⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3023 u60 60),Z7276,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4274 u20 20),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),(R Z5318 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z6368 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3232 u64 64),(R Z7622 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1019,Z4715,Z1019,Z1019⟩,⟨Z1836,Z5526,Z1836,Z1836⟩,⟨Z2677,Z6608,Z2677,Z2677⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R (R Z4770 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5598,Z1924,Z1924⟩,⟨Z2762,Z6654,Z2762,Z2762⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨Z1316,(R (R Z4854 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨Z2880,(R Z6970 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z555,(R (R Z4025 u8 8) u72 72),Z555,Z555⟩,⟨(R u124 Z1443 124),(R Z5198 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6192,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u124 Z3081 124),Z7375,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4418,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5361 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),Z6422,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3300,(R Z7776 u99 99),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1140,Z1140⟩,⟨(R u103 Z2007 103),Z5667,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2781,Z6694,Z2781,Z2781⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨Z1349,(R (R Z4890 u8 8) u72 72),Z1349,Z1349⟩,⟨(R Z2241 u99 99),Z6048,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2942,(R Z7086 u99 99),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z579 12),Z4134,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1483 29),Z5234,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),(R Z6232 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3097 124),(R Z7513 u99 99),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z930,Z4506,Z930,Z930⟩,⟨(R u80 Z1651 80),Z5433,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2588 49),Z6512,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3321,Z7821,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1187,(R (R Z4811 u8 8) u72 72),Z1187,Z1187⟩,⟨(R (R Z2054 u8 8) u39 39),Z5739,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2819 103),(R Z6778 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z414 1),Z3877,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1380,(R Z5076 u20 20),Z1380,Z1380⟩,⟨(R u124 Z2285 124),Z6088,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z2987 124),Z7181,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z671,Z4215,Z671,Z671⟩,⟨(R u93 Z1499 93),Z5273,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2480 80),Z6280,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3180 u64 64),Z7544,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z972,Z4597,Z972,Z972⟩,⟨(R Z1787 u39 39),Z5475,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6584 u99 99),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3733,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z4832 u8 8) u72 72),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5958,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u24 Z2844 24),Z6863,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z3993 u8 8) u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1404,Z5118,Z1404,Z1404⟩,⟨(R u109 Z2324 109),Z6138,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3030 124),Z7307,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z767,(R Z4310 u20 20),Z767,Z767⟩,⟨(R u93 Z1531 93),(R Z5327 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6376,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3237,(R Z7698 u99 99),Z3237,Z3237⟩⟩,⟨⟨Z1029,(R (R Z4751 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u98 Z1856 98),Z5531,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2714 113),Z6616,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,(R (R Z4774 u8 8) u72 72),Z1091,Z1091⟩,⟨(R Z1946 u34 34),Z5611,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2769,Z6662,Z2769,Z2769⟩⟩,⟨⟨Z281,Z3799,Z281,Z281⟩,⟨Z1323,(R (R Z4859 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2209,Z6016,Z2209,Z2209⟩,⟨(R Z2890 u88 88),Z7017,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4030 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1450,Z5208,Z1450,Z1450⟩,⟨Z2382,Z6204,Z2382,Z2382⟩,⟨(R u124 Z3085 124),Z7383,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4431,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5377 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6430,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3304,(R (R Z7786 u64 64) u99 99),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z4795 u8 8) u20 20) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5678,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2785,Z6704,Z2785,Z2785⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3850,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1354,(R (R Z4896 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u12 Z2251 12),Z6060,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2967 u42 42) u60 60),Z7093,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4154,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1487 93),Z5247,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),Z6244,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 Z3101 124),(R Z7521 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z936,Z4519,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5439,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),Z6520,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3331,(R Z7831 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R (R Z4815 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u103 Z2059 103),Z5760,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2823 103),Z6831,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,(R Z5087 u20 20),Z1384,Z1384⟩,⟨(R u45 Z2312 45),Z6096,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u106 Z2991 106),Z7209,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 Z709 80),Z4246,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1503 29),Z5283,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2492 49),(R Z6289 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3195,Z7552,Z3195,Z3195⟩⟩,⟨⟨Z982,Z4615,Z982,Z982⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,⟨(R u124 Z2663 124),(R Z6592 u99 99),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3741,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R (R Z4837 u8 8) u72 72),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5976,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z2852,(R Z6873 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z3998 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1409,Z5139,Z1409,Z1409⟩,⟨(R u45 Z2331 45),Z6150,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3034 124),Z7314,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4322,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1535 93),(R Z5341 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),Z6384,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3260,(R Z7711 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z4755 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u98 Z1860 98),Z5549,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2734,(R Z6626 u64 64),Z2734,Z2734⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1041 u88 88),(R (R Z4762 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1894 u39 39),Z5575,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2748,Z6636,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2174 106),(R Z5994 u99 99),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2868,Z6927,Z2868,Z2868⟩⟩,⟨⟨Z525,(R (R Z4007 u8 8) u72 72),Z525,Z525⟩,⟨Z1414,Z5163,Z1414,Z1414⟩,⟨(R u45 Z2339 45),(R Z6166 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3042,Z7347,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4354,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5350 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R Z6398 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3293,(R Z7729 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1108 24),(R (R Z4782 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z1962 98),Z5623,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2774,Z6676,Z2774,Z2774⟩⟩,⟨⟨Z292,Z3814,Z292,Z292⟩,⟨Z1335,(R (R Z4867 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2225,(R Z6026 u64 64),Z2225,Z2225⟩,⟨(R u49 Z2907 49),Z7039,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z564,(R (R Z4042 u8 8) u72 72),Z564,Z564⟩,⟨(R u29 Z1468 29),Z5218,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),Z6214,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3090 124),Z7493,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4470,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1594 93),(R Z5389 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2575,Z6444,Z2575,Z2575⟩,⟨(R u124 Z3309 124),Z7798,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R u24 Z1152 24),(R (R Z4801 u8 8) u72 72),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5707,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2802,Z6753,Z2802,Z2802⟩⟩,⟨⟨Z343,Z3857,Z343,Z343⟩,⟨Z1359,(R Z5057 u20 20),Z1359,Z1359⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6074,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u106 Z2978 106),(R Z7151 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4183,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),Z5256,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6266,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7535 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z960 u20 20),Z4546,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1754 98),Z5453,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2616 113),(R Z6570 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3351,Z7846,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),(R (R Z4822 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2070,Z5805,Z2070,Z2070⟩,⟨Z2831,(R Z6850 u99 99),Z2831,Z2831⟩⟩,⟨⟨Z465,(R (R Z3978 u8 8) u72 72),Z465,Z465⟩,⟨Z1394,Z5103,Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3016,(R (R Z7264 u64 64) u99 99),Z3016,Z3016⟩⟩,⟨⟨(R Z746 u16 16),(R Z4265 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5313 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2500 49),Z6358,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3208,(R (R Z7604 u64 64) u99 99),Z3208,Z3208⟩⟩,⟨⟨Z988,Z4687,Z988,Z988⟩,⟨Z1827,Z5515,Z1827,Z1827⟩,⟨(R u124 Z2672 124),Z6602,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),(R (R Z4767 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5589,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2752,Z6648,Z2752,Z2752⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1304,(R (R Z4849 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6002,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2874,Z6951,Z2874,Z2874⟩⟩,⟨⟨Z550,(R (R Z4013 u8 8) u72 72),Z550,Z550⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5194 u20 20),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2359 109),Z6180,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3051,(R Z7364 u99 99),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4381,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5357 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),(R Z6416 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u124 Z3297 124),(R Z7771 u99 99),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R (R (R Z4786 u8 8) u20 20) u72 72),Z1127,Z1127⟩,⟨(R u98 Z1969 98),Z5661,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2778,Z6684,Z2778,Z2778⟩⟩,⟨⟨(R Z296 u72 72),Z3825,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1345,(R (R Z4874 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2238,Z6036,Z2238,Z2238⟩,⟨(R u113 Z2933 113),(R Z7067 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4122,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1473 29),Z5225,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2411 109),Z6224,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3094 124),Z7497,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z923,Z4479,Z923,Z923⟩,⟨(R (R Z1629 u16 16) u64 64),Z5418,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z6504,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3318,Z7810,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,(R (R Z4807 u8 8) u72 72),Z1160,Z1160⟩,⟨Z2044,Z5721,Z2044,Z2044⟩,⟨(R u103 Z2816 103),Z6768,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z347 u72 72),Z3873,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1369,Z5064,Z1369,Z1369⟩,⟨(R u106 Z2279 106),Z6082,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u124 (R u106 Z2984 106) 124),(R Z7169 u64 64),(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4199,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5266,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2471 80),Z6274,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7541,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z969,Z4567,Z969,Z969⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5464,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6578 u99 99),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3359⟩⟩,⟨⟨⟨Z177,Z3722,Z177,Z177⟩,⟨(R u24 Z1205 24),(R (R Z4827 u8 8) u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2107 u42 42),Z5858,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2840,Z6857,Z2840,Z2840⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1401,Z5113,Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z6128,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3026 124),(R Z7277 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4278 u20 20),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),(R Z5321 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z6370,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3233 u64 64),Z7625,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1023,Z4719,Z1023,Z1023⟩,⟨Z1837,Z5527,Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z6610,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R (R Z4771 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1928,Z5599,Z1928,Z1928⟩,⟨Z2763,Z6656,Z2763,Z2763⟩⟩,⟨⟨Z267,Z3793,Z267,Z267⟩,⟨Z1317,(R (R Z4855 u8 8) u72 72),Z1317,Z1317⟩,⟨Z2197,Z6010,Z2197,Z2197⟩,⟨Z2887,Z6987,Z2887,Z2887⟩⟩,⟨⟨Z556,(R (R Z4026 u8 8) u72 72),Z556,Z556⟩,⟨Z1444,(R Z5202 u20 20),Z1444,Z1444⟩,⟨(R u109 Z2363 109),(R Z6198 u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3082 124),(R Z7376 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4422,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5362 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6424,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨(R u124 Z3301 124),(R Z7777 u99 99),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z4790 u8 8) u20 20) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2013 103),Z5671,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2782,Z6696,Z2782,Z2782⟩⟩,⟨⟨(R Z321 u8 8),Z3845,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1350,(R (R Z4892 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z580 12),Z4146,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1484 93),Z5236,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),Z6238,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3098 124),Z7514,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z932,Z4507,Z932,Z932⟩,⟨(R Z1654 u88 88),Z5434,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2589 49),Z6514,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3325,(R Z7822 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3661,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1190,(R (R Z4812 u8 8) u72 72),Z1190,Z1190⟩,⟨(R (R Z2055 u8 8) u39 39),Z5742,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2820,Z6798,Z2820,Z2820⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R Z5078 u20 20),Z1381,Z1381⟩,⟨(R u45 Z2297 45),Z6090,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z7187 u64 64),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4218,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,Z5275,Z1500,Z1500⟩,⟨(R u80 Z2481 80),Z6284,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3181 u64 64),(R Z7545 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z979,Z4599,Z979,Z979⟩,⟨(R Z1788 u39 39),Z5477,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6586 u99 99),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3378⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3735,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 (R Z1223 u20 20) 24),(R (R Z4833 u8 8) u72 72),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R u109 Z2121 109),Z5962,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z6864,Z2846,Z2846⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z3994 u8 8) u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1406,Z5129,Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z6144,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3031 124),(R Z7311 u99 99),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z768,Z4314,Z768,Z768⟩,⟨(R u93 Z1532 93),(R Z5328 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z6378,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3242,(R Z7703 u99 99),Z3242,Z3242⟩⟩,⟨⟨Z1030,(R (R (R Z4752 u8 8) u20 20) u72 72),Z1030,Z1030⟩,⟨(R u98 Z1857 98),Z5533,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2719 113),Z6618,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R (R Z4775 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1948,Z5613,Z1948,Z1948⟩,⟨Z2770,Z6664,Z2770,Z2770⟩⟩,⟨⟨Z282,Z3800,Z282,Z282⟩,⟨Z1327,(R (R Z4862 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2211,Z6018,Z2211,Z2211⟩,⟨(R Z2891 u88 88),(R Z7021 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4031 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u124 Z1452 124),Z5209,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2383 45),Z6206,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3086 124),Z7386,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z883,Z4433,Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z5378 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),Z6432,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3305,(R Z7789 u99 99),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3614,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1146,(R (R (R Z4797 u8 8) u20 20) u72 72),Z1146,Z1146⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5679,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2786,(R Z6708 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3852,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1355,(R (R Z4897 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u12 Z2260 12),(R Z6066 u99 99),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z7094 u64 64),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4155,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1488 93),Z5248,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,Z6252,Z2435,Z2435⟩,⟨(R u124 Z3102 124),(R Z7531 u99 99),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z953,Z4530,Z953,Z953⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5441,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2603 113),Z6524,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3333,(R Z7832 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1194,(R (R Z4816 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u103 Z2061 103),Z5774,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2827 103),Z6832,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,Z5089,Z1385,Z1385⟩,⟨(R u109 Z2313 109),(R Z6098 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u106 Z2992 106),(R Z7226 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 Z712 80),Z4247,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1504 29),Z5284,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2493 49),(R Z6290 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3198,Z7555,Z3198,Z3198⟩⟩,⟨⟨Z983,Z4618,Z983,Z983⟩,⟨Z1823,Z5497,Z1823,Z1823⟩,⟨Z2664,(R Z6594 u99 99),Z2664,Z2664⟩,Z3388⟩⟩,⟨⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z1254,(R (R Z4838 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u106 Z2165 106),Z5978,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u24 Z2853 24),Z6876,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z3999 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1410,Z5144,Z1410,Z1410⟩,⟨(R u45 Z2332 45),Z6154,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3035 124),(R Z7319 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4323,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1536 93),(R Z5342 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2517 113),Z6386,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3261,Z7716,Z3261,Z3261⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z4756 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1862,Z5550,Z1862,Z1862⟩,⟨Z2736,(R Z6628 u64 64),Z2736,Z2736⟩,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36285 ok36285)
