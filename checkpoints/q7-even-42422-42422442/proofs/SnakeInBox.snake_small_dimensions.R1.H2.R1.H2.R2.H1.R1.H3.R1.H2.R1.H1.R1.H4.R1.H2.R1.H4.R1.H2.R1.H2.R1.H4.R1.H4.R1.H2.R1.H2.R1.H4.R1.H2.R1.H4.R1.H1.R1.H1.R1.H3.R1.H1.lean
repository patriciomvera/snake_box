import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s41693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 90170356072484) (lf 57349)) (node (lf 1581215) (lf 107213927809068) (lf 1581215) (lf 1581215)) (node (lf 4362592313) (lf 9297942725255005323292) (lf 4362592313) (lf 4362592313)) (node (lf 7852564517) (lf 7822338317239982850094) (lf 7852564517) (lf 7852564517))) (node (node (lf 13355786375) (lf 3506497) (lf 140750642962500) (lf 13355786375)) (node (lf 127554691563656) (lf 109964250579008) (lf 127554691563656) (lf 127554691563656)) (node (lf 13758980235) (lf 6715398556030482104350) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 918844288031883328) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7526974222789667537028) (lf 3211631) (lf 1130538762373087342) (lf 7526974222789667537028)) (node (lf 3691405331) (lf 918821195066474526) (lf 3691405331) (lf 3691405331)) (node (lf 134704470204565) (lf 109962841096238) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 1130494775062216712) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 116557896908867) (lf 8560036937906308562980) (lf 99516339626117)) (node (lf 516157) (lf 116561655496788) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 7084369473998944649260) (lf 14832804045) (lf 14832804045)) (node (lf 2072827) (lf 747682759824424974) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335429) (lf 3391773) (lf 891803996086911014) (lf 1335429)) (node (lf 1368227) (lf 123156577935456) (lf 1368227) (lf 1368227)) (node (lf 11953868503918561476612) (lf 900825489059872796) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 7896026217641687826484) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499207) (lf 3244363) (lf 140750776483867) (lf 110510650499207)) (node (lf 59926403964965) (lf 117661166649379) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 9297969747952281223198) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484269) (lf 9298122889031309770816) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956871) (lf 3309943) (lf 738667310071709708) (lf 9731956871)) (node (lf 31339638464533) (lf 138549740568700) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 918834390816620598) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549813) (lf 1130531058946473992) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 92369916755996) (lf 891802891542118436) (lf 14429642899)) (node (lf 2056371) (lf 1144031962760986710) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 1008916279237279788) (lf 1827031) (lf 1827031)) (node (lf 2089087) (lf 738675560972320788) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 140748629434406) (lf 4630585349)) (node (lf 125906229436549) (lf 918841537910636588) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 7896161312436369653788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 8265060178308352278580) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3539287) (lf 138004279394392) (lf 1006739467)) (node (lf 1062952877763674252) (lf 1144030862041055299) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122059348295822) (lf 918844285750181918) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718439) (lf 1135030264822464608) (lf 17114718439) (lf 17114718439))) (node (node (lf 79724123619464) (lf 3506559) (lf 9076536752677232869390) (lf 79724123619464)) (node (lf 1098977826827436180) (lf 109962840899630) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778333) (lf 954875282463555660) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 698140415009931276) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10067542152) (lf 1008892084880957468) (lf 140748494929956) (lf 10067542152)) (node (lf 12953559221) (lf 9371657643955939688476) (lf 12953559221) (lf 12953559221)) (node (lf 876647) (lf 9371954890327439704108) (lf 876647) (lf 876647)) (node (lf 17249067233) (lf 140747891441684) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 17181925432) (lf 13221798021)) (node (lf 100617059360903) (lf 864790088797028387) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 963862689837924382) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241449) (lf 963880283634581558) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887797121270128132100) (lf 3162467) (lf 1108013062084804712) (lf 9887797121270128132100)) (node (lf 105015105872015) (lf 819740903752515612) (lf 105015105872015) (lf 105015105872015)) (node (lf 8929188018558074372242) (lf 9371909846634584522782) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248919785) (lf 9298167937122211463254) (lf 17248919785) (lf 17248919785))) (node (node (lf 46731190509573) (lf 98965710602275) (lf 6125057705276382412822) (lf 46731190509573)) (node (lf 93696104730988573316399126) (lf 864791193677463606) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956932425629850) (lf 6715398563727063498796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 1044920335097200652) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117414155484147122316) (lf 109961766527006) (lf 140750642413636) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 7084324429206577840156) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 8264961095818015064110) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 1071941933532561430) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548869) (lf 3211535) (lf 1130531060825522212) (lf 548869)) (node (lf 1843357) (lf 100066833752118) (lf 1843357) (lf 1843357)) (node (lf 565315) (lf 900818891990007836) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 7896161322331974303790) (lf 15638241477) (lf 15638241477))) (node (node (lf 11208417415) (lf 3195205) (lf 138001997496390) (lf 11208417415)) (node (lf 7181017131) (lf 963875879145463872) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162635) (lf 7822203200455068467230) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 1135017070146060352) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980976582788) (lf 3309935) (lf 140754334695542) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 1134993977180651550) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 1008901985317683246) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329415221) (lf 882780302010253320) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7822230220957683957892) (lf 117660831580246) (lf 882795691481956388) (lf 7822230220957683957892)) (node (lf 94905178124558540946620442) (lf 139651399680126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 9297978762848117375020) (lf 14832738461) (lf 14832738461)) (node (lf 2072701) (lf 891797947900542990) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335431) (lf 3522845) (lf 91269867700262) (lf 1335431)) (node (lf 10773132750418740527108) (lf 139649252352126) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840344261) (lf 8265006121918684200988) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 7822284277342989189172) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907717) (lf 3211601) (lf 16845045840) (lf 9731907717)) (node (lf 7315234829) (lf 138551887888451) (lf 7315234829) (lf 7315234829)) (node (lf 1062962225558880396) (lf 7822239229252087496734) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307497500845) (lf 9372081002112122585152) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 3219847) (lf 140746884317196) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 819749699845537836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 109964049055808) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 1130534357481406472) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 878297595318222876) (lf 9002902910864219226148) (lf 12282159239)) (node (lf 9224227824150015983770) (lf 756691609286066204) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 7896125292435443646508) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 882790749048438804) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 138001997414456) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1144021519279570988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229558381068294) (lf 8265105201110486532124) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 197919140266084) (lf 8265105214304626065460) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 5033517067) (lf 3293529) (lf 134148673929304) (lf 5033517067)) (node (lf 3154468903) (lf 1144031961552699459) (lf 3154468903) (lf 3154468903)) (node (lf 1071978770662473870) (lf 1135017067864358942) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718383) (lf 9298113888429124780108) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570207763) (lf 86871082819614) (lf 1153052356020912142) (lf 5570207763)) (node (lf 31339772796967) (lf 1008901983707070510) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810635) (lf 1144026466813460556) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 1130494775330652172) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286299) (lf 1144000075715338268) (lf 1153055656032239652) (lf 1286299)) (node (lf 12685058205) (lf 819747501627588636) (lf 12685058205) (lf 12685058205)) (node (lf 942187) (lf 900818893197967406) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 1130494776001740822) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1543577607) (lf 3211577) (lf 138001863278660) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 954862082686615587) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839325892) (lf 6420241643651337650206) (lf 127556839325892) (lf 127556839325892)) (node (lf 1908905) (lf 8265060179407863906358) (lf 1908905) (lf 1908905))) (node (node (lf 112710479093899) (lf 3309923) (lf 140754334580840) (lf 112710479093899)) (node (lf 1071961176664260774) (lf 954848892573876252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 783720904437121068) (lf 64327135158293) (lf 64327135158293)) (node (lf 17181819116) (lf 137999715434523) (lf 17181819116) (lf 17181819116))) (node (node (lf 10537312403) (lf 100066498052150) (lf 738672807629848598) (lf 10537312403)) (node (lf 135802505322663) (lf 963870385479794742) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389402717) (lf 7822203208151649861676) (lf 8389402717) (lf 8389402717)) (node (lf 16577896681) (lf 1071941932861472780) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551960982613777399830) (lf 954849988058832926) (lf 1108015258624950352) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 7895981168451274506268) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 7527136368864564609070) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 140754333909014) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 1071946881670430756) (lf 155659)) (node (lf 1843345) (lf 13423149123) (lf 1843345) (lf 1843345)) (node (lf 1614019) (lf 7084369465202851627036) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 8265105211006091182126) (lf 15906676901) (lf 15906676901))) (node (node (lf 1122313) (lf 3342661) (lf 1130531063107223622) (lf 1122313)) (node (lf 15772000427) (lf 1135012667535679552) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 9371729702649489375262) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726061) (lf 8265060184905422045248) (lf 15906726061) (lf 15906726061))) (node (node (lf 9961448981879698046982) (lf 3195253) (lf 9076861008551869251592) (lf 9961448981879698046982)) (node (lf 16308920467) (lf 98967321968692) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254355) (lf 918833291304992820) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724904574675183108148) (lf 1130512367248523272) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 30238650327047) (lf 138549405024380) (lf 1044925280483213348) (lf 30238650327047)) (node (lf 1548443) (lf 1135019265948090444) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 7822284272944942678060) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 1130531059349127182) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597579) (lf 3490079) (lf 1062940781927301158) (lf 1597579)) (node (lf 99517413531813) (lf 878297596391964716) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907571875973) (lf 954873082634993692) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 9371810779537410097204) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004101) (lf 3293523) (lf 138004547862608) (lf 13490004101)) (node (lf 130303739125925) (lf 963882476215304259) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 9371765731446508404766) (lf 16040681671) (lf 16040681671)) (node (lf 69826438324271) (lf 1135019269706186828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671480967) (lf 3441021) (lf 6125057700878335901710) (lf 10671480967)) (node (lf 99517816152213) (lf 954857688666898476) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 1008911880922333248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 1107960283379187720) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 864780749122306076) (lf 1044925280483409956) (lf 118209782145171)) (node (lf 4362575901) (lf 6715326497336932417564) (lf 4362575901) (lf 4362575901)) (node (lf 53332555800657) (lf 7896161321232462676012) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099734106302) (lf 137998642118676) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 127553751547960) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 878307492130979886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503794375) (lf 9371954881531346681884) (lf 15503794375) (lf 15503794375)) (node (lf 24160051300) (lf 9372080995515052818484) (lf 24160051300) (lf 24160051300))) (node (node (lf 13624270987) (lf 3490139) (lf 17180876888) (lf 13624270987)) (node (lf 3154436111) (lf 1144052852273938467) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 9298077834343338311710) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 9298167931624653324364) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 11275468867) (lf 7231862348601457147924) (lf 14161191059)) (node (lf 31339772698647) (lf 864790094165835828) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 1144030864859971668) (lf 1827019) (lf 1827019)) (node (lf 16577781975) (lf 882790748511567884) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 107213659291678) (lf 1153052357631524902) (lf 1286173)) (node (lf 16980091037) (lf 954855490448949276) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 8264952088618760306734) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 1130512368188047382) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 1130531062973005892) (lf 2617368583)) (node (lf 128104447402149) (lf 1144013269854871604) (lf 128104447402149) (lf 128104447402149)) (node (lf 127556839325832) (lf 900814494077648926) (lf 127556839325832) (lf 127556839325832)) (node (lf 7315742795) (lf 8265096208204882935862) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293082253) (lf 3228009) (lf 1130537662727225452) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 1144000076923781148) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 954857690277511212) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 698134917183275016) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670547) (lf 105562780491840) (lf 1153011674626949142) (lf 117108525670547)) (node (lf 1107989974220161174) (lf 109964048859200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820701) (lf 9371729710346070769708) (lf 6241820701) (lf 6241820701)) (node (lf 140753999134952) (lf 1107962482402443276) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14966579351) (lf 1134996726899245086) (lf 9076861061328427384936) (lf 14966579351)) (node (lf 12819292335) (lf 6641611578635998052380) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 9298023799943902789678) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 137999715598372) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 140754334023716) (lf 77978150488493595035746308)) (node (lf 319523) (lf 116559508168788) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 7896026204447548293148) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 9371954891426951331886) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 145136138895364) (lf 3260743) (lf 1130534361642156102) (lf 145136138895364)) (node (lf 1417261) (lf 112163608428579) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 7527082316872943042590) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 8265096213702441074752) (lf 16980484325) (lf 16980484325))) (node (node (lf 1215997190170861574) (lf 3162487) (lf 6051207673089068548108) (lf 1215997190170861574)) (node (lf 31339638579221) (lf 112161461502028) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 1135006073419169844) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576213) (lf 74775045799944) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256777044238822162438) (lf 139647641436227) (lf 882795692287361060) (lf 10256777044238822162438)) (node (lf 1564827) (lf 1135023663994601556) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 9371810775139363586092) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131196) (lf 1130534357884059662) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1130537658029604902) (lf 1089541)) (node (lf 125906229469349) (lf 109962706837548) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172896167502018) (lf 1144024266984898588) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 1008916279774150708) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261177481) (lf 3539285) (lf 138005219033168) (lf 110512261177481)) (node (lf 130304812884109) (lf 1135019264605519939) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966907023) (lf 7896071241543333707806) (lf 14966907023) (lf 14966907023)) (node (lf 1648386740300070958) (lf 1135023667752697940) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 79724190736521) (lf 3359103) (lf 738668409583337486) (lf 79724190736521)) (node (lf 134702322458773) (lf 1144008873016803372) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 117661167321174) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 140754333794312) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237141) (lf 918820090991370268) (lf 1107975676206120996) (lf 1237141)) (node (lf 8389107765) (lf 7822131141761518780444) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 8265105209906579554348) (lf 843877) (lf 843877)) (node (lf 17249067261) (lf 1130533258775068692) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 138004682096696) (lf 11074117765)) (node (lf 96218610196615) (lf 1008901980485607470) (lf 96218610196615) (lf 96218610196615)) (node (lf 15503909063) (lf 810740302507048990) (lf 15503909063) (lf 15503909063)) (node (lf 15638257865) (lf 7896071254737473241142) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143932939) (lf 3408225) (lf 1071984265065775208) (lf 42333143932939)) (node (lf 61026049810447) (lf 92369446895644) (lf 61026049810447) (lf 61026049810447)) (node (lf 14295916691) (lf 9298113863140357341214) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 9298122900026426048596) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 107213927612460) (lf 8560027921910960783380) (lf 1220629)) (node (lf 65424633159703) (lf 963869285968166964) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 1135030262674980960) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 85221547048972) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 85837127663780156267462668) (lf 810734798842003486) (lf 1108015258624950328) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 1144006674798854172) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 900819992709611566) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1044920335768289302) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 1130534361507938372) (lf 4765048839)) (node (lf 127554691580068) (lf 1008906378532118582) (lf 127554691580068) (lf 127554691580068)) (node (lf 5167996939) (lf 8264916051025648255006) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 9298122883533751631926) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 3195245) (lf 1130538762238869612) (lf 112710479093893)) (node (lf 1466419) (lf 810734804009386014) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 1144008874627416108) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 698140414741495816) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 13423370384) (lf 7231871364596804927524) (lf 14295474325)) (node (lf 35737953558581) (lf 1008911879311720512) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 7822230229749414133804) (lf 15101305045) (lf 15101305045)) (node (lf 17181868264) (lf 1130485979371716622) (lf 17181868264) (lf 17181868264))) (node (node (lf 10671595665) (lf 1144001175226966046) (lf 10671595665) (lf 10671595665)) (node (lf 17114325167) (lf 7527055294175667142684) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 963880283097710638) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1130512369127571492) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 90168208588836) (lf 90117)) (node (lf 1843359) (lf 95668787241006) (lf 1843359) (lf 1843359)) (node (lf 4362575929) (lf 9371729701549977747484) (lf 4362575929) (lf 4362575929)) (node (lf 6778560549) (lf 7896125293534955274286) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134610055) (lf 3522881) (lf 140750642700356) (lf 10134610055)) (node (lf 1400875) (lf 918839882200670272) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 7084333437505344225310) (lf 1925323) (lf 1925323)) (node (lf 68726792478765) (lf 954873085050912832) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046280383705464964) (lf 3244399) (lf 140753863925876) (lf 7527046280383705464964)) (node (lf 7717969971) (lf 954849992085504030) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269653364932) (lf 918829992770109486) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 85221278416904) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 116561319952468) (lf 8781397866791225835556) (lf 117108525670533)) (node (lf 1007677) (lf 117661167124566) (lf 1007677) (lf 1007677)) (node (lf 16980353237) (lf 900819992575393836) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 137998239203342) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597573) (lf 3440925) (lf 1130512369261789222) (lf 1597573)) (node (lf 1400995) (lf 123156577386563) (lf 1400995) (lf 1400995)) (node (lf 11953940561512599404548) (lf 7527136358968959959068) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 8264961099116549947444) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520455) (lf 3293515) (lf 140750777180230) (lf 11342520455)) (node (lf 59926403964941) (lf 117661167542358) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 9371756724247253647390) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 9371909865326282195008) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938927759) (lf 3342711) (lf 738667310608580620) (lf 96217938927759)) (node (lf 64325255864357) (lf 139649252196478) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 963870387090407478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547861) (lf 1062934733338279944) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 107213659275292) (lf 891802892078989348) (lf 10671546503)) (node (lf 1400987) (lf 1135030261064368224) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 1135017068803883052) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529118) (lf 1130493676355878932) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 140754334040102) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 954857684640038947) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 8265096193911231774748) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9298077846437966217268) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3178841) (lf 129752774836312) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 1008923970718318627) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 954873082769211422) (lf 130855441318030) (lf 130855441318030)) (node (lf 1958119) (lf 1144037464077221984) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 3539327) (lf 747675608838094862) (lf 1204243)) (node (lf 9002857884217955877012) (lf 918829991159496750) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608356753915930) (lf 963882481718313036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086115580952630) (lf 738675560435449868) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 9076843009546522525732) (lf 1269787)) (node (lf 12953559213) (lf 774711505353801756) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 9372080991117006307372) (lf 942183) (lf 942183)) (node (lf 17249067201) (lf 140754333892628) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7231862348606289805445) (lf 3408183) (lf 891820488761327684) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 864790088998453300) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 1008898686111711262) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 1008916279908368438) (lf 15638241481) (lf 15638241481))) (node (node (lf 95117487743115) (lf 3195235) (lf 1108013059937321064) (lf 95117487743115)) (node (lf 131404458746023) (lf 864776900026302492) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 9298167906335885885470) (lf 1744981) (lf 1744981)) (node (lf 140753462198504) (lf 9371954913417183887446) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 46732801187861) (lf 98966986424372) (lf 738672806019235862) (lf 46732801187861)) (node (lf 100617327796375) (lf 109963377770550) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 7084333445201925619756) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 1130531059214909452) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302559) (lf 109964250300446) (lf 9076861041537218084932) (lf 1302559)) (node (lf 8523341879) (lf 900814493943431196) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 9297978763947629002798) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 1130534358420930582) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3244303) (lf 1062939682415673380) (lf 90119)) (node (lf 15100780689) (lf 105564391891008) (lf 15100780689) (lf 15100780689)) (node (lf 581699) (lf 7822230220953321111580) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 8265096203806836424750) (lf 15638241445) (lf 15638241445))) (node (node (lf 13355901063) (lf 3227973) (lf 108862053744710) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 1008911876090257472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 7895990176750040891422) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429720636300764741676) (lf 1144024269400817728) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 3342703) (lf 738665111048454152) (lf 1171471)) (node (lf 16308936883) (lf 1144001176435408926) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 1135002774884286510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 1130511267736879112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 123156242235488) (lf 891802890870915108) (lf 1237015)) (node (lf 1564861) (lf 954875280852942924) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 9371765739143089799212) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 1130512367651176462) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597575) (lf 3359007) (lf 137999850078246) (lf 1597575)) (node (lf 10773348927599370608674) (lf 139649252048963) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 112713432342661) (lf 9298023790048298139676) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 7896071253637961613364) (lf 7986798663) (lf 7986798663))) (node (node (lf 92918464454789) (lf 3244369) (lf 127553751547984) (lf 92918464454789)) (node (lf 59926403915789) (lf 138551888470140) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 7896026205547059920926) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 954875284611039308) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 3375485) (lf 9076861010750892507148) (lf 10671480971)) (node (lf 93091568025198314593337380) (lf 864785696119324716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 918839888374759488) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 1098963530357309448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642887) (lf 810733699330375708) (lf 9076689887159191650340) (lf 14429642887)) (node (lf 1548349) (lf 6346391615862070296604) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 8265060173910305767468) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 1130511268542185492) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 16844980280) (lf 4630683653)) (node (lf 1368103) (lf 810743593928343587) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 9298122869240100470812) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 197919140266084) (lf 9298122882434240004148) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9597722763) (lf 3342681) (lf 138005084799064) (lf 9597722763)) (node (lf 3154468879) (lf 1135030259721961539) (lf 3154468879) (lf 3154468879)) (node (lf 22549241932) (lf 1144024267119116318) (lf 22549241932) (lf 22549241932)) (node (lf 1958063) (lf 9371900864724097204300) (lf 1958063) (lf 1958063))) (node (node (lf 3422740499) (lf 107212988088350) (lf 6051207677487115059220) (lf 3422740499)) (node (lf 31339772796951) (lf 1135002773273673774) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056413) (lf 963886879764824148) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 85221546852364) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302683) (lf 1144021518205829148) (lf 891803991590617126) (lf 1302683)) (node (lf 16980091061) (lf 864783497901375516) (lf 16980091061) (lf 16980091061)) (node (lf 876611) (lf 7527082325669036064814) (lf 876611) (lf 876611)) (node (lf 17249050849) (lf 137998776074262) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 107762542116932) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 1008905279020490804) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514207752328) (lf 6641602572536254922782) (lf 110514207752328) (lf 110514207752328)) (node (lf 15638012073) (lf 9298077847537477845046) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552835723) (lf 3342691) (lf 1071986464089030764) (lf 112711552835723)) (node (lf 1071952929991475342) (lf 963856091828633628) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 810742502201393196) (lf 64327403610181) (lf 64327403610181)) (node (lf 17181819112) (lf 16845045787) (lf 17181819112) (lf 17181819112))) (node (node (lf 12147925139) (lf 100065222352950) (lf 738672808166719510) (lf 12147925139)) (node (lf 135801968320663) (lf 1008906381753581622) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 7895990184446622285868) (lf 6510321693) (lf 6510321693)) (node (lf 17249001705) (lf 1130534357749841932) (lf 17249001705) (lf 17249001705))) (node (node (lf 10551960982613777399822) (lf 963857187447791646) (lf 140753058463832) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 8264916049926136627228) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 7822284274044454305838) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 747687708499165220) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 1130537657895387172) (lf 286731)) (node (lf 1843393) (lf 13423370408) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 900819991501651996) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 9298122879135705120814) (lf 16443547845) (lf 16443547845))) (node (node (lf 145136138895364) (lf 3162439) (lf 1062958374113345606) (lf 145136138895364)) (node (lf 11745452171) (lf 1144019869408149568) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 6715425577628246376478) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 9298077853035035983936) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1215988393071165446) (lf 3228021) (lf 6051171644292049518604) (lf 1215988393071165446)) (node (lf 8929043885775664726162) (lf 100066833596470) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587159) (lf 954862088324022324) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549875) (lf 85221278613512) (lf 16980549875) (lf 16980549875))) (node (node (lf 47830836371463) (lf 138548129792067) (lf 1107975676205924388) (lf 47830836371463)) (node (lf 2056381) (lf 1144026465202847820) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 7896071249239915102252) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 1062934733740933134) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3522847) (lf 1130533259983028262) (lf 1335443)) (node (lf 95119098552453) (lf 810742495423397932) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377247941) (lf 963880281889751068) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 918844287226576948) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111941) (lf 3375445) (lf 130852286480464) (lf 110512261111941)) (node (lf 130303739125901) (lf 1008918477656555596) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624729743) (lf 900825489194090526) (lf 13624729743) (lf 13624729743)) (node (lf 69826438291503) (lf 1144026468960944204) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222791) (lf 3473789) (lf 738668407972724750) (lf 11745222791)) (node (lf 134702322573477) (lf 963864887921655852) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108003719927611542) (lf 1135012670488936512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975260759) (lf 1130538755527983112) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532423) (lf 864776894858919964) (lf 1062939679261327396) (lf 118208171532423)) (node (lf 8389140541) (lf 7084261378811794538524) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 8265096202707324796972) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099733975230) (lf 1044920335634071572) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 138004279394360) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 109964250431534) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512007) (lf 9372080982320913285148) (lf 13490512007) (lf 13490512007)) (node (lf 1908967) (lf 900825490804703286) (lf 1908967) (lf 1908967))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 17181925464) (lf 7453250302387237781643)) (node (lf 7449468967) (lf 1144052852273938499) (lf 7449468967) (lf 7449468967)) (node (lf 102158438002440724053245970) (lf 9371864810638310735902) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114718439) (lf 9371954907919625748556) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 13087604880) (lf 7305649324896429572116) (lf 12013723795)) (node (lf 65424767508519) (lf 109963243552820) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 1008923975550238806) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 1130511268005314572) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164980977407000588) (lf 774706001822973982) (lf 107758045659192) (lf 10478164980977407000588)) (node (lf 9298023808193998979228) (lf 963862689703706652) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 9297969756748374245422) (lf 1892581) (lf 1892581)) (node (lf 2105569) (lf 85222218137622) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 1062957274601717828) (lf 4764852231)) (node (lf 128104447402121) (lf 109963377926198) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839309448) (lf 7527046288075924013086) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449960523) (lf 9298113876334496874550) (lf 7449960523) (lf 7449960523))) (node (node (lf 112710479126669) (lf 3260777) (lf 1108015258624950299) (lf 112710479126669)) (node (lf 4362461229) (lf 92369581113374) (lf 4362461229) (lf 4362461229)) (node (lf 102762974726248130400632900) (lf 963864889532268588) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 1130480481410842632) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283283) (lf 107215269789760) (lf 891795195497594902) (lf 117110136283283)) (node (lf 1107986125593821334) (lf 918839886764146752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369933) (lf 7084360466799689891884) (lf 8389369933) (lf 8389369933)) (node (lf 17181884660) (lf 1130538755796418572) (lf 17181884660) (lf 17181884660))) (node (node (lf 12819095695) (lf 1134993975838007326) (lf 9076870070726705397868) (lf 12819095695)) (node (lf 12819292319) (lf 6715398554930970476572) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 9371810776238875213870) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 882795697320525860) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 137999849816102) (lf 1106053)) (node (lf 352291) (lf 116561320149076) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 8264961085922410414108) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 9372080992216517935150) (lf 1892455) (lf 1892455))) (node (node (lf 17716813830) (lf 3293511) (lf 1130537660177088582) (lf 17716813830)) (node (lf 3020251173) (lf 112163608428611) (lf 3020251173) (lf 3020251173)) (node (lf 130305886871749) (lf 7822230222052832739358) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 9298113881832055013440) (lf 15906676941) (lf 15906676941))) (node (node (lf 96216999387275) (lf 3211639) (lf 6125057699778824273932) (lf 96216999387275)) (node (lf 64325255864371) (lf 116559508013140) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 1144013272673927220) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 137997836812296) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777044239291965446) (lf 139651064135806) (lf 882795692824231972) (lf 10256777044239291965446)) (node (lf 2056383) (lf 1144030863249358932) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 918844286689706028) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345000124) (lf 140747891392526) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3309861) (lf 1107976778201088038) (lf 872488965)) (node (lf 125905424130181) (lf 109962706051116) (lf 125905424130181) (lf 125905424130181)) (node (lf 7822338331541218279556) (lf 7822338307344378200092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 1135017069340753972) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490266249) (lf 3359063) (lf 17181139024) (lf 13490266249)) (node (lf 846771849111306380) (lf 1144026463994478659) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040648847) (lf 8265006123018195828766) (lf 16040648847) (lf 16040648847)) (node (lf 17114718443) (lf 1144030867007455316) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956877) (lf 3383707) (lf 738668410120208398) (lf 9731956877)) (node (lf 846776247694688404) (lf 810743600102408238) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1549291054346977364) (lf 123158725460064) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 13798732086116386390102) (lf 698136016963354636) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10134659209) (lf 954848888547205148) (lf 140748494864420) (lf 10134659209)) (node (lf 4094009373) (lf 7895918118056491204636) (lf 4094009373) (lf 4094009373)) (node (lf 876645) (lf 9298122878036193493036) (lf 876645) (lf 876645)) (node (lf 17249067261) (lf 1071941933398343700) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 138005084799032) (lf 13221601413)) (node (lf 127005338443943) (lf 1135002771930857507) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430036103) (lf 864783498035593246) (lf 14430036103) (lf 14430036103)) (node (lf 15638257833) (lf 8265006136212335362102) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957888517) (lf 3490145) (lf 1130534363923857512) (lf 24740957888517)) (node (lf 96218744414351) (lf 774704907478728732) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 9371900839435329765406) (lf 16309215443) (lf 16309215443)) (node (lf 16040960233) (lf 9298167936022699835476) (lf 16040960233) (lf 16040960233))) (node (node (lf 29139004465171) (lf 95668451541038) (lf 9076536755975767752724) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 1008905282241953844) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 1144037461929738336) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 137998105182220) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10537312397) (lf 819741998096760862) (lf 891820484265033796) (lf 10537312397)) (node (lf 4362592287) (lf 6420241642551826022428) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 7527091332868290822190) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 1130531059885998102) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 1130537660042870852) (lf 9597689991)) (node (lf 1044928033423917192) (lf 1135007169977540662) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12175328511995280900106) (lf 9297933719155262193694) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943787) (lf 9298167919530025418806) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 3244397) (lf 140753327317100) (lf 112711552835717)) (node (lf 3691421747) (lf 819742003264143390) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 810743601713020974) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 738675560167014408) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925125) (lf 112159850332227) (lf 7305658340891777351716) (lf 12147925125)) (node (lf 171527639580724) (lf 1135012668878323776) (lf 171527639580724) (lf 171527639580724)) (node (lf 15101305037) (lf 8264952087519248678956) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 738668406630473742) (lf 2056315) (lf 2056315))) (node (node (lf 12953313437) (lf 1144021518340046878) (lf 12953313437) (lf 12953313437)) (node (lf 17114325151) (lf 7822203199355556839452) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 1008916279371497518) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 90170356006948) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 137999715860516) (lf 155653)) (node (lf 1286289) (lf 98967322124340) (lf 1286289) (lf 1286289)) (node (lf 1441187619047702584) (lf 6715425576528734748700) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 8265060175009817395246) (lf 15906709733) (lf 15906709733))) (node (node (lf 11208351879) (lf 3547567) (lf 140754334285892) (lf 11208351879)) (node (lf 3154485291) (lf 954868679756480547) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 900815593589293086) (lf 1663115) (lf 1663115)) (node (lf 68726792429645) (lf 963880284305670208) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7527046286980976582794) (lf 3260783) (lf 140754334679156) (lf 7527046286980976582794)) (node (lf 92487031301390908245950482) (lf 963857191340261406) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990909030104334484) (lf 954858789789138990) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 137997836550152) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 117658684096598) (lf 9076545771971115532324) (lf 117110136348821)) (node (lf 1007679) (lf 123158725263456) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 7822239236948668891180) (lf 14832803997) (lf 14832803997)) (node (lf 2056435) (lf 882790748645785614) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1138823) (lf 3473693) (lf 91269867634726) (lf 1138823)) (node (lf 1466531) (lf 138549740724348) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 7822284264148849655836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986864231) (lf 900825490670485556) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004103) (lf 3375437) (lf 140750776918086) (lf 13490004103)) (node (lf 3020201997) (lf 123158725681248) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472097464516) (lf 7084369466302363254814) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590605) (lf 9298167925027583557696) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671497359) (lf 3449251) (lf 8560027917512914272268) (lf 10671497359)) (node (lf 64325255864341) (lf 783720902826508332) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038389123694614) (lf 1008906383364194358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547829) (lf 1130533257969762312) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282224791) (lf 878296495806578716) (lf 8560181053094384680996) (lf 12282224791)) (node (lf 2056363) (lf 1144037460319125600) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1144024268058640428) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529086) (lf 1130494775867523092) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 107762541953080) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1008900880973979692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1468229559387742274) (lf 9298113862040845713436) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1908841) (lf 9298113875234985246772) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3211609) (lf 138004547862616) (lf 2885804043)) (node (lf 1062952877763625100) (lf 1008923970718318659) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783528078) (lf 963880282023968798) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 1144052857240010876) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 85771571191836) (lf 1153012773601722382) (lf 1543675923)) (node (lf 1098981675319459988) (lf 954858788178526254) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827037) (lf 1008918477992099916) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 1130493675819008012) (lf 17114783987) (lf 17114783987))) (node (node (lf 237595) (lf 1134992876326379548) (lf 1153049058962374692) (lf 237595)) (node (lf 16980123837) (lf 783718704608559132) (lf 16980123837) (lf 16980123837)) (node (lf 843843) (lf 6715425586424339398702) (lf 843843) (lf 843843)) (node (lf 17249067233) (lf 1130493676490096662) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1130512371275055172) (lf 1105927)) (node (lf 6715398561535624495238) (lf 109963243708468) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595147913) (lf 1134999475678314526) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241449) (lf 1135017069474971702) (lf 15638241449) (lf 15638241449))) (node (node (lf 112709673787531) (lf 3228003) (lf 1130538761970434152) (lf 112709673787531)) (node (lf 131403384938639) (lf 109961632940060) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610195) (lf 9371954882630858309662) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753462198504) (lf 9372081014206750490710) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10182981046450943836164) (lf 98965710725172) (lf 7231862349700968775702) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 918834389206007862) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321749) (lf 900815594528817196) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 1062934733606715404) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551816850382935736334) (lf 918823944785068062) (lf 140750776631366) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 7527046286976412385308) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 9371765740242601426990) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 1130537656955863062) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3293455) (lf 1062939680268189732) (lf 155655)) (node (lf 15101075613) (lf 13423149091) (lf 15101075613) (lf 15101075613)) (node (lf 614467) (lf 8264952078723155656732) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 9298113871936450363438) (lf 16443613413) (lf 16443613413))) (node (node (lf 13356032135) (lf 3260741) (lf 138001997561926) (lf 13356032135)) (node (lf 11745468587) (lf 1135012667535654947) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 8264925058224903012382) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484331) (lf 7822338327135587500096) (lf 16980484331) (lf 16980484331))) (node (node (lf 25840603750411) (lf 3482023) (lf 74772159856648) (lf 25840603750411)) (node (lf 12282388627) (lf 94569275457580) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 1144009974139043886) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724936101522781798484) (lf 891797947497889800) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 30238650327059) (lf 123154966773827) (lf 90165322645540) (lf 30238650327059)) (node (lf 1548467) (lf 963882480107700300) (lf 1548467) (lf 1548467)) (node (lf 9298167940976408625308) (lf 900825490133614636) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14020088513050675347548) (lf 85221681266702) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1204363) (lf 3408159) (lf 1044926383417786406) (lf 1204363)) (node (lf 10773348923200854310916) (lf 139651064332414) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377215173) (lf 9371810766343270563868) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 8265006135112823734324) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499205) (lf 3260753) (lf 138004279394384) (lf 110510650499205)) (node (lf 90673421238057828838834188) (lf 139651399532611) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 8264961087021922041886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 963882483865796684) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222795) (lf 3391869) (lf 6051198666989325418510) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 109962706681900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 954868685393788992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664330421) (lf 1130537656016338952) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429905047) (lf 819740898585133084) (lf 1153030367264423972) (lf 14429905047)) (node (lf 4362575925) (lf 6420178592157042720796) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 9298077842039919706156) (lf 1843297) (lf 1843297)) (node (lf 141304358953199) (lf 1130512368053829652) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 10402594872) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 819750800632234030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504384708614) (lf 9371909845535072895004) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 197919140266084) (lf 9298167918430513791028) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11476770955) (lf 3359067) (lf 138005219033176) (lf 11476770955)) (node (lf 7449468971) (lf 1144037461594194016) (lf 7449468971) (lf 7449468971)) (node (lf 22549364817) (lf 7822338308443889827870) (lf 22549364817) (lf 22549364817)) (node (lf 17114718443) (lf 8265105227498765598796) (lf 17114718443) (lf 17114718443))) (node (node (lf 10134659219) (lf 11275468835) (lf 6125057704176870785044) (lf 10134659219)) (node (lf 65424767508531) (lf 1144009972528431150) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810587) (lf 1008922876038611028) (lf 1810587) (lf 1810587)) (node (lf 17114783959) (lf 76974068793356) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269907) (lf 92369916772382) (lf 1071947978161979430) (lf 1269907)) (node (lf 12684992669) (lf 109962438344732) (lf 12684992669) (lf 12684992669)) (node (lf 942147) (lf 7822230230848925761582) (lf 942147) (lf 942147)) (node (lf 17249050817) (lf 882787998591647766) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764803079) (lf 3309881) (lf 138001863344196) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 1135006073083625524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 6715389548831227346974) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638012073) (lf 9371864823832450269238) (lf 15638012073) (lf 15638012073))) (node (node (lf 95117487743109) (lf 3178857) (lf 1130534364192292972) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 1008892088102420508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 109962706878508) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181802728) (lf 138004279394331) (lf 17181802728) (lf 17181802728))) (node (node (lf 14295408787) (lf 107214598701110) (lf 8560027923010472411158) (lf 14295408787)) (node (lf 855784546461073558) (lf 1135007171320184886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241820749) (lf 8264925065921484406828) (lf 6241820749) (lf 6241820749)) (node (lf 17248985321) (lf 1130537656284774412) (lf 17248985321) (lf 17248985321))) (node (node (lf 10551960982613777367054) (lf 1008895937332641822) (lf 1108015258624950360) (lf 10551960982613777367054)) (node (lf 12953575599) (lf 9297933718055750565916) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 7896071250339426730030) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 1130494776941264932) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 1130538757407031332) (lf 548875)) (node (lf 1008911880251736208) (lf 112161461657676) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1663171) (lf 7527091322972686172188) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 9371909855430677545006) (lf 16443547813) (lf 16443547813))) (node (node (lf 145136138895364) (lf 3211591) (lf 1130533262130511942) (lf 145136138895364)) (node (lf 15772016811) (lf 1144019866924638272) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 7084360459103108497438) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 9371864829330008408128) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1215997189164187654) (lf 3309941) (lf 6051198665889813790732) (lf 1215997189164187654)) (node (lf 1482805) (lf 105564391735360) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 963869287578779700) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662549) (lf 137997836746760) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447049751) (lf 138551552508028) (lf 140748494667812) (lf 47832447049751)) (node (lf 1564851) (lf 963886878154211412) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 8265006130714777223212) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719085) (lf 1130533258372415502) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3178789) (lf 1071947981182058534) (lf 1597587)) (node (lf 125905692598437) (lf 864785690750451747) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289221) (lf 1008916278163537948) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 954873084245606452) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342585993) (lf 3391829) (lf 138004682096720) (lf 11342585993)) (node (lf 130304812884133) (lf 1008918473160097859) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040681615) (lf 7527136360068471586846) (lf 16040681615) (lf 16040681615)) (node (lf 1648378493627318318) (lf 963886881912307796) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11745353871) (lf 3506557) (lf 7231862345302922264590) (lf 11745353871)) (node (lf 103915996881045) (lf 1008900884195442732) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553853078) (lf 112163609182284) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 65428660084791) (lf 140747891343368) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118209782210711) (lf 109961632309276) (lf 1071946878650286116) (lf 118209782210711)) (node (lf 4094074925) (lf 900806797361922076) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 9298113870836938735660) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099197104318) (lf 1130531059751780372) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 129752774836280) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 918841538044854318) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 774711505488019486) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 7527136373262611120182) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 3318163) (lf 1062977065811017832) (lf 1155085)) (node (lf 7449468943) (lf 1144052856904466556) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 7896161313535881281566) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 9372081008709192351820) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 94568939913260) (lf 738671708118220820) (lf 14161207443)) (node (lf 65424767508503) (lf 918833289694380084) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 1135024765116842070) (lf 1826971) (lf 1826971)) (node (lf 16577650871) (lf 891797947766325260) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020038606868) (lf 783713199668355102) (lf 108857557303352) (lf 10478164998020038606868)) (node (lf 1564735) (lf 1008898685977493532) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 9371756733043346669614) (lf 1925349) (lf 1925349)) (node (lf 2105537) (lf 137998776270870) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 1130533261996294212) (lf 2617434119)) (node (lf 128104447385737) (lf 109964250497078) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 7822194193255813709854) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 9371900852629469298742) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 3309929) (lf 1108015261108060268) (lf 112711552868493)) (node (lf 20401471532) (lf 774706006990356510) (lf 20401471532) (lf 20401471532)) (node (lf 102762974726248130400632852) (lf 1008900885806055468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896979) (lf 698136016694919176) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312389) (lf 13422952483) (lf 9076861016248450646038) (lf 10537312389)) (node (lf 1107989974220062870) (lf 954868683783176256) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241755165) (lf 900818893063749676) (lf 6241755165) (lf 6241755165)) (node (lf 16510779624) (lf 140747891376140) (lf 16510779624) (lf 16510779624))) (node (node (lf 8191210140077751713934) (lf 1135014319085289502) (lf 9076897092324469669996) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 7084333436405832597532) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 918844286823923758) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 1130511269615927332) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 882796796832153638) (lf 1138821)) (node (lf 417827) (lf 117659019796566) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 9297978754052024352796) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 900819993112264756) (lf 7449944167) (lf 7449944167))) (node (node (lf 17716813828) (lf 3342663) (lf 1107994368239648838) (lf 17716813828)) (node (lf 3020251149) (lf 112163609403468) (lf 3020251149) (lf 3020251149)) (node (lf 112713566560397) (lf 7896017198347805163550) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 9371900858127027437632) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956875) (lf 3252619) (lf 738667308461096972) (lf 9731956875)) (node (lf 64324987412517) (lf 117659019640918) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 864791195288076342) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 1044920334828765192) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 711654507528044572) (lf 8560172045895129923620) (lf 10671546515)) (node (lf 1466539) (lf 1008923973939626070) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 954873083708735532) (lf 1843423) (lf 1843423)) (node (lf 9445872513899808129212) (lf 140754333843470) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1130538757541249062) (lf 1409359877)) (node (lf 99517413499013) (lf 109964250415148) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 8265060165114212745244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1144024268595511348) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454313395251101828) (lf 3408215) (lf 17181925456) (lf 7379454313395251101828)) (node (lf 1062952877763674276) (lf 1008922871206674499) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845455) (lf 9298023791147809767454) (lf 16040845455) (lf 16040845455)) (node (lf 1958123) (lf 1008923977697722454) (lf 1958123) (lf 1958123))) (node (node (lf 9731956873) (lf 3408255) (lf 8560027918612425900046) (lf 9731956873)) (node (lf 1098981675319574692) (lf 819750799357165614) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 189121973370964) (lf 138551888248956) (lf 189121973370964) (lf 189121973370964)) (node (lf 13798732086116386390070) (lf 698139315498287116) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1237129) (lf 954870333855924252) (lf 1044925280483475492) (lf 1237129)) (node (lf 8389107757) (lf 8264852999531353325596) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 9371909854331165917228) (lf 942181) (lf 942181)) (node (lf 141304359002305) (lf 1130537656821645332) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 138005219033144) (lf 11074183301)) (node (lf 100616656707719) (lf 1135002774548742190) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503777927) (lf 109962438361118) (lf 15503777927) (lf 15503777927)) (node (lf 1908965) (lf 9298023804341949300790) (lf 1908965) (lf 1908965))) (node (node (lf 42333143932933) (lf 3514795) (lf 1099005862830047336) (lf 42333143932933)) (node (lf 131403384971431) (lf 783712106733486108) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 8265105202209998159902) (lf 14430134419) (lf 14430134419)) (node (lf 17248936173) (lf 9371954912317672259668) (lf 17248936173) (lf 17248936173))) (node (node (lf 46731190509587) (lf 95667175841838) (lf 1153049057888632852) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 1135006071808557108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 1144052855092527228) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 85221547114508) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14832345229) (lf 864780749256523806) (lf 1153030369411907652) (lf 14832345229)) (node (lf 8523358271) (lf 6641602571436743295004) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 7822239238048180518958) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1062934734277804054) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 1107993268728021060) (lf 10134560903)) (node (lf 1044928033423917192) (lf 1144014369366499382) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679563) (lf 9371720695450234617886) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 9371954895824997842998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552966797) (lf 3309933) (lf 140754334613612) (lf 112711552966797)) (node (lf 3557187603) (lf 864777999537930270) (lf 3557187603) (lf 3557187603)) (node (lf 134705007206597) (lf 819750800967778350) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 1130493675550572552) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 112163273441356) (lf 747687703466000420) (lf 14295408773)) (node (lf 171528109367350) (lf 1144019868133081152) (lf 171528109367350) (lf 171528109367350)) (node (lf 16980386013) (lf 9297969755648862617644) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 738675560569667598) (lf 1024123) (lf 1024123))) (node (node (lf 15100797085) (lf 94569275613228) (lf 15100797085) (lf 15100797085)) (node (lf 9371810785588483047582) (lf 7895990175650529263644) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693605) (lf 1135017068938100782) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 90168208523300) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 1044925283906158628) (lf 286725)) (node (lf 1581213) (lf 107214464679988) (lf 1581213) (lf 1581213)) (node (lf 140750441922748) (lf 7084360458003596869660) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 9298077843139431333934) (lf 16443580645) (lf 16443580645))) (node (node (lf 13355835527) (lf 3178821) (lf 108862053679174) (lf 13355835527)) (node (lf 3020251147) (lf 954868679756505152) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 7527055295275178770462) (lf 1679437) (lf 1679437)) (node (lf 68726792429613) (lf 1008916280579457088) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 140753998143606) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 1008893187614048286) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 963865989043896366) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415253) (lf 882790748243132424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283269) (lf 117657408553027) (lf 1153012775078117412) (lf 117110136283269)) (node (lf 417835) (lf 138551888052348) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 8264961094718503436332) (lf 16980353229) (lf 16980353229)) (node (lf 2056427) (lf 1130511268139532302) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1204359) (lf 3490077) (lf 137999850012710) (lf 1204359)) (node (lf 1351717) (lf 138551552704636) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 7896071240443822080028) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927751) (lf 7527136372163099492404) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261111943) (lf 3178833) (lf 140754334302278) (lf 110512261111943)) (node (lf 7315234853) (lf 138551887888419) (lf 7315234853) (lf 7315234853)) (node (lf 990904631520952460) (lf 7527091324072197799966) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590573) (lf 9371954901322555981888) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745239183) (lf 3187075) (lf 140746884055052) (lf 11745239183)) (node (lf 64324987297813) (lf 810742500590780460) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 1135007172930797622) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443416757) (lf 1071941932593037320) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429708439) (lf 783715955829489692) (lf 8707755005684329529380) (lf 14429708439)) (node (lf 2056347) (lf 1144052853481914492) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 7822338316140471222316) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 137998641856532) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 138001863180344) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 1135014320024813612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1468220762288046086) (lf 9371900838335818137628) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 197919140266084) (lf 9371900851529957670964) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 5033287691) (lf 3277145) (lf 130852286480472) (lf 5033287691)) (node (lf 1433647) (lf 1135024762163740739) (lf 1433647) (lf 1433647)) (node (lf 130856783495310) (lf 1008916278297755678) (lf 130856783495310) (lf 130856783495310)) (node (lf 2089199) (lf 8265096220299510841420) (lf 2089199) (lf 2089199))) (node (node (lf 3422724115) (lf 107212853870620) (lf 9076861011850404134926) (lf 3422724115)) (node (lf 1499191) (lf 963865987433283630) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 1135019267558703180) (lf 1810643) (lf 1810643)) (node (lf 16577880279) (lf 747682759690207244) (lf 16577880279) (lf 16577880279))) (node (node (lf 253979) (lf 1135014318951071772) (lf 9076861023945032040484) (lf 253979)) (node (lf 12685058221) (lf 810740302372831260) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 7084360467899201519662) (lf 843811) (lf 843811)) (node (lf 17249067201) (lf 747682760361295894) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1006706695) (lf 3178809) (lf 107762542051396) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 109964250480692) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595131529) (lf 1144006674933071902) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908937) (lf 7822338321638029361206) (lf 1908937) (lf 1908937))) (node (node (lf 95118293049483) (lf 3260771) (lf 140753058619496) (lf 95118293049483)) (node (lf 855780147877691534) (lf 918820095554846748) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972369429) (lf 9372080983420424912926) (lf 48933972369429) (lf 48933972369429)) (node (lf 15973843176) (lf 9372081019704308629600) (lf 15973843176) (lf 15973843176))) (node (node (lf 10182981059645083369476) (lf 107214464483380) (lf 7305649325995941199894) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 954863186225037366) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 7527055302971760164908) (lf 6510321741) (lf 6510321741)) (node (lf 17249001717) (lf 1130533258238197772) (lf 17249001717) (lf 17249001717))) (node (node (lf 10551960965571011592206) (lf 918821190502998046) (lf 9076861042636729712710) (lf 10551960965571011592206)) (node (lf 8523341871) (lf 7822194192156302082076) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 900825490267832366) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 1130538756467507222) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3326223) (lf 1130533259848810532) (lf 548871)) (node (lf 1581201) (lf 13423149219) (lf 1581201) (lf 1581201)) (node (lf 680003) (lf 9371756723147742019612) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 9371900848231422787630) (lf 15906676933) (lf 15906676933))) (node (node (lf 7305658333200028598407) (lf 3293509) (lf 1044943975603830854) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 1135012670153392192) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710733) (lf 9297942726354516951070) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726093) (lf 7896125303430559924288) (lf 15906726093) (lf 15906726093))) (node (node (lf 25840603750407) (lf 3178869) (lf 891787498916200456) (lf 25840603750407)) (node (lf 16308953267) (lf 95668787085358) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 109963243749428) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798452) (lf 891787501265010696) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47830836371475) (lf 123158389719136) (lf 90165859516452) (lf 47830836371475)) (node (lf 1548459) (lf 1008918476381487180) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 7527136367765052981292) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 1044920335231418382) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335435) (lf 3440927) (lf 1130531060959739942) (lf 1335435)) (node (lf 10773348927598900822020) (lf 783720904101576748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111478853765) (lf 918844285615964188) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 9298023803242437673012) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520453) (lf 3342673) (lf 129752774836304) (lf 11342520453)) (node (lf 95119232770189) (lf 139651400097918) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 9297978755151535980574) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 1008918480139583564) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 3416479) (lf 6051207674188580175886) (lf 96217938911367)) (node (lf 93091568025196665124454420) (lf 918828891647868972) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999917328870719638) (lf 963875884648546368) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298262528114529304756) (lf 1107970729612066824) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171532435) (lf 878301993364799516) (lf 90165859713060) (lf 118208171532435)) (node (lf 4362575917) (lf 6641539521041959993372) (lf 4362575917) (lf 4362575917)) (node (lf 53332690018385) (lf 9371864818334892130348) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099734106334) (lf 137998642053140) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 16845045816) (lf 9463472261)) (node (lf 10847144912193109418018) (lf 864786790262095907) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14430052551) (lf 9298167905236374257692) (lf 14430052551) (lf 14430052551)) (node (lf 24160051302) (lf 9371954894725486215220) (lf 24160051302) (lf 24160051302))) (node (node (lf 11476787339) (lf 3391835) (lf 17181139032) (lf 11476787339)) (node (lf 4228243495) (lf 1144037459110920259) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8265060166213724373022) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 9298122895628379537484) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013707411) (lf 11275624592) (lf 738671706507608084) (lf 12013707411)) (node (lf 34638441930775) (lf 819754097892048948) (lf 34638441930775) (lf 34638441930775)) (node (lf 1827027) (lf 1135023665605214292) (lf 1827027) (lf 1827027)) (node (lf 17114783927) (lf 137998104985612) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 92369580482590) (lf 9076861025044543668262) (lf 1269899)) (node (lf 16980091053) (lf 918826693429919772) (lf 16980091053) (lf 16980091053)) (node (lf 548899) (lf 7896017207143898185774) (lf 548899) (lf 548899)) (node (lf 17249050849) (lf 1130511268676403222) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1543626759) (lf 3326265) (lf 1044942876092203076) (lf 1543626759)) (node (lf 92919941079177) (lf 1135006070465912884) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 7084324430306089467934) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 7896161326730020814902) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3211625) (lf 1099008061853302892) (lf 112709673787525)) (node (lf 1071961176664227982) (lf 1134992877669023772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 918828893258481708) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 17181139067) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626131) (lf 105564056191040) (lf 9076536757075279380502) (lf 99516339626131)) (node (lf 1107989974220161190) (lf 1144014370574942262) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369941) (lf 9297942734051098345516) (lf 8389369941) (lf 8389369941)) (node (lf 140753999134952) (lf 1107970729880502284) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10671546511) (lf 1008893184392585246) (lf 140753326932056) (lf 10671546511)) (node (lf 17114341567) (lf 9371720694350722990108) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8265006131814288850990) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 90170355810340) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 3162391) (lf 140748495478820) (lf 548883)) (node (lf 303139) (lf 112163273637964) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 7822239228152575868956) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9298167915131978907694) (lf 15369543845) (lf 15369543845))) (node (node (lf 145136138895364) (lf 3227975) (lf 1071965573368102982) (lf 145136138895364)) (node (lf 8633859947400709554314) (lf 1144021520621748288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 900818892124225566) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 7896161332227578953792) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1215997190170861578) (lf 3342709) (lf 1153002877862707212) (lf 1215997190170861578)) (node (lf 31339638579237) (lf 13423149200) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 1008905283852566580) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 85221278679048) (lf 16443662517) (lf 16443662517))) (node (node (lf 10256777031044682629126) (lf 139648916652158) (lf 7305793448880598712356) (lf 10256777031044682629126)) (node (lf 1564843) (lf 1008922874427998292) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 9298023798844391161900) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131228) (lf 1071941932995690510) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 1130534359494672422) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 878307491996762156) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311429) (lf 1135017067730141212) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257831) (lf 963880283500363828) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490069641) (lf 3424597) (lf 138005084799056) (lf 13490069641)) (node (lf 130303739076749) (lf 1008918479804039244) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845511) (lf 7822284265248361283614) (lf 16040845511) (lf 16040845511)) (node (lf 1648386740300103726) (lf 1008922878186094676) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 7305649321597894688782) (lf 6420178585566483398790)) (node (lf 134702859460773) (lf 1135001673762045996) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 116561655693396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 140746616168456) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7896026205551422750854) (lf 109964250284060) (lf 1098968476817162276) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 7526983236581629083676) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 9371900847131911159852) (lf 140752589668572) (lf 140752589668572)) (node (lf 9408965512754617893054) (lf 1062934734143586324) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 138004547862584) (lf 10000375941)) (node (lf 100617059377319) (lf 1008901984982138926) (lf 100617059377319) (lf 100617059377319)) (node (lf 118210990497927) (lf 783718704742776862) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257833) (lf 7822284278442500816950) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957888523) (lf 3375457) (lf 1130533264412213352) (lf 24740957888523)) (node (lf 61026049810471) (lf 711654512695427100) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309199059) (lf 8265096195010743402526) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 8265105231896812109908) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 94567664214060) (lf 738671708655091732) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 954862086713409588) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728715) (lf 1144031964371599446) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 1130512367516958732) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164998020038606860) (lf 878297595452440606) (lf 17180590136) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 1134999475544096796) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 7084369475098456277038) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 137998776336406) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3522875) (lf 1071964473856475204) (lf 4764917767)) (node (lf 92919873962120) (lf 954863182198366262) (lf 92919873962120) (lf 92919873962120)) (node (lf 7181279307) (lf 7895981169550786134046) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 8265105215404137693238) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049477) (lf 3342697) (lf 1108015258960576620) (lf 95118293049477)) (node (lf 20401618990) (lf 783713206245113886) (lf 20401618990) (lf 20401618990)) (node (lf 102762974726246480931749908) (lf 1135001675372658732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 698139315229851656) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147990677) (lf 13422952515) (lf 747687701855387684) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 963875883037933632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 7527082324569524437036) (lf 8389369885) (lf 8389369885)) (node (lf 17181884648) (lf 140746884603916) (lf 17181884648) (lf 17181884648))) (node (node (lf 1302685) (lf 1144003926154002462) (lf 1153056760375722092) (lf 1302685)) (node (lf 12819226783) (lf 900815593455075356) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 954873083842953262) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 891802896575283236) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1130511269750145062) (lf 1204357)) (node (lf 1351843) (lf 117660831776854) (lf 1351843) (lf 1351843)) (node (lf 11953940565911115702338) (lf 9371765730346996776988) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986815079) (lf 7822239241346715402292) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907719) (lf 3162443) (lf 1130538759688732742) (lf 9731907719)) (node (lf 7315234859) (lf 116561655914580) (lf 7315234859) (lf 7315234859)) (node (lf 130306960629957) (lf 8264952079822667284510) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484301) (lf 8265105220901695832128) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387271) (lf 3277175) (lf 7305649320498383061004) (lf 96216999387271)) (node (lf 64324987412501) (lf 123156577779808) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151174) (lf 109963377967158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549845) (lf 1044909888595886088) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282159251) (lf 878288799225069596) (lf 9076680879959936892964) (lf 12282159251)) (node (lf 1466523) (lf 1135024763506229334) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 963880282963492908) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 1130485979774369812) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 140748629696550) (lf 2483101701)) (node (lf 125906229502117) (lf 918828892922937388) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 9298077833243826683932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 7822338320538517733428) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3424599) (lf 127553751547992) (lf 1138699)) (node (lf 1062944631225090188) (lf 1135023662652096579) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528134) (lf 9371810767442782191646) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040943791) (lf 1135024767264325718) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 3441023) (lf 8781388847497343172622) (lf 9731940489)) (node (lf 1098981675319574676) (lf 864786795630952494) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 189122443157590) (lf 139651399876734) (lf 189122443157590) (lf 189122443157590)) (node (lf 13798732086116386258998) (lf 1130484879725854732) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1220745) (lf 963856087936163868) (lf 1107975676206186532) (lf 1220745)) (node (lf 8389107741) (lf 9297870667660967264284) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 9298167914032467279916) (lf 827459) (lf 827459)) (node (lf 2105599) (lf 1130538756333289492) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 17180876856) (lf 13221666949)) (node (lf 127005875314855) (lf 1144021519413788718) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 954855490583167006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 9371810780636921724982) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217805837) (lf 3539297) (lf 1130537662458789992) (lf 42334217805837)) (node (lf 131403384971407) (lf 810733704497758236) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 9298122870339612098590) (lf 16309182611) (lf 16309182611)) (node (lf 17248936169) (lf 9372081013107238862932) (lf 17248936169) (lf 17248936169))) (node (node (lf 29139004465157) (lf 107214061830190) (lf 9076861015148939018260) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 1144013271063314484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 6641611587432091074604) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 137998105247756) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 103914386137229) (lf 864777994370547742) (lf 107758045757508) (lf 103914386137229)) (node (lf 4228309039) (lf 6715389547731715719196) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 7896026214343152943150) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 1130533258909286422) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 1130538759554515012) (lf 11208302727)) (node (lf 127554691580040) (lf 109964048228416) (lf 127554691580040) (lf 127554691580040)) (node (lf 15772262603) (lf 6641611579735509680158) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 9372080996614564446262) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 3162479) (lf 1108016360619688046) (lf 6346382602072256233604)) (node (lf 7717953587) (lf 109961767157790) (lf 7717953587) (lf 7717953587)) (node (lf 121510330671253) (lf 864786797241565230) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 747682759421771784) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295670933) (lf 116557896908835) (lf 747687704002871332) (lf 14295670933)) (node (lf 171528109367348) (lf 112163608985676) (lf 171528109367348) (lf 171528109367348)) (node (lf 15101304989) (lf 9371756731943835041836) (lf 15101304989) (lf 15101304989)) (node (lf 1040507) (lf 738668412469018638) (lf 1040507) (lf 1040507))) (node (node (lf 1302673) (lf 94569274826796) (lf 1302673) (lf 1302673)) (node (lf 1581121) (lf 8264925057125391384604) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1144024268192858158) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 137999715794980) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p41693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b48d7809b100221e444e937b26f246e29bdc40b0c56145422553798ed646ea9a4c62306a24d249739370a6ef21e444e537591aa211a9b9c2ab110d4dc62f8864ca6df4dac326536d8c9a4bec9b5d2cb11d94da601e81b922a94d9e1698250a6cb10242ff84eb08494d864008879113a4bea96cc40b088d14d6209846325b114ce299854f0a694a7e2c983dd2535244626a8530918f46bc20980810176190c22f850f044219149b0853d118a231c4618929120e249c48888f3102e4a4c8da84bb0da244e40df9155253e45a4037814503320d548dc9363236e17cc19287110b8619329b1c6f70c2617b29b0c0bb015e104c271843f0c2646dc277935f837e45529aec4ed08494d669a993550331484e2089212800b246440b861f26b21d042de864d11ea23543ff80690332001404c535b808202629acc519235d4d5e02b81db26194d561a28898a6a718ac28e844aa6a34ca403688f501324d3e46a87fe86eb18fc040845e86e70dcc1ca8374a69b013c09c9318a69701bc0608018a57f085c95f534984324d029a3c21906a6094c973864ea68b210c405c91d10154d0e10c825125e74bcc04c53418c4601d4129533f843205141a88253267b066499dc845068b241c40d4187846e061c1a0c345071a0d0299cc1c70efe164c1f487a7240e07a299bc5a1089e14b2927c08d249d4cd60d385a50a614cce0bc85850a0d4cc62d386c70f5d49661fc9258a65f4cbc71783bd1ae54cbe1d983ad075e35f240ac74f10294cb623e84c0921b24cc427c90d109d4cae26384bf01a204da994c6210c994c9e30b8248a64b13ec2b05323819603fa136c3f307ee09b2990c3f106d94c7e43c88f68557249c44992fa845b085c02282ab04594c760c2833ea637032c09b53198196040a98bc221262b19041365313882215e42bd8440a623250c43bc389110a21da49fc35f127e21964928864a61f0af4162828f02014c360658100a617073c0e48100a613135c381530792522442982c223051e00da981c06d25c54c061a98252a5ff00a42f652fd8c5e4bee2058448a5f3102c03c844aa5ef088431e85eca5eb094c979c8830fed4bc604b8837906e4bbe49487f8a5db23c442ac91d10a94bae32592e984a24b9e44188eca5cb249c42852e38816112404b92e191264b7e49387f6a5bb416c1908fbca5b724c445bc925116d4b6602a843ea5af17b43c286fd0ac14b5602f843e925b006441a89270fad1fb649687ed25a723642d952d1876210123c6c5690f194b3e2048422a59b102c22252cb924e224a964c54d0abe129a963c3531a3d4b1610b822c8f1b1df43c652c18f0a4b02961c4090bea108a960c6f90ac14afe19085f7009208ba95ec5f50c994aee1bd883f124e219a95cc28d019e04da95bc72d0f3504262d583fb0f690416082801d02114ad62c08427094d4ace3c185a30ec21eca958c6670dd94abe1de86890f214ab646d88dd11014aae1f787b48a47148c954c7ef105d4a9e0e285b309de07523cec5870f394a9624187870b4e1b343da83970cf94a8e3c0879b0f3a1bdc30685eca543017c21d47dd80321f743ed529f837a0a0294ec7830e8a1ecc2a78702a53716d43d492999272235a94bc3f90f6d4a5630484388ffb027429e92710ff94a4e30e864ea52317dc116481587ea1ec23f3c7e710294a3e27c84fd0ac14a362d682148fc7033c16d81368fb3219c43587d90fc62464479928b8e8216f43265289861e0ea2943c58109554a163938774a5070c1c1b75281907a21a293fc7e3118e14f23dbc7830f6d49f6483886aa4f7104410f8061006d49e6307849f088149162c085609f3349dc326400d801a000492248119252204247fc92711fd3e5e7cc8f970ac149de41e88eea4eb185c030843c911f2354447524582ce491429e483d925220da3f5c7eb1079034e0e780d2a4e723cc938c907118d49be23e84a6a4c300b40db482ba4c220aa936c6af05d91fd641587f511ae16d2935c78304da18f432087b6a4d31904135526781a600da932c22104d9498e09a82eca4c324ec46b4171830605c401b525f82da05f401b525d851a0bb292dc5810a0949663c185a70db21ed292bc2210c8609b292ac88b100b24744024813920e204a47dc91d11f549169228810a4a71e043ce525192522222927c64304d522ee49d88baa49b208446c484d925e213245fd20d11b11fbe3f788bea483490465f8207178149061009240a497223c46a883aa49319b423952478a7a2224922c9291189490e4308925104549060fb8c2c8f631e0c3d8523f911224a4477523d851a0ba291dc7f1126948e606a867f245d48de0c384350a1948d649c892aa4670ddc178c39d05e148c61118225075148be14682c0a45b0e3c174522b8f020f3c355879ea42b1df490a5229a42e1012913c87d104324bc410522584620f1c15d522390fa217e497885ea443105420b8560a43f05643828506a43b0c1c90dc28d078e0ea290cc1c50aee075290bd20d10f948562bb878ea427184c21f4883924e20fa3f9c7f3110523863ec88e10ba148460a68036a41f1354283520d925e24b2905c87b241324ec4155207928220c646e8830927324ec49c520581aa0b02901c3c70579480649c893b10f51fc63f88826a3ff07142b583b103a947f60e3859507b607a28fdc67d074615828fcc483097d) (q (ReplayFast.packedGroup 6 0x4b401b47fd829a022c06687fd2372187c9b4934722f94da602f84130442190c1348037058e02fc096809b22724b7e9e187f68ffb4f8c8be87fd26d202623fec0cd10021ffc43c88d511ee211c94993e10ff9001606693e922fa088492793cf068e46e404d92df00094fa603493e901994f3e31f80cd04420234134809b100221e447b9293279d4fbe066864522160a0422491550382022c9f7806b00ce45f489c82210c8609a417291b527e74a4c9f8c8f511aa1ffc04d53ef811600f4066809910021ffc43c88d511ee211c94991b50c7612ec89c93e122fa4fb611086cb04d14f968d7910b231a033432282810892104c69c93ed22d2022c0dc845f22aa190c01e917d00d64f929f6c413019a146403491b90c7e117c04693eba2fa4fa631192f4a7cf145c225536784324d9a9f2c413019a026440087ff10f2235447b884725264f948da863b08bd4f96066808d010e45f49f09138a7c708841b5924ea7c3188c9c153df8bea4f7630e864a88934684885806d019a188420593d308914f6e91f9328a7b3187c325531f90024c7c32553d7a63e20029eac6d9252d4f4e449892727a31fdc04d53cf8d9646d29e6c7ff05ea235442b53cb9092174443c88eaa79312e42b053c78826022c295845ea78b01d499f529f8b02141a2e4c0110229170e35a85c90e810df62e1929f06f94a6e2c9929a91f324a447c44c788fa1582261c4c30aa2131a95dc353257602729e1c115100f249c4034903923a240a9e0c2a90bf6125c9d05385907e0bd299ec3590a3a4cf49c351b18d6a212443c890a90e302fc08a4447927621c41c440cda3620334223808722720204885808d22fa019404d87ff11aa211c9c186292709111e22380cca77f0514276804b02cd4e0e10c9382a73316742db4447a342111c03f807d00ca45f4317918d22d2102c9cc53bd90f22072977c5b925f5111e88591a100ca111c044917d0372455401e92eea6b314741aa9358888f45a403291a1221646bc28b840b088d499e8aa918d236e0d0419284f11a25111e04d8447100114361a89386819b033488591b10a1a18d4209846508be499c9de918d035a4ebc8be86651a3d4ebe110924ea4cf4ef431a8465037e104c22f918d24ce45f42e38665275e2d8a933c41308be45548d785a11ff60884134924f07e21d541b88531073a0c342ab84d524ce02f45c0805509da4662933c0a9027e04f493353bda31a18d4209846508be09cc8be8665037a09cc2e393bb816a2d8a2e3c75506e51436066910b236206f42e345098a12151c28653b989da012c29e88c5119224a446a8889124210942de8740a74b01e49d251b380f246cc04e53b7864a2d4a2e3d1a122d2171c8d78517231a119c8cc8077277245f41a893b6a773171c8d09169235e145c23391990cb219b403b822104d60d1c9dbd35f2697051427681990a7a207443c88ca8b8f45a48d085c722fa46341a8862f00ee102c8d7851708962264483881b224306640a2935e8b8f18dc139822104d645a48d091af0a2e1f6c5c191690c6e09cc110826b068e171a3edc7550a65171e03b840b037e04fc09e91af22aa448489c8517028a010c0cc8819103624a448387db11324d2c2e3844a84ab18bc03c821908160304168934b0fd21f943ed887911aa24a444e88471012112c12a819502214ed6208843ea76704544058896a763155c2a8852ca7330d448d785172732112a9d7d17d027a44e41688d1f1a024b9699083f1073a0b9a41fd2e5107d4eb602584ed028a10940cc8887102f249c40b53ab86aa1d029d4c35104a54e9e2ab852ca72f104402d9396a74b4dec9ba809ca74711f4262409d84320272332c35306a219948dc53a18cde1a2a9cfc1450331484602b9210a73b13642b0539b88160d649a99399a70e4dd69ba889aa72f128c21e537d80d202629bbc4a1093a158296ac5a10ac146ce9be88488e7f189c97d4447a6ee111a066d1b1019a4b5439f91b2a72b01b497d53938e8a17b296ac5f925a94e46036937a86cb0d941b483a8a71f16e4981538d90024e2e43c892291c724a447185d0a6ff08841354919924e24629bcc7f901294c0603692efa6fe025296ad1b70eda46ea3fed1b5097644e23a1c21900d6027631693008137026c000809c819b46c4066873f8dc246ea066d1b126f203348be806b01361ffc46a884700d608648dd86df236a18a49b346658a5645a2066d18d044246cc8d786350826033492786650cda117c287873f000200e4020809b2332200421f887909c6232c29e473f8ffa138c8dd876d236e13ac277919925aa45520efc8211059066e14a83a8819b46bc110863508260d1c0cd916906c60d9c066919908c2077a066c041019a0274211d2ef1111077e20981ad08bd03367ff8ffb08120104212842309da0274271849722aa1ffc890814d11aa015c436803706f6033418a83a903be06220cdc347235e01a404d87f910021ffc3fb892910f2235449388891196248c436881706fa4e2c8dc85190a7a14fc0cd85650b2a0f6c9c691ba8b871d0c2e1873ea71b3ff43b691b70de21d0439f862525354e2e31a84130eaa1da422f91b708c246649c4c04126c94de69bc91b0a70f08643178252a70b4e148da52f584320d4497a809aa70b1b7c8dd538385a209429c0c06d01364dfe400937d90f2227497e5379a342) (ReplayFast.packedGroup 6 0x124c961526b8ef21bdc3bb5269888a44ec8fd917ea37746ec8cc52678be619428d3c487092612548cb91a70c1e10f292bc54f0aae1302927c3f106dd48de2428036a45704549a28250a42b01cc8fdd1990c5e0b448ddc89d252e09428dcc63d04d124a62a28928a217204c00c493b8c86117a497c63508bd24a62a484c0924f15ac9534925a442442a462c4631189247e3119346923b01ac9a1481b8c46206a461c6231185241e31193e291d701e499e48e9844249aa473c78723f52396035938291bb10449b148db80f24e6a46ac40b26a5143603c850c91a7085c94848d18efa4aba467c781256d22162c0923683ab07140ea41e5838e07920f5c1c703d51e4e3be87928457085c1154229842e08a2117c217045d075e0e281d683b307140ec41d3838a074a20fc409083d1086204842083d3071c0f441e7838e079a126c2190499094610c8250849f086412747a58efe1e923d5c77f0f551e9e3bf87a68f471dfc3d1478f8efa1e3a226c40b08991e463be87908f531dfc3d44833910a20ca414c885105121d646e887490f3237446d47e990f21fa2437c87910dd203e43c880e900321e440044d391aa134a42dc8d510b51f9646a87e491932354464489b91aa226a406c8d510192186492886090e724bc4394859925e216244fc93b113d1f8648387e0919b241c48f447b923a11ea455c91d1155212e494884a851724a414548039252200a42ec92710b91f5e49387d68ba323ac2e848b191d21742451c8e70ba1228647285d08a87234c2a1489f919a150a43ac8d10a8521ce467854289a722c4269447b914211ea42ec89f08f5216e451847a871321d41c4485990e60e22182c85d0609212e42c83048fc3216c182428b90960a2a00cc7e100311f7e3ef80188faf1f5c00c47e58fca00623f4c7e900311cfe039873ea36f01e49c3437588260dd2136c22104d946d610f9326a35f1e14984422d8bfa08b28d0c7832661466603c92fc8f3b1e043ce518d88224a828bec783255545a62089278a273104494a47e3810a1f8a0abc1cd02ad1c0e3c28702852f088c14b47af8f061eba3d9c7830f651ed63c187b484d3088413442678442099a0f0c1c903c1092610f8248848f087c1234245843e0912132c22104c910ee208843a88831044220467d8f0e19f23cdc7810f351e663c087988f2f1e043cb445f8826117a189c2250625138620b84e08487087c12141f5839607d23cfc7810f3d44861df9214887b104421e4439882210e27ffc08924d13fee2d393d491ef18fc9e348cb87ea4aca084c78302112226046925690d7104493a45bb8b0e48aa222c07300f244c21bec39d072e0dba162c62108164dbc222426b833a00da066c6490b761ad2002c005037a0332129c62304324f3c12940cda35e22248b4826b00de44e403b91a106fa190c002807f058a12ec8da841308be16848c680cd0c3a3fec0028fff267e466446291b70be61924479890710d60dec192935e911346348b4826b00ee46841be82c506aa22248dc42c5a2d209ac03b91a100de44e425d91b522d209ac03b91a1000a118c8cc933f235d0afe15f838f0589231e2a484c4918b015420986130a6a10f427e84f9098d212636586e6903b01d410c939f26764d021bed16922fa01d4135d1af22d209ac2098005019a46341be917d0432188c1a89341109221e446588f7257a19348cc85ef08c614d4271853d0a1e14641ba91b886fb09ac3219169231a033400280810826493c22f850f111246e41aa837d10f2207489048898c860014040841308be143c066918d0eaa4ebc92b88c7233246bc066800523761d9c8db84eb0a7a23144948889264a4d7a927c0cd04d608848d79169000a02ec231924f23320d1c20491bb26b246640028767037e14249335359a372187c28c93b926bd4cfe06680050c3a4f9c9af532580964c92975c05508d14ba63079396a43b0fc490e4827904e0e2446e8874a52f21e4424426b800a06fc1355155890212aa461c21925260b4c974489388fa12aa40dc21905a64baa225c67523f110fe2d1929684d7455406691a10c4246348d7826b22fa4fa499f426ba34203348c691af22aa18842058005044201fc9f49169028a145c9ac844b2372224c44c8641124e241c461881b0a7a4e7c27184ef09da0d1c8db919904d6184c2088055017610fa9f4c1bd00094cfe8b48517267d4f9e02592bd247e4c929f2c74127174e2c40e53e3813a4f3e973864ca4d308841b59268a6b3102c9ac53a98fba22529b0c5a926bb11f425f48b5925e22d2992c4090bea4d7298ac5171a714a2e20593e6a2174b042b0815509c13ff60a8856090db13fc992437d8c3e0df2212c40908491ffe10c82528ffb086431193a88fb318849b04665811208841b593148893188497d437d91ee248c9454005a21646bc002850f0892468406686451ffa463414087fd22d214ac8dc87d9275e45f40358665013a212443c837c8fb346343fe81ad22d10df630f87d9119623dc491853d0a7e4a4c2b2837c8ffb033403493eb0a1e11248d08221249e026c1a380cd0a1e3ff440087ff10f2235446588f7124621b429e853f252615941be875523711126066840b0c4201b49e9844a800b112420980cd221619148c6828127ca11cc9f7805f000a45a4045814d0ffa01ac033917d22720884321826926d3))) (q (ReplayFast.packedGroup 6 0x22ac26680b7235a468c06180bb037e06f458e91670a7224a492b837516361d9c283516586b2463c9d7807f0c8609a41f8841322c945e614a85eca2cb0d6403f826906b201fc0df8221018602c40de86cb05da0e74149803702ae04662a785570989045e08c800b022d458e9659162a29b15542af84c0a2370b5435a51158a021102222c5a903e90d661ac913b06b206f489791310186445489b862f088a145c226889d252e1434899511588ca118c89d913d226a188c95e88ef24a24c940df912c9d5b17ec06080470552038492a92ce86b3463c06180b7037a06fc1ac846508ce3ab488d9115229a45fc8bc84ed0a2e466a88ad2151d5b030c8c781bd037e0d6423280b722f6462c8b391a306a246b43b5916486b302dc1ac8443222a49a428b8b1c86b30d648a6917f230245ec327846311de45e4928932486b301c405b9185233a118c7568358a30b46148de519da30a46928cdcb951252495c282519789224b0a0cbc1970995464e2768420a32311f4252516586e60dd45b4515b87ea0ea28a8d2711131452e3078440a23f01d43fe481d913e207a1acc81d233a470c8b6911f22b20d649a5481d8c4620742fa93e704a6452c1ac915a903b45948cf915106b2146440e4ead80e23ab40df919d22b213b458d85090ece4712756c64f11da220c0df86231d5a1ff48b293e72295463e05d80c2a3134acc9505185a542220c328517191da4b2c8cc4eada322188c756516fa64a49448b5c8ef0c9d458e47692bca2c319d446e51578bea094a8a9c6cb0dd1453e0b98156a24b17cc3265123808e49d22ffc5ff0849447e8de85192385202640481148227044c08a511980aa182421e4f7f8d96130a75ac2d12455030e75a80c3009e06f488c8f7f225e44ec89b851700ee06fc09f912d154244cc89883510c5e4e7c9aa844c9eff446475a80c3009e06f409f8aa1223e446c7bf9268a23f462c8b3917b06a20b445b192e51681446e03991fb22c1446675a81bd223244bc89e913b226e188428b80772236113288cceb50186013c0de8005037e04fc88c8073223e3dfc8de862125f6225c96588ab11da132c95e864b090e466c2f7843ca23f45b4310911da5f6446e9b5864ea233459c8d291a322a6462c32788ef170649441ba9325232e4ba4376876706824edc8d45115a2c201c48fd9166a227145c9e24f7f8a2e2e0a7bdc899068a4e7a75ac081127624bc061804f027e09e405e4eada312453c8c893e7231d2a86139807f017925d61108036920f088431e937f006e22b618681568fbf16e4967411390161f7a061c0c3037a00140899113226a44bc89d8493223644dc28b8ead037e44b42768eb50b6316042d7c5050aae129a089c1bf02264cc400280c3037a24a492b850524de16bc8d1919b224645ac8ab840b00e6011c0608493028a2a649a045af837e4cc42d885af0a2e2e0c28b80b51a7116be8cb911f0b5e454a2d8d11922ca452c2d7c49309da3aaa089c005037a030c08985af00de06fc261892924ae14142d891a3233646f4891804724ea18849b945b18b5e16c428b8b83016a027c1089115108318f49f645b1837e465c4209153015213b45c045afa23245b48b391650c4201cc023937324e90dd628b85192355065e455888a8227030c0de808106ea24ec0df8373032e01bc2d7919b237a46fc8bf8113231d16be03785af238646041ac88ac8b5f16c48c4914f232645dc20485f506b216ba2d8c34f22f245348c284090bea0d542d7c51927590d3e1a893bb1a3d065e8b6916322ca45bc8b085f500e2241a089c5f5120d030e0de811322260154002913b018625d489e40c3a25e3dec7bf911b226e102c03b85170c422a84226889511320d14938853f0b5e16c40df912d22660514021939f032e1f741a7853d018607ac27388330a85446e897808106ea24ec8a0913106b214641b98e608227015408989758c1210f49da9331261122b628c8e60822722b402a81bf022624a492b859d265a10f421d86130a0d1946476864f8ca216e43274113837e22b402a81bd000a130c420911500fe18f49a28073081625d45c18b850226145c8de912322ae1884060814500864ea497d411380e645b40898448a22b06fc88a80c122e202d488d9161262a45fa88dc0732332225c40582d10229445688c91252236445488e912306a2145c40e517197062e148b891610a2e45fa8b8c0732332227494b81130a2e463c3fe91bc8227225c4058073223245ac0608515022645c48b793390f5a2e22420c1bf22ce469488f918b22a601bc06091a7028a010c420917b00fe18f49a19345816a4fb29a1c97512ee4d063ef933f9156132a420c21906a21ff412988410b7e1f7299ec60f11254cee2809212915b0204948805508be174c21e847d098a16a49da848712760dd40de800506e609e427184cb114e22b44419271267601bc99f933d18b94cfe8c791bd237e247c8bf533d84f214f40ca8d1ea67745b49509160a663020449753278b5607d2475c14511d54c262c084c308fa1b6c25552fd8902034a7fccff71ff21582919c3f124650dde1ce83768fcb08644b587ff0fca211a977c493259d4b9e97792cea56f48fc95e52b3a5ce4af2957d2bd0bea012c477925108494aae24384caa54f121426252a180e24f8294ac62304a14a4631d845ea4f346649ba91b6a4eb) (q (ReplayFast.packedGroup 6 0x3dec481511f872e0e7403f826504d20dc42f0819f26093dee1688d0093ff033448191e90ffa471c13a80530c16091c44a80a123ce087c066813f00e60f1c89582c101820e741488f7b23e618c48ac91e308224ed42f6894d8e4e46ba44ac0a123ce1ff48e38053019a04f409f914723d244ac039889523e209d444bc60b0489225631092fb22b2225c8f188ab255621aa050d1e7112a033405c80a10ffa471c02990f921ea11a48d5892da39e4854481c13d228d225623391f10c4222548a380732239227647a864e912b04f406647fd819a04f43fe91409017135496a47fd819a04fc8a3806f042e089c066912b057e011415280c1037e457c0a280b523b20c844ff892c8fcb16044494649827e44aa1bfc04d0c060d3c19088910fd608ba1a7c4ed084909568b8864a819b06f4066414386424afc940837e819b45d412a912b009e050c8a3806f069e479c04080cd23e21194550892f239e143c16891d906a209344228345273e4612066c34f23ce02048f690f921ea19140668623239e192449d85a10c9e1ff43ba88c523c519268f6834f23ce118c8f187fd0c9d03361a791e722ea050c8a3806f23da1f9406691cf0c92118c8f185f50c8e1ff64779251101503362878081228e0b4489e82512522210c44191f3120623b406647e5a2ea1f948e781bf22be4f148ec47e5869e479c8ba8143228e01bc8f6864908c6478c20485f501764ebc1a393ad230919261a791e701020954895804f017a09bc8ec91c70fca09bc8e385f70c990d3e8ba8143228e01bc12a912b009e47b422185170a6619243fe91cf00fe2a8405e91f104de18848e3844d0bee0d3a3fec06f129919268ba8517228e01bc3fe91f10c42113444e92970c924e0c8e7480ba64a4612324c7fd22ea145c8a386e70d8602ec32447fda2ea145c221914700de4b6444e84c3252e18c444a91cf04e6192603f8443098609a40df82c71015050e12a912b009e45d48f6807b028602f432491cf00ea1ff48f3894d8a2e18bc226889d252e225628691d88ffb118c23291e3223e47c2324c07b04aa44ac02781430196088432491e70826190c9d7803704d20fc4328c30d06e1192603d81431efe47cc12a912b009e02f4065917523da43e487a80770a2e189c226889524a219248f88467235618dc8f191c704d2180c02692cf05b6121c081930d079a0af2324c6450dcd050e05d8142869f4dac9944143a3da095489591d9009e45d40a191c7069e21a4433927d107a220c47986490ca247c413991cf00ea09348db82d3227e479a328c651238d192603d834706a2473c550912d23e247cc2fb93dc869f471c1a783470c920d448f88273239d19268e3807b0c8a17dc13c912d23e6187432487e591de20f4328d2bf23090d3e1bd83212309050e065807b21f243d4137827523b2473c8f880750c461ff41a8884511060d1447692bd23c6185c93d81430332145c8f384630a6a12cc25c886b0b024e7212ad17504aa451c32887e5129a09bc8ec91cf06e60d3a4a6c0d5238e0afc1528b2c8fcb01ec06a80bd00a6471c15f82a519d9194606a80bb0ca2479c23191e323d212a42498b188ca347b48ba80bb0886145c2998b1c84ab1f948ba81bf22be051402181bf22be476405280bb0162030403790f921ea467c8e3865123e211948d591e704aa473a328c9510ca225343eb51ab8c6e182c8d4d37f04d2091c90e8244a34f185c12347e58fca46128d2c397058145fe98887a48fcb010c8ba8145018201bc8f691d9233e471c02987e5017a020403f91e722fe473a3f2d1d922ea09bc13a91cf06e647c41a886230fc9467e02180d5044e085c1528321057e255c496c92d0451467630b8244913349fc44c513d88c644f28cdc0530485464e0258409028a442c9df518f8b424e8a8c5c5a10a5946260408465017946160df915ea3030dcc1a88d22a2ff18bc0de81bf23b245d4889915ea2df01342fb864b11de494441e92cf258a121c14c934ca28306f48ba513f897647ca88fc623257a23bc4769251110647b4992915f0376476488f9174a27b478c8f6914700e2188c8ec915727ce0d448af81bb22e9218e3119188895f218c1af44a989521524257513b8c5e01e416991baa26f012c8c951358d461b9a899c5f527b6448a897d26f08fa151425f512d85ca18f49324f7f85ca46e21bad2b722450d6626f86ff02ad030e061837506b244dc2328463227644f489a81bf22de44b21acc37506b2030c05d913b1efe44fc31381bd225e01dc28b890711320d1403f81bf225a44cc9cf834706aa4dfc3209140a2a345449664f7fa27602ec205807f0c7a4dfc1a381bf037a44b489780770a2e4e7c1a28899120e16e431093ad227a119c89a490780ee4a2a438c7130bd90dd6061835906ea09cc03f863704d211947bf480b80e64b644c4889724ae202c4388906a2f70fac2035159808e124c8ac516d8b6621cc46c5159899622a4453925125964b9a7bdc0730e7e0b549d94375a2fe46f41ba80c300e60d648bd863d00fe02ec0df81bd26fe45648b683470a2e3dec96c517ba2f60dd28bfc3750886030c234917b06ea0d6431e80730186188497d889710160154208844300fe02ec0df81bd04d20b1c08a80bf24ae241a8bdc4430985459e183833aa2cb190413444cd83b60d021bac0c3000a45948d2864f11e2) (ReplayFast.packedGroup 6 0x4f8a9e8c0b527a1509e0bb8340a6970e3c1c582592695509630a8248a847096413b42ef8e9a168c3d942eb85de0e5c17554218b420684298541f824e1b2c176541d8f7e1d348d04ffb8e9a3feaa0dc08708bd506634f84a4a82f095c1b954158f8a502e364940aa82705e4282541184ae503e1be82e8a81b1fcc2a1540b87f21ed2a04c6150489099e3208266a80f13740ab5405878a494aa01c08504c950069d784c2a7874f0c49853ff87d2166c3d453fd82d605ec01b53fb890a034a9fcc61104894c7e0ac931ea7ef0eec940870b105224dc9f453f58dfa13829f7c29b065149b6085926ca7db1dfc3be8ec4a7d71854308879ea7d31a242b98792a7c70f4492948d18ae623421c3c38705360caa9f0c7bf27b71b2440a53d58d96049c26253d18cd20a029e4c7cb278f1c843cd53c58d5e1ea29e1c8b709e94eee242811d01a54ee61309320a76f1a7434885eca7671c1489053ad87ba1e9a9d4c3b90e161e3a9cfc23106120cea9a3c3cf268d4e5e0769396a73b1b641fc82eca73708c419d539781c600da9c3c307067d4dce2a884aaa6df183c9da536d90ea24d29b5c73103160dca9b3c5070aae12aa9b1c17f0a0d4d7e432882ea68f15f49a353598c2610f29aac63d04cd4d4e49c87a8a69b13640ab534b823e0b9a45cc82911714d1e3e792eca68b0efc2bb867f0f214d0e0bb833ea68308c419e533b89aa14ba998c4590bd94c7e382833ea62b021401b530981460a02976c6a124a54b9e35180f505814ace3bf873905f64aca972c3e707d23212971c3e90f4e4b8690381eaa5bf035433f82c0a5b30d0c96ac39d05794ade43a8940a5674c443d552ab87da0bb2945c7390f4d0c7618e82aca5030ed42b680df03b3058c0ec527f831649f63988370a4ef095c173527580d618bc04c92e1089949a6301913ca48f13b40259247084911962329330a35b004c19191aca4ab447c41bc837013548ae026801324964d92908d2f12279053e0a78312a25b021489646b98c421ae28fbc8f50c9517fe27885fea3eb01049a84f7f810a3dfa8f9c623257947c6400809aa3db200404a51e9807a0d3a8f3c0590489478e1908228a1ef185c87b51d98df60c4a888c61700c246a2050c05d0c2a0ce41234003800646fc050809b2221473e2fb913ca38f185c0308440a38b46fc04b4003800647c436f91f6a37f4d3c44e51ab90aa0bd28bac621007e17dc426467b8cf60a5a8afc5f70c3a3e6489e5147807644ae0338096a1f301ac17b50f780c24ed2879c03b0c3a213698f80968b7b121c967400380061b9a24ec61d26d9045e301834e800747cc08b91e7000644ec8e74003893a478c8f9811723ce189c0509111000643e487a80850b7a471c35cc03f260516f603086b689fb017c99d449da3e6045c8f38627014244440209302822f000c050911121f243d404391e9022e0004034806b22ea473c04d87f90ff6127492888ab23c613f48e386b700b2467c89544fda3d208840438413237e13f4895915f0196484227fc2a505e9045e8f980a12222045c8af803d01261fdc44182f7239e1fec45587f924a2000c8f4808721f243d424e91e3233e44ac27e91c700b21ada27ec0a1222200f4301834f23d912763fd88ab0ff220f48f4808721f243d43048461125e12cc2658487227221ac8b8880b238e016c27e912b23ea180489e41178006021c050911121f243d408b8039007e010401d91c723c644ac3058461276a21ac49784ff093a202a08bd1f3000647a404384130142444404b87f90fee1fec928888310aa22ac17b91cf044216f489580cb00ae045c01b814d22e916f62de805d00be471c8df91e28b7b16f426546b784e246aa2dec4870926478c3049170822f062c8f982f7239e088400191e9010e18d420980cb00ae045c9328269006e09c418681db06e20e2c1cb82bd0996121c083431789664f2217bc62926cd045e02b8003058e0bd414c81db02764c8a001d14700064762008c4cb11561fea001c0a1222247cc008800327a2028488882d500ce4f0a009c323238900468f990f721e60b54050911124aa019c91587f90fee23fc3fd8855100e045c08a80130022031441e82f505ee17041d784010b361e9c49e8941109a216441882ad062e07a4117834b0b7a212a2e0c6b70b821ae292ac0a1222247cc16a80670076030496f922b8142024c88851fb8c064b3a8e2c601045d470e1908d0ea37f180c97751bd82fe0cfa23fc47f0cf946e61838370a35b4a041bd519f8926132a8c2c89b25f545c6230843ca2b3190c13451418c4e01b401d92e2a27f124c2548ceea27b011415292c4a23f012c190822e9ef701d41a887fe93ff18541234895809a08bc93b93288ffb0c1c1f883708c930bd4976864e819b151429840a1814202dc06640a18142020432488950ff923161e3922e8ffb1b9c31d86e7109212ec13491471ef6473a324c89501421ff48e38053019a43e487a860b08ca4cc4123824523d223148f1892d1a6a124c324492d81ea12a2462c5a100a621ac9da88c50b0205fc90749038342055a44ac0cd0ffa471c13a91f104de473c32788ed11064a8448140a18ffa471c06691e7112a0284137892c912b04fc06640a1912a1ff48e3805313fe091c1e380a093ff27fc3fe91c70c2a1dd2050c895245e0b0405087fd238e014c066911f239e)))) (q (q (ReplayFast.packedGroup 6 0x15342aa855f0ab6239c01c8f431de217f4962883511061bbc87c8f468ddf19bc7a185fd00724b1441c88fb0d1620f4477883527ba3d8431b92650dde419a4bad12b1e751bbe7a58f43042e00840118391073e017c3048f3d067617b419086ef1466357c47086250d663dbc3ac8d7e91a708ec24e86291f2e234c7a185fd00aa19bc01c89752589234e2a6855f04760154256839107460b0424e86290cde3e5c46985fd045a25d641c88fb20ce1a2a469c055039e072c7f984971ace33bc16a80ab026e3df241fc0a9165d18a67cb90110bfa3da401c822d107220ec402934f111e18a402a8f2721661254070800b012518a67b4803920ee189e24b92ce893b08ec1c883a30582157c0e681c90a9a156c0e7927b00ba12b424e90771ed23eec24b82a917ca33bc11b8d7702c614146d3449d839e073493d823b00a600e41c883a3058219bc314883f1ea23bc42fd86271e8e09a432186371eaa3d84036849c907f25d41548f07107e407413486430c6e418c837806d0be243ca41fc2d319d118a602981cf039a49ec01c88d3055225d47838a3f203a0b4c314806b05ea20fc1284a3f839e073493d827120de18749f8937092eb125c2fd88fda78223f444792ce91a719bc02981cf039a49ec01c8f511de2189c7a382711ec218749b88f5911de49448cb462785a618a403591b104a108ee1c883a30582157c0e683990a9a073c11d88d3043e089c93d82ab006e12b44ba8627055247d47b48f4728ce0ba41698f610cd6294a313c4130a9a157c25683a303920e647b290eb20e6424c31382e920620b4c52a80df1351189e313804704de09c479190d500da025c9eb92bc92eb0e441d182c111a6073c0e6854d0abe49ec2568a3f242a0e441d182c10a9a157c0e781cd11a649ec2568a3f043e00dc113823b073247d417489752309234e11d839107460b040e68399039e51ec7cb8a3f11a60ba411080370822419c20892159eca51c483948d39f2e28fc0e681cf146246144ba90eb20160b4c0229031044200dc469946b21a925d65188a3f0abe07342aa81cf092a42cc25f82d3082625d481244c9882613228c2ca31039a073c7b28f6905a63d1c11080370822419a7cbcf9726f63d927cbc2a50552402a7c0cf8105aa0b4481a4f818abe15542a6855b1f020b4c7cb423b87220e8c160855f039a0e642a681cf28d2461411d82e728e6087c93d8037095a104ca3c8f471e7648547aa5479855251f4518547387320e441d182c128d208ec17391850abe07342a681cf28f20aa4a398a31006e1044256947d947e125c7c2d01d05a23e12a3ccf471e763d0c16882a7146151ce8c282a907220e8c1609185047651a44fe85db0abe15542a684ab098228fca3c9066855707340e79472847746141c883a3058251a42af854d095612ec0e681cf04760aa451f9067092a49ec8129087000a18bc03c822d055620d211dc1cd039e072ca3e8f43054e28fc8338411006e17ac2ed85e30bd227f421e86cb047602e409b547d897607340e781cb043e49ec01b9067142e2a74365866b026e02e42365473848a087c2ec803694830f6c2024a3f839a073c51f8a41006d419e833849509223d42833cf59092e419a8c2c39107460b04a3481cd039e3d948189185006e087c2ed900b054a27f4a39907328f2424c3178f65043e402c15289fd008a176ca3d843d12aa4c0c05c8f22a8f7157c2a684aaa8f3157c2a69479095610f2a3cc46308c209eaa39c39107460b0410f900b1eca0a942af854d083212b4a388a3ea30b0e441d182c128d23d942af854d082212b4839918528e6402a8c2d0310826424c317841120e6011c2ec8245230a435413a93031e4546168188413212601e4317841120e617d48c2862f23ed51d6322827ea8d3157c0e6854d039e088401b84110826176425694691eca41cc849804728ea402c122826f04e23c8c86a94778c424c0aa3ac41120e651ce1528a4128e3124c857546b882241cc30182a5008e104c8498a0104e651ac79148d392b2104c84988d3147a280441d80b9269e3c8ca37c06d012d51a62a6855f082212b4a3491f4a8db3e6446954698a9a157c20884ad054e2904a348f5109223d62a34c41128d151ae0369210a3eb1764209841123ea0aa45209469892e125483351f59ea23d547a185fb048a09bc1388ef123ea3d82a33cf691eca17c41c883a3058207341cc81cf1e8e0ba41698a31054e3d0c10f803708263d5403c881a946307340e78a31145e00da9bdc2a71e85233e2c183cb119d226628a889926f54446321808d2221519606f81d6a8c7095c13f546182fe070211dc66b04f6087c01b823b0bd9517e05880af162d517633481c100ba0a02a2dc68f0d3617b2a2cc60f0c1a140aa2bc56924521e429f1c7c927c506d62d28755036a14c2a2ac7c907a2162ca1592530e26512243fc86510fd514e3c386798cf21582a28c42b08e506ce0d781b3006d513e2c9877f038a15ac439544d86725092a25c29305d9512634c868d0bd9511e38d872b0bd9511623e94410949493692685b2a887195422a8468a883184c27e93b5287f03e40f0543d8aae1544298543b83d620ae41585b2a87324e490483e927fe07ac357810b099150de26a94358b42113c99b852f28671cc4a18c18b267150be2c98595197d50b612b82eaa8570f443cd54298b16) (q (ReplayFast.packedGroup 6 0x11b48378c2f15322a7406b803700ba3ecc9bc92510fba057421041c39ec23c74855908f045201b401d855f039a07242a681cf0386401c10f927b094e11b48378c2f1b362a7401b805d047a3ecc7198163012a108c21041c380da00ec0e1422980da00ec0e681cf092641bc93d900703874e3c9084011946607340e784130452088401b803903863d8478e801124f6017c8038fb3054a026c3fc883d23c64142008ca3303863c748378f61002242aa0e1c00b0db6070a79ac7130e0528e637090808387070c0e781cd082608a41108037001628e43708f75219e026c3fc903b24a242ec84090170926017489b8fc094731fec00541ed8b364b8a0e1c1cf039a104c1148221006e157c1d183910aaa49ec230805f057613140e188f70381070e7dd8391073e0cec49d85550732156c3db8531031628e40e5810b03860724093825715fe2b945968b5317122d8c1db82fb0efe0fa42cd8f3503d93eee8ac8127162d3cd6416885905360a747a14a39835a2222455c6e1202d1fee3708f3484533f4c00586db04523bfc7788fd3074607341c88399039e0ba479382d30ff649ec23082bb1df60a946b247fb9e263bc42af854d094e3c1c2498d030cd637d2114cfd3001608a47a3806b0ff6419c04b87f711060bdc36d8f688ff708a47a3806b039a073c93d87fb1fee43ac7b447fb8ff63f4a27fc4ff1fe51fee36d800a84533f4c00582290db600ec51c806b012e1fdc3fd888311560bdc859919f20ed28e6812901d0023124c008809a84533f4c209800b074607341c881cf24f6118415d86db045201ac51c4229845228e6370903e845300ec04b87fb11561fdc44187f9107a073c0e6927b0392086417b9011054a08a451d8a3917c600dc02f8fbb02b61f7406c84cb21653f4e51983a3039a0e440e78f611e3a42ac81690f921b23f4c837927b0576401c13d82a51aee2c327e9d0f921b201ac01d8493012e1fe43fb925111064b3c2dc88e51fa543e603590f3807643ae97982f6a0cf00ec0208f50a0771fe441e926921013fde01f803b1e853f4e25d8f8e9f2f0174a264f6f931214e44c14a3399de28cc78b4ead8abe155425f4d7789760502519c00b039a073c5198cef1de23c1c93d8efb22be359e79386dd1e6933be8df809a94a7294c31e86392075294e87f8641206928fe036844c946717d40e681c9146619349f388ef11ea494441e934f01363bc477b804724d210949b28efb09c63cac02e8339031128ce8b586230c4207340e79251107a4c9432788f5269e026c7788f0d1dfe3bdc93482211df60174209803692eb19d497b48f98822104c23748d3827a04da41fc5dd0d5920de28a92748ddf124c597423b82164532116c5550981002e005823b0dde3c8c029839107460b0411690731eca3e5c85780af227d1bbe005823b045a41cc7b286ef2016017404d87f924a23edc83990c328e244da377c83724d108b601c806100aa017c7cb900b1e463edc04d87f9107a478c82a400b84760e441d182c1001608b42a680550abe12b437780550552419c41f422d87220e8c160823b045a002c46986ee91cf030407048d385520e441d182c10abe15342558f13092a366c469841910ae11ca469c1c917ca0e441cf88d31e0e089c02f8ef7085e369c0b1833b1aed215e36f8f348ddf157c2a68ef100aa014c02884ad1f2e419c79e8f510a9a156c7ae850509da369a005c00b047600e40e681cf1eb21bbc93d8f5120ce17ec426c197259d1bbe00586ef1eaa08b411d80391e8617f4426883b269e12ec4ba46ef801608ec01c806d012e1fe4928883d0dde3d0c2fe884c8ddf07340e7927b00ba1bba426cf97258a3d0a049c06d0be21884426400b801608b411d80390126215c24a90672156421c0308005239e20ec9a784bb22563e3242bc0930abe1534255800b05520244116823b07220e8c1608b2f02820aa40488d9b10ae12ec236485780c212ec7fb908f106e473a049c55f0a9a12ac00582a9012208ec1c883a30582110c049880388e2366a049c06d092a419c855806122ea0012005c22d047600e440185fd227a20ec9a7946f0bfa44f441d934f1072201415480390126002c03380e1092a3e3425d9086900708b4154839107460b042af81cd0a9a073c42b880324f612b4833866d1b35215e1168803045a0e441d182c10abe07342a681cf24f612b41548cef0dbe125c84048038dbe405a314c4971d59127638b833e845b0e8c24e82c704760e4416086290072200c1168ef100aa014c7a88f971e8617ec42b4853907a214a116c2a905ea214c47c883d278208b4469c8d300c2015477d48d39e0e014c7f948038abe15347b48f27055201542569077092e20fa314c49d058e08ec01c88031f2e18a42fe8857a58a20d68d588389007127411d805d058e073c0e6927b01361fe43fd925110aa0bd415486ef9ea23cf42fd91e91eb918a601c8f971e860bd4429885710064d3c049800b01c21254002449d893a234c31486ef1df6026c3fd88ab000a1254265468b8b2a50ea314c5fd0dde234c11d849d0c5219bc7cb822d107223ec34584951e261bbc11d849d0c5219bc7cb85fd045a20e447d868b092a215441d82f505a64094833823b0072157c2aa84bf111220d4230915f215520d69a7893b035a024c0348fd28ddf234c1c883a3058208ec24e86291f2e) (ReplayFast.packedGroup 6 0x3762088c55f0aaa044404287fe8223002c7b28059043e157c0e68555039e00dc20984c100163d940e780590a9a157c0e6927b094a04ec985400b81aa04447c9885710823c8c0888f9301aa002c035824b010e020c12a4857a0620214008484182223e4c06a884082230444791810b0abe03542aa84c10102002a088c10b0abe03542aa811100221ffe04684c08223030403390310ffe3f7401d91470fee0b4408847ffa06200ec03391470ff21fdc92892cb2332424c44788830ffe0d1c42b488f8b72188c31690d521ea23dc23092ef20e5215e3fb92cb00ce07340e591992126022c0db852b0006027482a41118432201c4418251049a04442e2818d0fad214e2cd81ea908301ec00540b9a12e3f8481a80b9218d20ee2bb83bf0f2120d69058404901b02348ac46ef8dde1b741c881c90732072c20382149007157c2aa84c48ddf15342aa86dd0b6d09568188fdd2126415431792f4847700440328ef104763bd404282550dde3c8c15488571dfe13fc79346ef8ff6095227fc2d3270a0bda12ac01104763bd40438f0d010a3bfc31780831df23bc40148f1d09fe0b4c7938f1311b60dd47978f070c721bbc33a88dd1e5617cc12a46ef802208ec77a80871e263bc42af83a3072215341608f2309560aa424a880289ff3bd4042827f010a3bfc03280871e1a18bc128884310aa1bbc791801b09fe0bd23f5d10b02cd08ee008823b1e1a023477f82d10732042c1d182e71de20e443f582c11e460aa40a08b248fd71fac0858f888fd7004411d8f0d011a3bfc77880c100ca3c743118eb48ddf0aa417a44ff853213fa11dc443047513fe15293f91df5065e3a6852c8173145c93a40b380a60aea055c1bf067d004600880ab1f76002a028c6212579004600880b904423cec0e681cf00a202cc139826f032e104c0578036832f065c83790070926011c1528603258a492c96741978abe15542a6855b032e448c1ba88910c421fac8e78ff8832f418c7f98621239e17dc7cc40b3817221040554051817202ac0598f7f002208842af81cd0aaa073c0288053032d0146110855f039a15540e78051032f00dc056c413098101460288f3d1e860e441cf8f4b06760c8468780ad162102ce00880b904423cec7a8827304de3d847a58f43015e01342fa81cd0392073c01b84131eaa188432588ef24a220f4212822f257e138c18a81891e7902ae00880b904423cec0e681c91076065c13780ab1e863d847b48f511e9601342fb93df11de494441e8425045e4afc27183151e7a01440c440ab802202e41108f3b032e09bc1c883a30576157c2a684a70aaa12fc11081cd0392073c2098037015602cc7e041979076004405c8221039a073c0cb84ff1eb242ac756841322b200dc1638053000a20d48e744ff802202e4110855f039a15540e784ff00a6203227fc011017220ec0cb855f0a9a088479d84a707460e441cc82bb111e01447569159058e0bb446984ff024e1bba27fd06f1fe613fc42991ce91a725547a8488f8abe07342aa81cf101b00dc155c413097d065e14c82ab032e234a155c0530555065e1108f3b111e07340e78a33101a104c01b803900a225541528493200e065c96149559ec23da479e861d255e13b47ae483b8abe004405c855504e618dc9bf883b097d234e7ac82a50009223e52a8f5090770e641cf8465107306b43aa8370817300441d18399039e072c05c883905d2234a41cc0b9039e072c54c80b9027a0042406c55f0aaa15342ad8f55054a3fe205cc391074628c415d895f0022002c4ad880d1f021b6c4be8045054a269c8e788391076201444780b922463e1205cc60f00aa3cec4aa8a01017210f424388e70dba3e6a4d3cf8f05a240b24becfeb05a23df2406c95b07320e8c173839114620aec005855f039215544be8a2f134e0a9406b8feb1efa01c42628115101a211c36d8feb2542401a4bec0111e7625f27c4c55f0aaa3e3279dc1cd039e104402a803692fb257c4ad839907460b9c7c4839114620aec008855f039a07242a681cf094e25f479d80369f1b1b6c2624f3b9f1a3f040558d0092b73e24008800b0abe07342aa81cf1eaa3d1c79d8413098a256c01b80551ea21b6c4318f6092b700441cc83a305ce3d1c79d82d1140602d44ad4ff78f721e6a7c4c55f0aaa110c260844300223e247564fc196fe2b9406f8b2c9f1b02cc0568ad91632037c5864f89839e072c09e8a989eeb1b2c1744a55854a3fca518c0110abe07342aa81cf043e014c01b8413098200440e781cd043e014c01b84130abe15540e5813d1f8125f620980111eaa418c249897d027a104c81083a307320b9c7c482d114a9257e00881cd039e3dd4843841312be087c029803692bf257c8128f5900220e8c1c8839905760014152813d05ce3e341688ce9015628c24afcf75210e257c7e9c3a30732073c0e5813709760ba27e0c1370d9612fa7bacf75088600442af8555027a1302500c1cd039e27f450080369f771b7485d4f75839e072c519895f15331b2c09b495fa04a3d6400883a3039a0e441cc81cf05ce3e34168895f12b600dc02982bb000a0a945924a3388863ab2210c1270281070e04b87f924a24e3c9674011801628cc00881c30abe1554114c6db097d070e2af81cd039215340e78f611e3a42ac847803b081601b411481c3054a401c10f927b094e))) (q (ReplayFast.packedGroup 6 0x164c2d94f3d830a3cbe39385069e574cf42534f2786122952791c5910ad616ca78ec6c90f7e042278bcf5f1eba1582789c57b0b6d148e29181e89e1b0e2c15e4f07898a15242db47eb8182010c3f54f03a45a101a77fc5b325321e9a77dc3f124ed3be62d583fb0f653bde2a2854f1deb1c9c9b14ef1834a0fcc1b64eb58e421e62756c6c70211359e1ce838d04620af252ac2e905da032c98a4a53878e4b5419e4a39878e08c496a9340946715dc0eb4a318da61d2c3d74a2f872e0e2c500c6a30581269e0eb8829126e1e424bac74d0ee5256e042931691ab235426248e58d561e723fac7f503d5235698d8087097d22ae1fc86c90f61215e3a5939290ab0fec2d581090f661b049c9484382de4c12401c3fb264d1ffe02c82b70491126e24d849f0ac11fee30689748ddf0104a3b462b82764d5a300c05f22290e7e304846122e202349da892f04a3160423e880a8477241c9ba8f7a82234f3c12840ff86a2094a032c71f0f3500e604181b68017019400580391f11019607f806500723bd411d800b1e3a0444786847100e6188497492fb22c63c1a088c06501fe3c7401c8ef50476002c0e481cf082604444698eff05a2218c9508f071086128c42a810705320bd2088c23b00b611cc1cf403980ca03fc01c80871e1a021477f800b2276359a01cc06501fe08ec0e5811126360b1c01c8eff1fa60d3c78640398222180407f80651e4e3c5c11d800b0abe155425f841311a600e402d805700b23c1c77b8efb09da180c212925111de4f7c377411180ca03fc09d823a81ff1ffc005862b0222029407f80110fbf028c58b40ff8c5603fa39fc1bd0a611bbe3fd8f1c81ff03fc005439f9e0608ec1c8839f00ae016477b833b1df60a048e1434f80f20d3a114c04d0c064b1207fc1c9039e03fc05cc6a302010196005855f0aaa019411480650016157c2aa80b90022021c7c64117810e3f4a05cc4130172234c3778087022d1bbe0058f8900c918060e781cb05ca021409b45bd80564bfa0e1d2f103850d3e31791ba822f04ec7e940b980ca006c008805900b600e405c834f01361fe4928883d0b7a411408b8fee8b7b006c008805b00b2002c455800b038628e21a7d06b2002413430192548387180c88f40b98036004402c80571f42016c7d4860300720194005855f0392155404d87f924a220f48fd92c5090e0a6436d810502761312032ccef038640b4032908f017218bc40140b999de070c816806b0172024400585bd0dde401a032ccef038640b403580b900ca41bc020800b0392073c1a7801b010e16f47c78097200e1fe43fb82b724a2220c0839383090e1f7a1a7c41319de02e40e681cf069e401c10f8059006d0d3e05c81c319de40b4035806520de010404b87f924a2180c2de8057069e3eca0e1ccef0172019483781c30826234c02b80591f66401c301809b217e1fe492891e8838701948378041001607240e7908f00da180480382b700b2041c24381c28c0301b4032906f0b7a015c7d9860300da010404b87f924a20d3e1a790be8b7b01948378603008207240e7809710ae1fe414c92510b7a041a032c00b039a07240e7841100b6128c974810705320adc803803f11ca40b411088d3006e423c03280850112025c7c78fd90ff21fdc41e92cb258a1cfc46a860121b24384529895a91cb00fc048806b012e1fe43fb883d11064b1417b85b921b223947c784bb08e125f6035881a912347c4448495f8c46192a401c03926051bbe13f888e8173004403286ef10060214041895f134e02e47a390211f8e00ec31080970fee4b2c483902881730044401808512be1bbc4d3808300ca188c05c803b12fa3d0205cc01100ca025c3fb8883252a0b4c0088085010602e24d3c01100ca3d8481690f321b1257e00586dd0022200c04180850dde0194851895f00763d847a08f470c4225f697a8f4a92bf00443778803010a002c36e90a328ee4c04816495ba2c24372401d14d0ddf0044048800b010e0504377880292ab22fc3c8488f80b2223a2e4c5c90331236e04284c0911f184415b8244822307240e7801102224c2a3ffc13f013e0042315c01b009e0042088c6a301fd002e857862b00163d9408883a307220af409f822c8c571ffc7c98f2300ce0444805803f012e1fe482a883d002643bc4479093260618ac87a876721f5223e088900b1e4600fc3ff8f9300ce025c3fb888300163d941d1888f00b610441cc88d320620b9c13b92a105a2340423090d491a707340e78221011a00da447c111201641cc301804d0a9a157c25287ff1f26002c7b281c9039e223c7918067012e215c3fc829924a2041c02b8fb723d2430a447c3a3072207240e7804f057a041a42bc603009a210697892c48fff04440058f6507460e4415e813b045b157c0e4854d039e041407f805b094904460058f650abe07342a681cf043e016408890310ffe49ec01b9073094a104c9859093045a04e47918041260108b60058f65039e01642af81cd0ffe087c01b841304591ffe3ff855f0aaa130403d8f23022240c43ff938121251ffe03281112062002c7b280590abe07242a681cf0102021c7918f930ffe41cc2528041020e0a6416893cd012d1ffe045808701023c8c0328fdd022240c43ff90d50c464bd482a47ff9fba3e4c81883a307320e7c23082e720aa09561b682d106a2) (q (ReplayFast.packedGroup 6 0x43fe2d090fea96719040428268a9631abc26154af89c21582a56c59907d23d640ca934086630cc41d454ab8e0a1dd2a54c1590381068e2d488e903ea13140d19236a94f1fc451954a5860e1d3c1b7549b81ee526a96fc3bf25bd528e1f694a18faa101a903c28d05ce48f408586af240e214aa4fc7c7080d52760df833aa9370f1c0ed80e722160cea1b0d35f06c15266140827900fe4c5a903d20727fd525e3a78ef8a92b13bc3c75493851a498e1fb9262a92303dc15d548f8d8e1baa857c585215d520e36392748ec316841fa8761290552361fa9276a91715cc24a8790a91303f42c48892a90f495c297426784ce222413280890a650fee1fd94778f7e49da9b3c30725de48743c29476900716049b345ab8b560fec4014343873a0d0aa42c3b30f1d520e36387b6a8bf1c840bb83cb28bd52063348778a8ff0f2c3e49392a4c71b2c931547d8e623d92a3dc18b20214e163579384a8f306e47a35477860e48741f88787206951ce2d0893aa8e31c9ca35c17f068151a631c8764a8cf1cc435787aaa8cb08c415f545f8b16509c0f082b70f3d50fe3e4943ea8af199c238544d8e4251063e48fa8a87f1a8475a542b8e4a08e41a048558d460afa084c1090d762152a10c7170ee95026228846aa7d30a5488a50ffa1fe14ba9f1c1f719c54f3e91092a2a2b3157c32082e8a16708dc1a048039006456485953cd8e62468293bc6c724ed4f063dd9258a753169c9d153938d3e1e729c7c6bb0d82511a9c2c10b27454e0e02d8504a70306dc0e0537ba5fe08529bcc66d0ef14dd68478942a6e7113c26153698356115c2994f27872a0e74793535783160db29a1cf652683481c0f4527f9eca49fc0f4531f8b521b2c98f533d8a8e155c25653278cd21b920cec17f0612067298fc13527454c7619d80e701ee4c56112910aa6170a341fc86c91156157c320923ca6031b2408452d587ba4b52936d3ff24da214a97fc1a71e8d4bd62a29372a5bf483441083c70aee3d845198791073a4b7a979c1770ebd4bc63c3829107514bbe1e3823f0e4a0cf2971c6af0dcd4b564958937258b3d2c847529b8cce1dd2135c1a304d51d7e07e875ea5331c9432e8778a52b08fc945c725068149de2d387b4a4eb1efc40a52698cfe1e4a0cec19d269923a609888e8a4ab08c433f870514a5492e334823104f148b6382921589aa4cca905c5770f2147ee17c8446a3eb48343c851e982664da28f1c1cd0612486a8dac577077e46d40ea412f8cc61c943ba4129825e04a28e7c23d02f60d028e1c181287d46ee113833aa36b48ec89051b1a636006c98c51ab811209a20b7c16f030200da8cfc74f0eed467690581e4a30b06947a350bf8b0242fa855c66b215545e61e48fdd02ee078419d80f9281145d67d98508a2e30f2498e516389e24aba8b0c18b038123a609580369007199447480851005456689688e9011207d28a3c39d071e0e8c87c513f873a0e3c19e4129825200da89ec16b006d132620a84c8a26f157c1ce838f223d44ae1858702a23f0cf419f805d048944661858717253910fe3a6843ea22b120c33e510b861200da82ac581084e4154281475f8b1207823acc75f0eb143fe2ab84be8abf0ba487982ec845b15342af822d095543ee02d8472a1f348c48bc83a8a1eb016499150f3810a4dfa877c44108e543ae33387bf0dd5438618583a8a1bb10442098468a1b306540f250d586160d0a161c2c30685433e1d49231052217b2155c4150555431e11f82bea187016c22050bf884e129285dc23d057d42ce2d583fb0f6d42be0c281e08dab1b542f647598eb217b2855c257017609fa851c7bf24b1425e148847ea1270f5c914508f8fe61012843c1590e0a1422840c3cd01fa0b0283bc6c90dc941ce1f983a8a0df08c46b3833aa04b19ac8125067832a16640f45063884e414282ac557094941460bf8508a09b08e414050458d7e1b9281fc307034a0dc281dc4270a1140d62f6903104c60dba161c39d058540c63a487530bd940b635e86c30bd940a60bb83c903c1409605d902184620a0280ec5a10989405e14682bca023113c29946bf8d7e1b142f6500b8efe4a6a781c3ed1e0508ee317823aa00f188c9b850018766515a44ac06b01310e1e1da83868c07180c44a4ff380d64bd27c2c7271f093d463098f509e7b161479e4f2b88fa3caa1cfc8d3073d3fbe26e94209fd702a4a2f4fe189aa504a01ec03d26f93f761e4934289a7103c2694305843a0c123f0c21d0fc1212e10e884a8517086c145447b881a11ea42dc40d10b52176206885c9f1b0eec7c64f658b363d927acc3e31eb13f662ce93a29e2716747894eb587963ad2519c3bf146528c62d38a309fa715ec4494fc7809a47ea7e0c58b27c53eee2b793a88bff012c2ff4fb7877a4fa27a3c5a91e8d1ffe30887fe8c03184c30048d38826234a7d9c06123393ea62c5942a9f43119c88c493b811a24ea7cdc06123693e4e1f492091272166c7b281e90e62062c2984f8f87f21b5412d923c9f1b15d4a324f898aea101491394648307060c0f04f85860e4c727c0c59b1256482449c8f7d83d63da616a93fe9ecb0fa43d34f61877e15dc410920d03aa4c7c8904f5d84ae4c827acc59725153d563a4875328b53d4621c858928813d2e2cd9209127207a41aa87a69e8f0fdc09a81f49e8718fc293845e9e83) (ReplayFast.packedGroup 6 0x58063a384db0a5957fe3a38751276d57f63a8945aabf70b241ad52d78c7e4b5aafcc25729bd57de2ac8156abeb0a141da8858a1031a8c84055e987721e4a9a1c25f2bd13d76139877690e3042c43848e587e2095c1f4859b1eba4d0c1b7487f879e23921aec2fb07ae55dc43f835cabe70f3c389879aabe30f3c1d4557f82aa158290cd57f243157be11a8278a97b1984a5e55ed8cd209fa196c3b7065a55eaaf1c02f005204da3dbc3f50b4e578c36687b6abd71d3448855e9834a0dcaaf3c3c3080d579633f82be904f0f7c17d8826abc7169c2f687590da61eda380c70109ba0c4aaf0c3792aed27fe35089ff0f3156361f683c32b19577e12b83f1240d0cae17d832a918f151446355dd84ae0fc491e55db89be1c0aaecd5c70f5149b6904893924d955062cb9540abaf1abca6b55d5889e11c2ad4d21922420564ad455d386f239eaac2d1210e625612ae8d57b24763eeaae7c1a50889571e1df95c6ab9b08ccae5c0af0501572638488e2ab8f24f44a1908faade423aae2c21f044209e2ae1c7550eed01962c18064865b058c1964101809e0402ae0c92b103e0edc90c831f224156fe34f8796ab7b0f5c1ee8e7cab7702ec0e055b98546111aadbc8570d4b161c35255b5809e0702ad1c2792b4609fa988c5991dc548ce38f877290e3062c39886af24650a8615093108d4b1a9438e87968f3b161c3ce879b0d261a9443855b38c6a17b2ad8c5870d3e224aad7c71f0ef156b638f8796ab571eec756540f87e2095cad5883112823d949ff87310d5e503aad5c3e90b36214c0f4810b0316569ead38efaab531c1490755a7873a3d72ad2c6cb2859525e3df9496aadf0efcab7551b81aa546a33dc30d1eb90b7e16f867aa7df207c411844710c24fbaad1c05328491fa61f18739127e3d620afc15b02be1fa2ad0c29b0711567e3828770ab231844ac8559d84c20b9aacdc36305cd566615e80592b2f182c1235595861e564e38a91aeab23014c123558fa41224e493f839d24d956361469239127a20b4936558b8eaa06b42e3880d0a6556263988776ab0f496c2ab92b4ab0b1c143b95583835a168448855818d461f928cad219232a55fe1939120aafb1c8c3bc557b876e15c40b181d4aaf321f4abbc3d7080948e61df85771042483491c526d87d249b2833c3e120cd48e651992390f2155d67c9881e81130fdc0445573904207528d3c061234d55c64118861065155be410920d24324d7e192912086bf06542cc835f26be07a2921c3ed080d0cb6921832caadb1c8c2f654c78aee0efca638a3293ff0b0415e805913fd55ae0178021020155a620b84110a05548602c805706754c063dd93008dab548443d46cf8d9e1b52793c6bf1e4d559e18391e6aacb076c4478340a3cf076c8f35563804a006c0815561aa521e627a5c3e31e96207aaafc59b07d207a2aaec3e91e95214e1f48852aab7168491055598d964e8a36cc47d0db21312aabc29301d24bf2aaac7312535554e22794878b42521aa6fc13529bd5546357810b05d55006a0082eaa4b7109c92d54f78ca653da8bcc58922f1553e14993faaa9b088c11082e8aa7747a4a9d554b8906202a970d3ff07d2166c9705549867654bc122490d921a0ab2aa3c6570dcd55161e481c921c20ba412d85ecaa87096c17555418e721eaaa9fc3070e4a1c5c81a419b8f0e066a991d537264554f626a8581084e140aa70c93929c21dfc1f081c7241224e442995390216111c14182ec811304d47a3953501120b9aa9dc2eb2896098401b553987c6166c7b2835703d143863c290e0aa6f015c02c8340aa6b0bb4173863d26fd3fde1e587211fed19ee067867aaa671c843dc8fa8a38716241e491c2aa6313742b05331843e089419e4ab7898a130c241933095672acc55b8036a2e31c9c8b841858e4e16140c251e7aa5e479c19d527f8b360fa4904893924fd54be19d8615067d2496398853683e307c4492550788fa131435e9506a0e70c1c8394185830a483aa96c831071154ae1518858aa530cf4308911eaa4f09e4140807f24c9549633386e2aa47161c34f879eaa4324e47b250b382f642caa8fc0bb2a3b19ac13f551b8cfe1f920fac5a503e954663a78370aa2f199c3bc5515a636006c9915217a42e4482a89c5810949544639287172059543e40684c2aa1b16a49d1550b8fe22502a4fc3ef293d542633486eca98f20a4a63550187de5402a83c4c50d8617b4a2d8613094954161a58446aa0715642a58504aa031f1c93b54ff8462509aa7ec0e7261200daa7dc6a1202d53e626e852ea9ef19043b854f5a44e1012a79c4d10a47166429154f180f601fc17354ef8b5248829dcc1a9277153b61ce8333057952461e3823d292153ae1f694e98fa2101aa73c7bd080d53962d387b50f661b343ac472b878e1cac3538798a6871cc40c59342a9c7199c37554e18d5e4ffaa6fc6cb05d553761df9218a9b7114426154d98ca61ddaa6bc6a30dd1535626d874729a71c5c89554d1a76e533e88a85eca5e70f1c979534187d2166c9a093fea99b06fc140433983820ce43ba54cb927a1e9a903c3e9240d5326183836ca94f0354a5349a7877e15dc4d354c7926e1e4a05cc0b90575531649589391eb1530e0de8276a98323a422254bf8dbe130aa5ec6570bd952ee95c931b058152e622794b78b4212faa5ac39d0575))))) (q (q (q (ReplayFast.packedGroup 6 0x60601a81810b520aaca769134830307bc0f985a9006a0f1c15594ed0dce07dc0c096dd044655ac15d41818b520aac098812b0396087c11e910b11d2463498a95f680c7060407b8062a9db1db43708a53043e5b72991c3c7047a473ca76833aa26f0ec40eb497384460af23f1c3c90b125114a134333826a5a34b4b96ad2d165bd44b940358faa5b34199847d226e1b8434d868f264616b410a8177079216240f080cb08fa0704b34931b2daa5ab413f94630fc65bec1709545097e00d42d081b6adab05dc1e4858903c2470c8bc9567072a0e7498a85e10abd4c8e23e85a903ee0aac25f85ad26455a0e13f966ea6475b7413d96d4a26f1b9c87a865d0eda509c1a0932302f65a0a199d6cd226e1f24b80867f001620fc37087d50b5a08541e481772e06070458b96f704fe0a04a1582e10666066c35656f787925bdc3ba81e111ee59b2b81d1b103c259b4043845f038206b4b78966eae0317a48c6968cadff184435651378faa1b9c33486530cba1db42d69697042a3f741ca839d060e0c2c88a91372bc543d687b96c921ea12a2b7ed0f709515bee2098643127653542f656f9a1ee49bab7bd53726315bd6b328958ade759b40f056f184fe1b9c41f9264addf194c32e876d0dc2447c112839d299d240e26e8902addb2b6cb75c2f315b95ba64688c00adcf190ca2d56e58ace15945c5518d8b520aacb454f5f90d610e48c686130681024e8468f5f1e36431404990c0adc7181c305833cadc359dc5b956df8dc2129430493b4adbb5a2cb4656cdad9a19ac23896cd0cd60a0411c82372d5a1b9c33f800b096612e4228841308e645a48e3868f28b64b5ca1056db96722d341798b7c987715ac2b3856518755b36b66945685870184161565f9a1a597c63354ed878e53b2b36c5452cd95b662c98efeadaf28a450e89cd295a2822b65c01f2d955b362d696cd0faa5b5620982152d1a253cb4556d38b0e1292a57c309295d5b3e227969f803e199c3e4847328a2183c2c696cf07260f1cb4f8560ad9f1f2433396ceada31a6434f8440ad9f007ca28805f00c2163419d94af87420c2ca5756cd889e05dc1e480870cce1b9cb6684730c1e45a422084a303c15b360fb81770792007c23981c12d9701848b381b682df0f2498a833f067a087c0b756c98b121292b63d69514815b16332852c84f7087c110827aad5b087cb5656c3846e018ab60c9cd2c9a282ab5fccb52d7b31bc7c68bb2ad7703bc01b514f8612453ab33c5690ad62f5ab2bd6672d3659341f28cfe8bd3176c2f486ac92070c24481483f8ba620fa9abd66707aa20ac9ab969c9057595c62d85951056079a61fc5690ad6159c61f56b98ad2159c5c856b7803a006c09b50cf878e433ab5ac17f2d195ace50182f313f95ac62b4856b0aca3112b57ce5d20ce3a8289ec34100af015c89e56ad844209dab55c8211f195aa65d696a785e62eaab52c66b08e6471c14052d9878e4b629d3d3a7097d442e1e382b1047a442ab51c60f08715a860a881550381430e30790c2ad3f1ab42f284e0ad3b59acb4dd65518b55a660bd8062accf1a2cb335697826a59bab4ac3b1075e0ecc5f640bd8102014c05e56938b2a20ac0f456919602037c56b515b8f060c1c8ad568f8b2216cab46c1ef03815a2e0bd816b11d15a2605d846c85870f1c02d805f05855a1eb318afcad0b08fc3038a52ad074ed4254530f93fa280c1798a0a86874c3c15f82bd00ae0d0ab3fc3092cfd5a062938316acff05ac0ab567d89664b5ab3dc1a70a5d59e60418085299159de5a182f3165d59ce2b4856719a1526e2b49484855f039c1e481c9246259cc157949aaceb15a42b38e92ace70f240e49671a462442e88583a8acdf2c3c58a51cd85aa0b448e654898d465222b36c549097d59ae345964d07ca0f846eb5669810601ec0e05667acae316ab32c2f31681598e57a82f315ed59862ca83db0fe9024e01d8092acbf0f94345565d8b2a079ab2dc8d1161159662b485670aca3b22a1dcd1d1a5e316c2cc83e12875595eb26965598ae0bcc62a564d8b2a0f6ca1d4b0fac9a2c3ab29c3af07662cdab28c5910a3d593e6b183bd1be159361798b0cac9755ecb24c1df20cd591e013801b031155b638a956cab6f11f407a9286ab5b13142b084d70d7d4a962c195ac8d2728c42d395b70d264a92b22c3dd07b63392adbc79d2b6e0e2c3d953ef838a058c9f7957aabcb098c36b82eaa4170efc410920d1466482c06a95e4ac870b2c0f65641aaf6207c90484470596214ab1fd2350f2158f617d95f4ac7705e40f0562d84be09fa7f0c5851fc1070e02081c2abc7578cb1685ecac73095c1be8efaac6f184412456359f36092430884a4807358bc01c56339a4a345c1bc8d30aba7574c72656318b0a1412189c247004e175c189562f805a009c09b562d8b7a00c409b562b897611a2b14c6a72c4f1c743cc562587161e6ab11c237015e09dab10c6ff0625587e17d835f87c20d7a0ecc3b70ae20762b0ec1c5038e2ef2b0dc5830a0558662a393368cf7067c33d56178e4e46f23f4c1950fd158561e6875eac2706e40f041838b0a0f3407b8182aa830f8caa056118e0a0cb2ac7c3f12b1d583e1e283eb29d1583617d832cac170f14032415382a64762b04c5a11f25581e28c81e8a79708649e5824eac0b116c047560387661e42afec7472bf9) (q (ReplayFast.packedGroup 6 0x452a9abc4712d6a4d5aafbc17f0e4e5184a388509033e49eaab3d38127f251c4ab2914ba29611ca861c2050986231c08c81411dea1324861847308be0096012801b020d430e26184130b4253544818ab721861c94a9b50d5806a1b9c3b6876b0cba194c10290d5024e048413495672bc70c1cafb9282aacf00d43738653040a4354093812102161f240ff876d0cba199c3ea95670b42535415596ef071e445450785ecaacf30fc49794f52acb5ad4b4e5381803e05ec9c054f582fe3bdc98784bea1ab1b9c3b6876b0cba194c26181190282104c86a912b2a6e0e3c0839115005e17b2a25d4f503ad486e18382eb07e2234c90d944b020d558e2d082ab006e240e0b58902aa0f05440e054bf8ad6159c5e754af8b2616542c88ce0a663184c220531d8b261654585523ba4762342902cf6114660e7490252d187b64b4296cc2d510a548de4688b2aa3cf375c6f994ad1bd943d649d84c2a187104c80e845b246d286650e87958a72286231ac3c70dc252fc08c87e3082618d432e876b0eda578a222c3fd075105362a9855d098900e62d0852e806b1f542228039029a00d42d6821502ee40840e087950dba254c797c3c70fc654441614795878e130c46386e70826022c0f082b72639111601c814d006a16b436f84c3082618d43ea86e10dbe0854b4284450eda3f72266d1c7218500e601c817f0382053401a85ad099a1b7c36587d50e4e4a1410a94270a12199413f8fb2899b05fc46381191e5d00e60a680350b5a479c3ca86dd0d961b0c3ea821502ee070487a84cd007206ac0d692652d0500e60bb83c90d8645e449481e10072558c0db83072ace3f74a90827b020600c4a8851798116117a87ac17703820f240e4847111f211cc2278453096e12c4b65928b0b1212aca5790f51fba09ec38b95068f2b5b548f3814d006a16b4b7892d90986104c08c88c7079205dc0e081e111ee022c3ca87750e2e1c94998847d238603a480e9315127609fc8bc5331898620fcb6e845e8f2b0f2420986990d1a1e54ab29331225609fcb7ac6430bd95bc68f386e6adbb130c20985a1203a2adc242802102055b568f3814d0b5a4b6401a88c708e60f240bb81e109921b9ab66ce0d0a72384aa67ce9b0a723a82a22cd81295a364a945d1c7251611028f3c14d006a16b48f392d98faa08528f3c6df0986104c08c83c921a911161128444a1ab19a43b5876d22565bba861c4410c02175c3ba833d060e1d924b9c05b087913361e4847d0b125114252889321ee1332421d01d08bd132625190c2888b0e7418594ce86873ffc29642c3878e1f8c529833f047e25ca0a6c03521aa13240a686df20422c5a0a6c3c70dba1f8c35e86df0b52072ca2b847308a623e4258951105861dd4529823f205a4b5c3c2830b067e21b41a184a105820e5c982814d08890d0e16183c7238e0d0c15e884325b1132686a80350b52132481091e7162d5ad669b85391a71534639294d0899313241e386530cba1dac3b686e1098a1f8c2ab95e3a2564d8aa6dc2c30875534611f8618a6c717b414894d0a3cf16a49d184c929b6199c26284730906479c39396b4a1ab578c86a80350e4e5b3436f92852daa24a492b9362ad9b435401a96ccadab23dca3056d18ba6117ab66c5a90e4e1314b5ac17f261d578e86a85a9006a1c9c3338473085a05fc98784c50dba0d0410f8fb3066609fa987c5570a92141a86ac035261e435436e85a9098a120c9d184c30dc21f2435687250c221dd48d888f70889435636e85a9098a120c9d184c90dc2536c239860f0d5a1e541e596d1238e008402f90d52891556e1dd81d4a3cf471c8f387170e4a17b40108440a61f4c3c33496ad04fe413419987d51092556a199c47111f21b9c42495110d7a4bdc1998888ab9f4d4c46b555b965a59945b855458b264eb2a5dc3f32b9d34769d687a71a3a0f7c67f530f8faa00d498794bb109259baa5dc5a90ed61b7ca5d84c509860e2c2ab844501164cd449754d3890a1302a5dc65d0eda1b7c88f84c906165bba987c7d5006a199c3738849261e199c23988f91f6654448f3c341236206e422251b1872a0e2c19e50f587920774a5791e692e70c2c816436580d6247a01cc02d003e040a01ac7d512e600d436f803920421b741e387e30b5a0854095813112a65444b4591cf06c925ce01a80390dba0f1c36581f702ee59a4a5d47e3843e25ca1a1c3c706850b7e2c5879e80730b7c01a86cb0b5a1f54b5a803886cb4c5419f43338e921dd216fc0350d7a1b0c25d84b50d961b7c36e85ad0faa0ccc10a817708e20b7c87a87e285bf0f240e482df236207842a3854b2cde09fc826912d2bc60d94a6943338faa00d425d86df08e20cca839c3dd201500d601a90730b5a1f54aad87d52a8a00d2b4bc5530aba12faaadc133025a556aafbc38b223d556e393821502fe4ccca13850909b249eaaa2d0730b5a00e6393821528c20f247c292150071021613f80852de153b67d984a6a31b15a42b58aeea29f15a42b58c36a217168415550af877e365a839d6b500693e261e490ae929b087c11182ba8ebf13648a742af8ad6159c57341f3861625320c0c1cb20e5018e1dd8f88806b5b3401a83c70faa16b40c0821502ee1d7c94a8439039207cc031833b2cd207041ca839d07420c1c18482bb036e0774aad82ae83e700d411896cd162d) (ReplayFast.packedGroup 6 0x48408e84bb08e2024c8108a13078e1f8c9fe8f2e812700d410280850dbe015c25d8471097a047409086dd0b5a02b413d827f050244b411b85bd006e49ec3e495f702760044254858d2442024c25981d3835a1f6a056c035040a021436f8057097611c425e84b5023a0484092810b0d961efc3ea87c90f2a599c11e96b51a7e283ca6a958b120602b40e980ef01aa00dc2f484172aea274211ec78d2cbe16cc46b94392d35074e01a8205010a1b7c02b87c92cce04943ea8795097611c408e812102161af436186cb0dba5594a6a8903141e02b425484110bda10dc01b40ad8dbe1b747af8a130d7a1b0ca8885ed006e090430c4057810a1af436186cb0dbe1b7401a8141040a015c13d827f20424134140823706665bec49492571dea4ed48c88025020e4994018863480af00d4042814101aa07fc10286bd0dbe1b743df87c9047a0f1c3f180f5187e1e3416181d30b6602b4a8880570eea294c11f9030815b437405685a12d69015e04280350f7e07fc36f823d078e1b743f188f90f1a08143e4814101ea30fc06a81d30b660b0c071882b041e1b0c3658f2f2a2206e402b8775011e12c441f41d3878e1f8c35788d711b224e441085e91e5e54440ac877503a61cc43d18bd8858705fc3938ef7015a0b0a47cc6bd0d861b2c9aa8269060e00ac9778635aa2240c43ba423d810a00d40a0882b0f9203540ff8205041e1b2c36f86af0f7e1e54b58823d01ca1e3431a85b312b65ad44a6847111f216f42298a19006d256e2d089032baa4cb4056845b141e00da4a6c085006a1efc0ff86df0f1a1f2410287952d621abc365820f0282035431a85b3047a0394b6b96b508e223e423984532a223ecc89e463591ae236449c88212d364ffc6ae8a3317b108f63e48035010a08143ca96b1028220ac06a81ff041e1b0c36586df0f7e009431a810704d200bc01884852a221e343ba883f2b165ad42388473047a4a2a41fc83f0eca5ad42eb90ee907f1cc42d095d5098234fc47b8d1d038224f40ac882103a62f32415c023105518d63df8035010a07fc36f8141040a1e343e48c3f01aa1abc2d988d711b224e441085e91056041c01795110eea1cc431a87a30702075c5ec482b80425444a9b479582fe1c9c8ba94708f1b164c2ca8c668c6b16cc77f88d91a922f64b558cf88bd3289c51989a2815b105405644cda5aa23421bec8d117c108f60bd81b906e6532431f838b08be133423941e7877642ba042c035010a11f411e81e70cd209ecaf693d10dce08dc1be8121023a04ec31a85bd0bd118d601b927b082644ba2f4c1271112256c238966d250a04ecb7c44b9994a3d6465f437d907e130a11ec0f5226a1a8c25482bf0cce56dc87b41e7810a00d40f386e10cce194c32e876b0eda08f40928127024209a425c95e306f912e632980350cba199c37085a129aa0aacb77838f07220e4c88a82510bda00849da813b09510df63b6866708fa24bc9c0966d29ea5b7a11ec8c7023205048c88ef501de4ed20f3c7bf006a1f543e480850dce08f408e8121024e0494085867f001611f42d6820502760df4b3385e9060e562cafb85bd26ae104c25c81e72d3e00dc50e87952d81079ea5796b508be16cc3a988d706e648240c581e68bd300d409381250cfe11f43e487bf0bd21684a6a82ab097e1164a2d8a0913fa28945148a03139a0f841de8f810f2117a601a8121024e0494085869b0d1e19fc3e487d50f7e52bc2f4938127f251c4b5a847111f211cc22884b922d25b5cb3e942128b50df6085867f08fa52cc40694030eea4a14238912f097e562c38296b109fa163c0e0818b10560acc3c6892b2412079e0f3969a85673afc29c8eb8847b00d4373808508fa1f243ea84c3118e04640a093a3203a20fc1028ef503fe0354264858f05d65ac423996b50b66595c46c91cd1042342c5198bc4810b021411e8669204108f601a8085078e1efc11e86e10c6a199c329876b0eda049c090826905660c1c1be833f0c560b02259caa30a722a7a159d1cf023a048409283c70fc604ec160839d067e05ac0dc8037082643fc5518a75155e52b44f1423d806a1efc3ea80850dce1a4434e82b3023a048409381250f92081461f83c70276253425983072bee16f411e8441006e11cc509423d878e05ec11e833a8b7b05ac0cf81c08967042c33f800b0966558c1fe867f295e17a42de94710882430a2dec3c7056243842de91c7218711ccb5a45e98b6659aca1d88d918ca0ecc8fa45bd8e4e53d4942863f0ec912ce8e7823d27025a6439395d52d450ace33f800b040a0f1c261814d028207fc44780ed01c60acc259880d0b7a0e541fe91b106761d9c0dc83728b7b104cb3890e108ba16f2259c14d0986486ca0040858f9200d4259866904f657b482693d10dce1ab411b85e7090617a4046883f024e047404280372bee240cb52893a907f231c08c8141203a3bd42648473127517a6373904d0d5a179c13d84c323f2049c090811d0a9e021401b931502d6067c0ab44b3a1aa19fc00587c90bd220fc37080350b5a08148618121023a04ec25985a112065754155803702f607048a5858d2d465a6430886ad0f0e47e42948316a2971c9ca7a852b250912ce3ea87c9006a08140ff90d50dc220fc2f490c30216049c0908269023a30fc33f800b0b5a559c18395f726ae12e4259845f2d9e))) (q (ReplayFast.packedGroup 6 0x9c410f809b0c2a24746779090813701dc13a8271043e16e41a78a750c864a4c48e85ef115e132c04d8491269e47dc83848afa3e222ba53ac34f0cfe16e403b809904ea09c453a9090909b01048cb434f8b7201dc04c8275043e21341a78617123a426c9f89124869f21342dc8077069e184453ad3f125dd0d3e42685b900ee026413a87870f02087c48e909b20ca4494020837511de3d5c92892c3090e0d3c84a491d8f0e1e1420996f4909b026413a82710f0e1e1410f909121ae104c321891c8b7301dc04c827504e21e1c3c2821f0c364a4c2dc884d2122435c209891d8c2217b2426ccef00ed16e62dc865799de41c22dcc5b90a1b0104248884c80ef026413a827100ee1e1c3c2821f1e423c442098643252617b430886151e4a3cb432788ef24a23c2c78d88451e29026613a827100ee026479086211e36193c47692cb0a1a3c2c94986411e661454966450d80ee02642868f148c5b15a486a450d84ea09c403b80991e4217d4310932906ea23bc4768ef324a24b2c93d850d0c223c92286c6210f0e1e04224927b00023c9496182b70c5902669e980992526186c9ca409980da143413a827120e2010404c87f725961fe492890c127124e4486f90e50ece43a2316c4870d591436310806d2239100e3c287830c820dac3b2434f856e1ab21a4c64b27ae2252167c299252601ac31d84ff21b509d603b827f0cae087c30582f704ea0b3c3c38785252617b41a4906500820d3c3b590a6869f408c84f8743108e4d3c44a43498aa60e6c3c183a10ab20d24020834f06de100c3368aaf14ea1ce42968aa2880740f4317891d22120b4c36f9100869f0d242a585590ed61da43368503153e434c275910486930d2483f876b21090d2680f8743108e226c9c8906c84eb09d41678077043e3c8430582f706923ccc3b58f3886933c448d98f0085ef1e1c3c284132b650b3e03b827f059e412480d82f72276416217bc6df20c10b3e3c38785043e104c13a90530c1656ca13ac07728e9093639c905d207a0d447f3407784ea09bc03b82cf1106414c817824d037a3f6a126c0750a1a0d4417b9091049a4a4486d4077859e4b2c441826f07360e8432788ef24a206f41b680770c464a841a480751ef60bdc7c19059209e241c25d904886931e142a987830ab23f2c7bc8fd706923f9c1a78fd10a5e01e43b282f70c723f8a1a7c7870aba0e9c2a9854b043e104c31f92d72526184430a8fcf1fbe3f944228fd486933f5c1a993a5049e3f4416984bb1fc501de13781bd059e4b2c7e483492566408c03b92fa869306f41378fc920360e841cd836d059e193c47992711232154c2ac83490c7e40f481585310a320d5405d8e6086930d3c20987870f0a087c94985ed203e185481c8349207a0d5437887410a3240aa1a4c7850f060d243b2434f88261e1c3c28783043e186c30f92930bda40f480f86150eca40e41a4c50f205613ac29e42cf91da221c13782750c9e414c817862d212246cc13a826f11da193c81788870c5a42441a7827521ca18b4848826f205e3bb482987870f0a0e4c1cd821f05a60b3c16490db0c7249e4856834929424304949907108d2100c2f686110c2a435c42290de88071dec3c18a81155e100c8bf52938f0e1e1410f84110c2e17b2422c5f909d6124420f462d84ea09bc3c3855d074e154c2a5821f08264a4c838862d21ca4b5c2f786110c2a430486b90df09d6107c24890ac8c5b09d4137929320e21024209902f20a61e1c3c2839b0742087c398862d06a60dbc95e85ed0bde184430a90d721be1bc497c90db108a4a4616884bb1f21211681783530c5a02041278845119a1d0428780bb25214be6169866f27954af68178353074a0e6c31d82e921b60b4c05d8dd8a527104c81790530f0e0e942ae8785074e154c1cd854b0742087c30b846325ae17b4872836f0c760d4c17490db05a63762933c4130f0e1e1410f92670bda186c31d92bd252641e2933c6110c2a4bbc311926720714bbe9b8912521e14ace310862320454a2e36e9084822317d42f9907a80e301c41688110a4f712442fd92fb00024b3a088c623022149161ce959aa4430f2c2be93c8910321f4440921b9042483443c91f5924e44828e6c47d248921061538840a37b13bc689518d8d4656da8c0ca0914160de450248fd8c5e4be224bc497008e23f28bac5391e4545a69ba93aca2970564284513d8aae1524281512f8a9e16da88ac93b0eaa4eba877c397080d43861e091b1080d43663ea951683bf53740ef81e8a1ab164c1d985b511ae236449c920d275a1e3c861c731295542be18391bc9e4f0c2c793504d8f9a5012349c7b90d253e161e287d127253e063e6960a9e5f0fe43d84eff875a2b7a157c56b0aca2ba48c682af1a3b1a7c652c7c92549319e32c846894ab3eec38593c294a70edc0ea48439086130a513c3e72db128762c29412943300fca3741e78762079a4e8c3cf2c51256e1f090d8929b0f247c248f9825a553a41fc3112bb51b4636893e890570e8c005867f07220b023edd54d14a918d62cd94388c330f8c95945e9831646022dec0af28b912f6217875f006d12d61f18dd686670ec4a2542c387b23e0213dc5932b9e16ca120c5a1274d08f61ee83d907ae3792056c41304425b9a049c4fd067502161de878e80af0eec0eb4035810a1b7c36e803500ae) (q (ReplayFast.packedGroup 6 0x243a138c0770aba154c2a585591ef1093e30e80070bea191c47792510bfe13ac20f81bf1225090e0558413000e0b3c03b8787074a1e141cd821f21ae41c4790888f0c223d8c48e85ed092640bc31d90db05d20b4c6fa80b7168502ae20980070f0e1e1410f8245049e02ac83890db0c7617b430a90df218221144468813037a06fc7ed8fb520a60c949df40ab84e241e410f87850f0e104c31d85ed0c2a41ec03b854b0ab241b428180ab203e411c9a48fcf0376411c1c983a11f5654bc19291bc8157087c3c28787082618ec2f6861500ee2034163805300ee0e4c1d08649053202ac121427184e219fc373844980ee108e365880c84e3001c248867f08260b3c03b87870f0a152c2ac821f0dce18ec2f6861504e240e4815850309d63502138c623092217c4325933f11e1093e00382cf00ee3c2c24884731a6904e609c80cb261a00dc0b481bd02ad091633f92e2822306fc7d6407388462252003c04b00ee1e1c1d2855d0f0a0e9c2a9839b0a961e0c10f908920d2104c04d90ad00e6001c8588611276e247496b861b0c76409c17490b9216a0b4c9ef8d0d1a0223b422a88831a0e1ce412740078096422404d867f0dce01cc10f87850f0e012c84484130c7617b411f809b215a044485b906900ee193c47788f524a24d3c2ff8faf000e188c30f902721723ffc7ea8271037e3c52003d0b720d2494485685f50812152c3c085592152140c9b284eb000e107c6a78d130d025722088c04b2112026c856841320d201dc3c38785043e185405085ed1f5e186c6914073a0d2012c844809b215a17d41678077043e04447ad82192162189c92888ef00e642dc30a891d200e409a039c70500e508663c387812dfd044603b8059048a185444790b1059e01ce85b90690a961e042ac90a90a0613ac6a08cf10d12353a028c55d0aa613b2025c2cf00ee012c10c8fab0142014483886210222142c7a9864b11da4b2c039862b1f0d01ce03984488a1703540288077009608647d5805d0a160a6415493f920e9142e1d28393210a319c53a8ced0dba0b0210cc04b043241d49458a748433056402582cf00ee1e1c3c287810f06087c33f805120e218842f8864b11da1cd45098d3d1a6a1a2467686e70a1614dc97b907f0432407a285c0770a961e042ac8615047e142c28e907a8e6b014463344ed9efe130210cd2cb1106102c10c91b711fa1cd439c88e11aba1a046a440518096014220dc6312d2d014622190850dbe5a5a025c2cf00ee1e1c3c2821f115e012c3058f1b0096182c20d815900ee087c02895030f0a1e043978769062a42a485c84ed001901460ac87870f0a152c2ac850b216e3bb42788a1b1401012e457841b0096056416780770a96156450f86150a163dec310805122c642da028d197247e01427bdd0ad21be12442788d40943f22bc2fd841b0096287c310864b255e23bc2769251232e42a250fc8af0bf6106c02582cf088601dc3c2821f215a124469a8a17259e11b4445805311f6091414c93a1205a436a457c41b115e42c450f90ad0c42348e95784ed215122be20d8159088601dc3c38785043e540c69186151ef63e0c2768d37143622ba7c1c7870f0a43043298667142617b27bdc0770aba154c2a585590c424f9c8998f79a18a223c78b4d2388360564a81844300ee348c32284691a6e13b427890ca9a47106c0ac9503059e110c03b8f791e7e13c469b8a1b08d2348c03b87870f0a087c447861114023d8a7bcc0770926350427890f114ea1b6c86f4f6da5ee5a5a44dd0d70ed2000a20dc0770a96156444d80a10a06106a79fc07721e2223c7b64f1b892234d450b8a009ddb34dc27590a88837106c44d8077014242dc22190a909d634dc33384688c4f011c3134a1f8dc242f220dc077113602842218a1f0922106c69186db2d2d348e30580770f0e1e1410f90f11a4617b431b86312066398689d90ec9a47286c27590c4883b025c3fc92512712431220dc493092201dc6338d37083610740df8d231ec61bbc7794d2380ee223c86b93511e49319e221846894eb110cb4b4a1f80ee0b3c50b8d3508861e1c3c2821f08d2182c500c6590bd9244e03b84910926243e7dc888f1e7d226e7d8844300ee0e4c3c083a1043e540c44d86150c1654bc7de84690a39226e22187870f0a154c2ac889b0a5a3efc28a8a1f1a7222be63385ec9137226c28b88af1f3e18bc7ff8fa49137540c22187870f0a154c2ac890f0a5e3ffc7d2891311fa3ed444d88f523e5244e3c387850c6617b450d876909d63ef2487ca1f1a7217b43198468915f1e143c1850f0a2e3e7c7ff8fa500f24bec93c889b068e23d43b291f30c663ed244cc66721b9003628a800d113116e60df8fb48a6f4b2c3c38785142617b43209199203d147669e8d370e16343a1a7d0530e62110c2a9839b074215647ed853706e214741aa8d22859f01dc167888f0aba152c25242cf80ee15742a594ed074a0e4c50040bd80ee02f404d83a5072641c47d992e710d509d604d821f0c2e24748178077059e3eca070c90f12262384402801501c102667948f01074a0e6c17480988137087c30582f681330b4c67e4077813201dc04d908884e301a49ad407784ea09c403b821f123a18541a78cef0082437c860889126c90d3e1a7809b20d10d3e04d809904ea087c30b891d2111026e03b809904ea) (ReplayFast.packedGroup 6 0x164c79e8fdd09661c141674023860e025c2f385e10bb200ac0118031113226dc55781c9079205dc3c1850b22b60cec8d4823104ae0a5a285c3f529490d2604b8348832f025c20981d3032e0d264d7820512d9065e0cb80970a160d244e582051335142e04b82ab1386124e102898e86930d24249837909ff299c09c8a068927164c1d98492869315a41d9809706921e4433f94850e0a105420884ff027226dca138231147a1a24b648a9c89ff268c10289528693065c495834909db2abc24bc13914590d2649c85930691124eabb887b12720d269d68731069111b6393905088931cc4aa2444391322a02211c4150822506209bc203026d107e04b89ca8557104c20a859d09820aac01580310422080c54c441d812e26da20dc72f0ef110664a3809713290dd6485880f02290d9638f8411082e586a1a4c413082e462a0cbc5a7032d0b3e2d988bf29090aae2ce82aa84eb0f1c8574271a4763e32127c21b043a2162121c3c12945065e2098417032d04e620984110cda5a2204bc899012d049620984150b52049426040bd87ba1012055c3bf10424834a458a32812f25e405e8aa50aee02ac04b85b50b2a07fc4f1409788222364410920d012e537489081590e0a142454f813923bd02ae05583bf082220849068a3310760354a45867f09522a72055c0bd154a104c20a8417105a23640558a9f22ea2a8c2d080390982062c08581252cba278a055c411082e086405585028433104cb3689290d8e042c0928aaf10a6278a09cc821241a53742789120817b08444bc40ab8a0a028638281592369026e36384be813303544d34097a41a2084208912129ba1c140ac84ef0a122a7a03bc04f21f501ce2fe884080e35ab450540678e5a42ba028c04d0849012e030800311a6444201dc7510a59001e4838fca8007001c94980030c7e18e4b4b4003800600ec322800700ee4a148d34047877e48a441d4003800e185c00185352d2e001c30b84110f0a087c816403b8006001c0238467218200ec84892930c2e10443c3878520a6012c7b6902e808f000c01d8047000e01dc8d38fb310d643dc02886a3212901460bf84e3062a0e4c1d0833f0d46226c7dc800d2189012e9d2913b21ca18e486d403b800e106423180bc8007000c00392930c2e104403b87870aba0e9c2a9839b0a960e8410f803b1e223c1448e92d70c763c041b78f3306a6026201dc003000e4a4c30b84110f0e1e1401d86370c864bdc84893f3213100ee0018077000e3ecc14c929319de09d484890230c6201ac27f90988007110c3c3800708221e1430b8f6d000e4a4c001803b008e186c03b80510c6218e486b888f00964c0a028c04700ee0144023800700ee3ecc89d90ed21b6199c351886a8077110c20d8f208007000c01d8f0122763ca201dc04700ee01b403391bf012e00ec038888f1cc101c689d8f6a80cf011c03b8051a06640dc44791411e91000e3228047000e4a4c03b863900a201b40019033111e012c8e24003800e01b49498639008e000c03687d91129000e32280770096223c001891f20ad012e01d804a80a3001c94986391e023ccc03c891f1e09011e33f804680973d8c7a48f7306ca3d3a023c0072526011c04d863b0dcd011e00392930836001c30b84110f0a087c81686e6800f087c0258067123a17bc028809b008e001c038850d20e101c60288047000e01c4448884c80e3012c04d8657008d019e028804b0136011c00380670be201cc80f807100d63e1c40d84bb20f101ce0038051008e012c04d8067109a4944477926680cf41c481780410bf6124403992ce80a3012c04d804700a241d486b80410bea019c81980918c460d22033c051043e1e143c3804b08260244876863b0bda1854878804720ea010403b8f7f1f2a019c20e409180a2012c04d92e280a30144025809b0826011c00382cf00ee1e1410f888f0c2208649db891d0c7602442498f631ed63d242fa897c8123087c0258611123a026c0239071049e407c03588c280a3011c048804b013611cc16780771a69012e0238091000e0b3c025807720ca014423680a1212a223c7ab84931a690286025906500a2001c023809108da0b3c03b84911a690146023804b20ca01040038051212a17ec24892cf111623ec05582992742028484c40ab809641940038051212a124402380410bf64b3c44388830c1601dc3c38785043e225c01185ed0c6618dc84f90230e864122023c04b008e026cb4b80a18dbe429a028c04b01361b848534047809602847888007009641948488047212a124402982cf00ee0e842ac821f01563d5c028902310c6285c7c5807b02710146b4b807700a102ae2fa84970c5202ac84c8f7f1f15011e02590650bea001c1678077111e08647ab8299008e124c891888b24a2201447788e71f1602ac7bf93dd213102ae95983748143001c03b80ab048602847928f0b111e09c4779861d06e9028620982cf00ee0e842ac821f00a60204050824f04e243b420f8f6702723e5443184232065107e050824f04e243b42fa80072246494447786470c46112481942718826001c03b87870f0a087c44786110bda186c31d83751ed5093e20987870f0a087c83a90790c2218ec2f640a1859e087c05090750c22086448e8299203e0b4c32440a18c3a001c03b85f50c8e23bc928912304e24c941278f3f0142)))) (q (q (ReplayFast.packedGroup 6 0x3fa006c00320123c841409053212201b45078365001a41c40e18fb500e643940dc834e80e7008c0019009007e1e1c3c286410bda183403990d686cb414c81782ab0ece43921a9d02f0006402401f905311ee3f6c1a88767235a437a006c0230442000c80490530f0e1e141c98781074213f4309833b1f6a17b439783210c82138c872800d21810d2600185f70be6404a17bc577066509ce25d86e684ab35dc373407b8006095403d900e84ab0a9c1528f668477000c1d2839305764ba409240ffa7aa203203ec5fb009a0a9ca36407b85523d12034c0032032418403d8f3900fa43a42fb823b04aa429c47b8fe900d203fc82182812229095600186b9203108ee3bb807d84761dcc011823b221201ec79c90d30006406401f87870f0a181c03e85ed05ee18dc8538837208501f611d910920c201f4110904306a629ca11dc02320c2000c80c87870f0a0e4c1d086330cba1da42f69105067a0c8c532407d80f63ce403e82210476429c48e80032032418401f8347235a441430690fd127606b47f4806900e508ee011807d0442418400190190f0e0e943c28393074208ec87486370bda181c30296e3220a43f415e8323054e35d211dc003203201ec35c8f3880fb0d1c001901900f63ce41cd83a120860dbc1b688f7214e46dc423934f143101ee83083a507360e8411d807b00fe01f47ce82e7208609547f4423b8476410c1108273123a19743bc860d0dd909ce01182210006406483083930736101c3c383a50f0a154c2ac90a706920d9429686411ffe0dac2f682730ef2183430990e921fa0af484282a70c06360c1bc8d8c86cb434c85383490806442428a8f5d1a710d2685390d320c2000c80c83930aa60e842ac8fe90a5e145c0df8fc306760c8471b423ba1a641840de8fe9069208ec853434980463fa403a906106a20e6c1d0824b06da1e1c3c283490c7e0d9432e8a730bd90d9612580030f0e43a413c877922ae282446e908486933fa412590d3000641842a98559221214c428c892f04f217a2155c39b07421cc41b792c683f7008c1f8828d060e48748f181cf1056548401b96792b3903ce1ce838f0675026e01180e52d75025eabd8c74806305dc9cd4023813622640fd88d7055617f4011880f012e26dc29b8a9f0aca03cc018409783f6235c15585fd0046203c2b580970b662aac1b280f3096507ee21182ab0bfa13b490481fb07ba008c40781eb0216104a0fdc0231132278a011c1f7069207ec0118365138d07ee04b81fb0692072c3c0858329dd0d260ff82030bfa0d247b781f703fe251c0ff8349130626240fb81ff040610642fe873508460f74b6c8f4111ae24e47ac88d910421cc4abd896d0c4e259a221c84b088d108e2118442912b15ac7a092ad111d065e904893923fa065c9d64891ac9a0b5413d40f381e6442a447c3b1017922361f591b88fb30fbc3ec441381e6104c26140f181e20aea445c3c32485221e3de917c910715a404248458faa13ae3338776892f049c17544239132083c4bc441f8faa1ba220ac003200a3fd4275901284331fb43c84125874a2112079c0f3055617f2079c41f024a03cc44c8a9d11321b2c20f84150b261abc209856713c64b949ff827b128220c410c81eb03d2042c0c59487096655a4011871f1555107e44c8978882b105404d84968833026c4cd441581362aba208c3c122f503ce20a8411084603cc25296c909521064496841f0136272c3578413024a24a44cf862982164b8220fc41901aa158c04d86af024a107a0fdc899155503ce0fd86290d4619fc211809b0d5e220c079899b132a221c49e920d0ad21e441de8958910f164c35793ff0f520f9c36589d69107272c4e389a5133e15a41de8863ac7e4ffa0fdc125084619fc351862910c607ec44389950ad2220c3c84887884619fc351862910c607ec04d892b1272221c5248a9705e64c7c52f48878d5e164c3d483dd07ce1b2c528488387660ef451b486381361abc4e589c7134a164c2b483bd0d961e444d4892b07ce4d4a314c6db0846025c86e8aaa883f0744314841f27fe025c49e8a471042015a008c13b0021213606a8140908b000c15e484187964f1a40dc3bb0552075a20fc41f15a9203e2c9859513f5201600183a507260af23ecc3c529cd1d0e1e084068e6b15ac2b289bc8d031b24a164657a55a1012325c7bb291918a6314899e8c93482483346318d3e50a2315d4c306d918a604b89f48137104c20a85a70135189e1f9903e8a6f05e429b46118d423f0220bc69f1f810d2620984170691182e1e786a10f3117fe1e792ec8847161c21145fd91322a922fad57b117213d2079c4150822162407984a68be303cc7c445e782f25852249c307092517863e886a1280917663908fa88a6f104420b96308a1b0f440f044ff87824e1a249c72107960cfa20ec30707ea54621a4c5a52cf50b3e91381d4852f0f74b6c419783161cc42994023913210740118899040e2a02015c3c107de101a011c02309fe22641558411082e2a9404b8197136e28742b4802b153e04e646c920d1f7500c616785b28047008c04b89b70272268a011c1f7040a252c0cb8031082e3cf414b82051ede008a167c8990965008e1ed85692d2606540114297840a2622018c2ab092500ae55184b32d1d008e1a48307004622640cb80970556105c55289b70ad2) (q (ReplayFast.packedGroup 6 0x3411087870f0a405432085ed0bde0b12020c0030a1e145428b901508063f12000c023001a01ac003822100061e1c3c283930aa61e0c1d085590bee000430984fd0bda0cec30d86410c9a14b4477883d0082343c71e8e37045e097c0248e1d0e723efa020c023001a17dc03587850f0e088400380010c2617b427e86410026010402685150589013682483211f590106036905c8003008c006806b000e088432287870f0a000430785ed0c821dd2000c00d0bee01ac00986450082415c84a90f10c424ca419188ef11da20f49658775045e241c0008fdf089a143c2014041801a17dc009804100ea02fc310932911da23d4965934f120e01340dc8fca809b0c8c50c8fe503763cb2020c00307420e4c19e82a7024a35d2009c007001a000c2ae85530a961564802904f0bee0134846932911de20f495f8fb109fa432c03d80130456011478b92e9008101360068003200a413c775800700d6088432283930ef61e043c183a1123a24ec3078613218a0cf4865807b1c7a38ec3c587750eaa1cc447b88891c3a3f5c7a3901707c60d2c64b8d7505423d92003c06b04420034003906d00a224748b58003200a01342fb883d045208bc034807a80a3000c80285f70f0a1e04846860326520c5403d88ef24a220f4028822909c61cbc034c60d00830a9c8624007801a01a402080910bee001c82390650c424ca447788ed11ea20f4965934f257e241c50c8fab1f9e06ec785400780fa412431085f70dde4ca49f38f0511da3e9c0dd92cb000d01f62fb922b00fa03fc377909b022201342fb87850f02494441e8051045208bc27183150e5e1834153909481ff17dc3c285530f0215647888f2d0c064ca418a88ef24a220f40288fc70452138c397860d0ece3c942968f330d12145475f407d80fa03fa088c8ef27b21d9c84f40ff86fe044203ec37f245617dc3c287810c064ca418a88ef24a2014427181bf1f7a1d9c397860d00f90246001855d0aa6152c2ac8ff51ff2188400186ef27ce3bf40df8fa2808301ac110800d0006247449d85ef0a1e02447fa92471f46000c7fa8221123a193c477925101fe01040df8efc81ff000c7fa85ef084a1054306900f232e0012048c06b001a01a404880ff208e070c82c814d22be3d3a0e1d04700060e942ae83930a961b748259057057a129415384911b35053682c814d0c3a45ba07fc645000615742a98281101a4f5458b4091804601ac49d86430442003432280030f0e154c1cd87810f0615640488281275e203469e8d3f036a1d5462e87751f2654fcab6892b1a1e3eec69b409180d6088448e81c301220dfc49d806901fe06fc7de40ff8ece03fa03ecfb91f7e187c03e40ff8ab2154c39f409180060e941c9907b0c1a024415382bd0e4a35d419080fe8387000c1c9854b07421564382832324560cf42818e3509de03fe0df8faa8123184c306907480d700343228003038609f41c9854b0f021e0c1d08559141a284469e8d3f01fe0cf41a487751a1e1cc41dc824d0a3a1c243858503047633b4048832300d640147f685970b26257c939853a8123000c7f88f050122406a035c0030ef60c8c18d8ee91dfa3fb4311806b12be230c12988ef0f460f8c4718943051221da126c34900063cb48099039012300fc04840ff801a191400181c304fa1e0c69f87811a7a01a41cd83a10e0a1d9c1b780ff1a3e1f4c3ea8d3b1a5215a41d99485125624e496a8f5918ba069c69c4217a46a3d920e1c1bd0386000c006864504f201a41c9839b0f021e0c1d0836d0fa6347c69e8d3f01fe34ec69487310ece55141d9833d1286343c3f995e083871f5403440ff8f0634fc1cd83a106da347c2a985590a62093469c407ba09e0c8c8654075a1360c8c824404f9af2302c06f8e3e801b0034027878500d201d43b680030f0e0e941c9807900f6182430282bd0ab2152c28180030f02070c07f851d2025070e2ac854b0a061e0428e905a81ff33b415390c520ea48ac878407b8f0a1e1c03c8003074a0e4c1cd86df00f6553437087d5057a01c6b59807080f7008c3c287870ca617b203cc0232d5a52f203ac00307260e843b6833c809f003403485530ab206f40df807b009e04fc550876b0a62119403a876d017d01d62ac85530a62000c1d08393067601d407f8079211a3f5c81588eb219903fe7e5901b20ba23ac824407987360e841b680ff1fa23f247f38079257503fe07f903d213e18bc88940ff86aa146471040759f4e3e947cf8fbf00ea4aea03dc00307420e4c19d8069074a15742a582bb0dc201ec2558fa101fe181c6ba80bf800602fa07fc5590a9614143c0800307420e4c19d87850e5e35d405fc0bf1fe2404c1928fa2817f4b7419183271f4d01fe7628c391c7a574475d407399922ed464b95d1198501b6001901506423efa006c06900060e4c1d0800d00da571413c807f00e603fc19d8023000640241d28393074215640de80b5015e3f6c0ab8037017e3d8c15d82a5164d02fe05f90c11f6a000c804821701963e44037919320e208ec97490d7054e2c9a07fc1bf001901ce0068003201201cc829406d801a000c804905300da01cc687406d80da0032039c3210b7101b6001839307425272006c0032012414c1c983a10502003419e90df0646343a006c00305023c84829800d162e01b4817835305564392036c55d0aa6) (ReplayFast.packedGroup 6 0x1abc17483f70f9525660108029006600bcb0185690ae61fb455940f1879a03c24a9c79d13f9241e4838a408c53088411182e905ce1abc314494b9ed2214a3f4c2fb0fd1251e2ba8332925b065429c94f2923f1cc4397483d879e53ea2fdc44f0bf520d61d8857503a91d5e29c9692818708842e38221044a030c3a783f506dd030e48f88eb12521fb41d887a32b8e20f44fb80c3080a55bc4168a29106e20d2061c9f7295e1e8c1d8821f10f621f49048821241a1d5c0f591ff2432062c0858159018520f649488eb123e1e8cae394af0efa0ec40e282210446089410f95450f521cc4496887b10fa4824410920d2ade47fc5199219293620ec18f80d5088e0a8c1b78373107a45dc1c5818b05760b5c8fe8c68925b571caa2873107620884202956f06e620b40c591fd0f9524a64b188371409247e11082251de12476905882c922728144fe890f878e243a2fac4d10be9243e112821f067b0cf4050833a9217167ca0a490790f623f6904893911cd23de10f93d1134123c61bc88ef8766424c3c748ed8cda5712475c79d134123a690b840491c30ec447048e790a655449ff48e18b2a15ac202833310f6035490481eb02160502461c5690b65048e110822307ee048a45fc5930f5122e633486e68f9f1f3c9cc48af8002094244ec3f9113708841118f748a1b162c28646d58daa223a44cc939088e0b343d44897945220dc4cb485d85aa0b4c8a2412382460b9a42bc79d108f083c4a740b987860084111821f005e02e43f1483d844208949274837816a5ab241ac3db044208944b1837912d2171c4c2859903d2062c1b6837307ea1cc47b28996903315e4407c7d327311fee3ce8a0a8fdb08443f5c79d129d1f6e1bc920b2af11f2e3ce89cc8187030c0e047b7a41a20841dc956f23291e8e1ed83dd13ed1e7633495c48f171f2c2be93988b8f06b42e3477b8e3e483a3aec9f107ee29723acc5a32bd51d5e4fb91fd15991cfe11082232b8a1b6c17447358e961d140488ca48e5f0de4b0f47098d1a1c243da85450aa2494c1c7867c8e130e2c1cb92530a9219f237fc75d0c391bbe1bc960c84ef02bc11982768da7095c94146cf8eaa58e2366c5a1089e4cb235fc83503d11ae6236886b28e11a4e3be856f10e505a62c5816903c119c6a4384c303161abc9a0464f8bda1eca28ec5910a3906be26e81af0a611936016802702dd19163ae875700a118de2b58f408c67164c2b287ed1f7518be22780388c471d3438982b50c39188614680e7025a4fea1bac3750d690b3e1d882cf111d187e410920d2b5118762d187ae8c13208490694dd243e1e3a2fac57102c617d215ac6d30d9a0142158c2b1056a0ea2301c6330dfe01422fec0b1014a00da2a6c79b0a8a15343d99231043117ee92b93368bef1cb490745df87961c84ab0414d8bba0c1c2ef85d3029917ce1e795f313a2494c34a80508bdb18e4929867500d117a61468f0d247916e633a863b00a1154e960928f0e5d14f60a5834b109620640cc453b8ce2031c24484cb10ba229a29bc065194a0e341c5929d0f621b04048451d8aca16ca28bc93d1282208441881eb0a2b53743f58a328a0719a437544bd8b3612f2276c81f125613b227ec42b01f2129a276ca331076035433f8fd2897b0fa4904893910a61ea408586af1fb10e4e1d087810726000c19d872e8967169c24186cd0989016e02d84c90882184c3cf402380463c9a252c023097905be011816e8923008c867446580464d8a22fc02326291136011968a884b008c3494423804656b220cc0232ad909ae011826a882b008cafe4413804657fa201c0230f6d0dfe011879c86cb008ca9d4353804654fa1a7c0230d9d0d26011938e8347008c0d1432780462ada162c02320590aae01194c0854f008ca7e42a18046539213ec02323d1099601188e88253008c0944253804643e2126c023228d04260118108845f008c9b3422b80461d62114c0230fb5086601188568387008c7aa41b380461fea0b8c023276d05360119034824b008c35f41118046411207fc0232061038601181b2817f008c92f409380465152048c023289101f6011945a80f7008ca234075804605c2036c023272d01ae011930480d3008c9514051804617b201bc023006d01362d1874d0f5d0126070871080830154040846308be14d4128843c807f17dc7cc92be802715a42c98218801b13442b78a54800f45941b882648003001c035822100022474309800d0c8a1dd4006800700d60884000891d0c26000c1d08393067a183c49d80130aa61e043c185590e6223dc01f8e3b1c7a1d544448f47202e325c6ba8f9303da24ac08588d12ab238ca01fc8f71276088448e86130082193c47a934f007e3f941918fca807f02fc01f8049064606fc7964049817e06fc782403f807e4df2020c0bf00060e841c9833d0a1e19143c09013008214f4464889c8083138ca66851c8003008c009800700d60884006864500061e1c2ae87850aa6152c2ac80011ff218840208049062a013432085ed11ba17bc05f932911da4b2c4838a3f1f8a06ec77e404d8ab2157400185530a963fe402087850f021dd4309872f09c6454429e404980d6004c00085590aba000c2a9854b1ff2010400680070c8a0e4c1d080490e6214b471b80930ee90126011806b002600042ac855d0006154c2a58ff90082))) (q (q (ReplayFast.packedGroup 6 0x24e4aaf8153a6d63d9203ac4190d21008602e85088017002c36581170b4200840a9812700e9054e26a82eb02a64ebc1a1933a82a71d541f8891105da21741c783a3074a094a08bc4d50b4200ee22c803a80eb04cc09680211032002c97f86cb0b42045c3aa8153037601d410a87d51e05045e099812d0042206400592ff0d9613542d089110a5a560c1a18117037601d436881bb0abe0e741c78253852a564c12984190cba1dd20ddc39b074a157a03ac4d50b4207242c2869100ea202c18b8505090614b401d88dc82a713549d7803b21e5008697f86cb04425534175839907360fb4093825102a61fb4010415389aa168422793370cce11c499d966d0dd606ec3b3920e8043176c010843d1fc20852005c669109219a400586cb0e8e57140a984d5118e516419346d187da08520a9c6690d961bac099812d0cd25714005876702a61a462c28075241d054e3e987d5024e4dea005c6690d9613542d089110f3a254c4b487870da21a4424182950cfe002c2b085850eee1dd494287d52b460f4c262825705c2054c1d449698f3a13542d0852d08b219a420c877486874ebc1a149678dd619d4376405384fe014c13c411386ce0d8c1d440c180de03040894963861a501a35bc08d0d6d257e128893a92b31d24187837092a7160c38f87c9194a1a64346879b0ede0e3432991af00a124a626b91cc923b1974abe42df87a20b7a303c6070c0a1e5a489c3550331243e5df8fbb177123de0e6806d105523b61ee85932bb123ae8d384a88e6b042c0c594868593042caa940678e6a35241648d4700ce24e4457d54511371cc430fc7c92465019e1648d470c3e34840338d11075a17ac5e7871f103e21ec52091ff02b20c841928509234e1f248e442c98c3e348439a8d490efe0b242ca81c71136350c4758705115e235c49585b50b66580c69a929b0e623d940f69339127a14ec289c51310e522be6a483db0b2a482449c81eb27fe0b5445748eba90a24ac16188afab1e340a44dc61f1a42221e3aa95828c3f1cd46a482c9295a350c4439215179e226c30f8d46913713542c1877b1dea05646888379059d187e39a8d49295a350c1648887242a2f3c1d8861f14820de468894370d71187e26a887b10fa3e4c2a2861e910f1c14393871f1a22351c1d692d529091cd650a83db0b2a1cd46a383b30f7e225c69088870d7e0de468887272a2e1ae244bc7bf24ea1d3c35d86c108321dca443c18b032a1d646a14735942a14de3dc87350e3e14da164c567059252fc1028b18859315942b582c917a2081458d435d875a0d721b2c3f106c90e4e3c283928563000c15844fd8b1213f22fbc5830bed21761ca92448d6f000c35b47098f761c22301c2250c051dee2c1877a835f16940d7464d803e1932033c3cb00cd09361cb824c90ab1a5c84b483787764fba153c0f7054d1fee3c093ce86bb0de41ae47eb876e48621b2d54d06c90d4e1f88352864f168419346198b2e18623f1c17b26451f6eb5194da88cb0b142324045808a4842150c3f5054109361d2824c82131efc08447cb816e11ca3dec251229a073c0e6845b013600dc21a92c88c8b168c32287b28593347416447a3878a0fbc327475d861e1c0a39fc4d50c5d193e3de864f110d195e2d095588c571ee403245eb8e3e51022f4c7bb2725178eac78bc4859315a41648b2088030fbc3e182ee864750dc45742c98ad215ac1028bd6857320341b940c3851a420205cc6570b6500ce07a88548053254c0198028805f21748a482d123a100a601789530446087c05c87e3057e480c1d583cf079a1fec49480d511d61fb420083d9018603d401482b9038a0354110821f0efa28cc40f8829126e448418d8323088e0b24165813b2261030e3f688eb043e26444c58541018625a2200c7ed11d6087c52e840114ad02e601789530ff602e41c58223043e0aec06a867f0d421fac111821f01e223ac4d382b881fb1e04af840b98cfe088c10f86a1017203c447587ed01fa297452b89a701aa0aec1e38929080315040618a4c81fb1a8410f822301e203f415cc837144903f61ec88eb0762071433f8221043e1df441d8047125624d43f8890f29ba24a418c8321088e0b2416691870dba460a05cc00b0bc6176c11082230bd6089410f80b9075212441e6892911d626444a785410c5625a205cc00111da253a017c953005e02e44b7812313ba0884111821f057203f415d42b9843e088c07889b1080219fc06a82b9134e53ec54744018246277411087e301fb0e2c903889d152502e64a98033841e081c05c402f92a6088410f80fd024600bc41e889d0f4620dc51289cd122628a448e95c711cd00be10f822301e223da014c021005200cc0178333128e15ac55940fd81fa10022a0c3b10fb51006110821f08021a8c36585e88803087c111956b05760e2c44d40fd8442087c07e83b3075a20f4512924b14d903f6111821f079a0aec07e87e30cfe20f444e840111360fc444b879d144a282496a89588803227433f822308021d741ee873f080a150443e920d2c06498c4f8475d83ee27da39fc2c70442088c1ee840510f621f449c920d0f521abc17483f70eba27942b996028803227433f82c70802257c4b187cb127a48344ac8a250eba1cfa4b1c89d12be164c4b1820913d9258e111926292bf28a44fb83f70e7d1f2e11082230f52) (ReplayFast.packedGroup 6 0x9442dc812100211cd637486d78e260492022c7d31e2601122cfc6710a5314647b24045808a25ea038c47d0af6072c2ce8f47026a3f6499686d722f214a40008560808b01c4a0e8071008a15b63e2859f0d8e468478385b72cda18fca0d40718ada01c42bc87ce8adb080c108899313321eb41ee85730efa103c20681c51292166c4b7867110ea21cc2a1818b128224d4416882927fe3d948908853106a1cc41aa82d512d60c944ae87fd12c901c6101873500e2248410482110ada1dfc207840d128a07141d889490b36227c40f892b106a13bc3e0878f132501c6490873500e225a40e3859b0fa608442b6840f08121dfc206889f116613cc382881f090e01144a2957b1f1a25944a9895692df071c207840d0ae65034290496d8efe103c2068597256e3d624b4c2111291254e3ed91e0929f1d544ed4045842201123cec67f0dc50266213879d0e0a415489e867f01324ad2492c44f007243fca4384db09ba1b7cb1582c50862099247bc15901aa561a022c0450406252245ec21112e11f06207840d0f5a15d4108889f103e4d1c7c689568f5b08241088944808b1e2c0224671838e103c2068543106607a229fd3b1297114861d98a4086a3557c0f483db152901161a885210ce201143e2859f07b61df40e3840f081a14fc439882d03d6042c3638f068a7f158c2db4045808a0d4433882110a4216b43e989990a7e158c9cc453f87b61df40e3840f081a21cc29f893d105a581c9d6453f87661df40e3840f081a21cc29f84668ce3166c338873584222662338c59904221f149cc8547130e17ee3a6933688cf0f6c2e685c5127a20b443e8f6503d24eac5204045808a0d461088992808b119c022881911ee0f6c2ce8209137626fc45e87350b3627243e0874d2c3216da022c4670812102c02285790b3a2494227908d2676422c8ed880b035606842178485006d0116233804506a2084c5444351889e102c8f28213150e1f043388a94808b102420589212ba2249422791db23ca19c42fd810b008a404487f91730f5a074c8968a7d23aa0d448e54045881610248ed83db001e16fc0c581bd03ca443c4169209104213b451991c7008a468a2fdc44f0bf61b34a4384c3238e06e43d68767068229c239ac1c7081e1034349882d03d61cd40f44671838e103c206859b0ce21a4c085882d10a524961088986924308444c0490f82b223f605b81c0917b113c4df45218422084c4b8451f8216113c33844678b32071c207840d04220824233851f13261a4c2bb8573137626e421384090fa6478228fc40f081a21cc3be899288cf1664207840b117a148428f818b0e62119c1048211132615dc4a244678422264c1048211038e103c206877d0a8621d4414893511fa19b423381c102b253744a244678162119a47ec7750e0a4484a4288f688cf102420584672312476a460c40f0816065429088c11066419a47bc209042626ca46ec5a52675232631f8040913b08d43308280912f0c1ca9780ff237121761f8825705d20e7447248579dba3b9c62895d11c9d211e4878bae8ff7482449c894a8fdb1a843dd94288053045c2c281c9089e00a23dec1170b4216140e484d50a5a4cdc014c45b0002202c241848500511e8e206840f10e516be1f894108247109c2c08179143a048c2d784d909ae01f4074857f28111e762c091b52242056449a94a70b5d1b4633384728d23021c497464f8b26165466d46458d8e1a8437445fd87de0f142c385fc85e30e54178453f8a7e232449046298e0646bc2a385570956471a03ac60d0cee0142014c02900e914de01485368c4700a447b45fd8052193a2f9c0290f4517b601486448bb700a444b45b980521ef22bfc0290bf9155601485b8856b00a415a44a5805217b2232c0290be511360148622829b00a40a641fb805207ea04dc0290135008e0148022887b00a4252442580521192211c029089910660148424882b00a4211441380521062135c02904d5100e0148414874b00a420943a38052100a1bfc02906fd0d4e0148352869f00a41a7434980520d220d1c02903450c9e0148326858b00a416242ab80520aaa153c029054d0a8601482a084fb00a413e426580520992094c029025104260148108845f00a4117422b805208aa112c0290ff508660148218838700a40e14171805205c2092c02902490446014811081ff00a407f422380523cea070c02901c102fe01480be812700a404940918052024203ec02900f901ee014807a80db00a40364069805201a2028c02900a100de01480368443199c9da421f816e00d2091d0bf0aae496a078c5872b7d01c62bf880e80531e7401488470746048a014c02910ae282a014c071129e2734110822507fe03c410f8a2900520bcc14c8a03120e18a41f891810f92177a10fc02905e6227450140f18446087c1d783b113fa03c44d0407180e208144a74071939a215c5058a25044226843f68577144208541d189fd00e20e9417982a91406580c44e892b11fa28a21d2c3db0aee16541d981d7103e48240f5810b028202dc507407194160f6c2bb83a313fa0ecc3be81c70442089406a813f03ae269c199881f241247f40c5829f00e24c84223834b14110e8e14c8028824727f450582f3129e048c501439b873215543da43438d8e4ea20a9c9392412166c0a981e884a7062c49241bba412)) (q (ReplayFast.packedGroup 6 0xa844f787310a010d26022887315961eec1a4439b83fe26321a4c74d0b4601143d9861d072a0e2c1f783f9151629641a4804510e62b2c3cd85470e061e64022887315960bcc52286a705690d26022839b157a016c3a685a30f660fbc54588cb14f218744398acb0e0a1bbc1a48a6a873701143a685a30f660e641c5861d10e62b2c3c184d50b061e6c92985610e521c642aa93b0844b1e0c3da839b071608942b0867724a5239635d87088f3f1a9c3cf4873808a26340ff804513de21cc2cc941d158921ce02d80452a022a2c2bb840d081e1df40e2889f103e5374495887b077e521452087910e0a0c9433f881b14d6291451c8a2289ef016c204840f02c613da0e7c581039d210e227847d296d20d69c5819880b7016c022895d138102be057867b014600da292d48d14f114063978a7882cb099408c405b82ca016c4be44498e4e418a0fcc19520ce4aa4292416580b626d40b2805b038e262a0b2c05b089226fc2c8840f081a210c4a2820f136605943df87c9006a27244e289ab0efe20d41dc887312561e3c49e895682cb016c4a2866703f211244df8539108611cc4dd8591001e0024207840d02ca025479b887303fe20b44ce859f20ce27248cf89ac82cb005c00485c50b7e1fe49a7881111ea0594323915d0a021de2421c05b016e2512224c05b0816113ca0e81d3139226b43bf859307c601d4224893d133a1e8c0d3892521411ef621386d08c63042c29fd43d203911262c9877f038e0fa433887a3031624f4a3e853280eb113c3d487a70d5e1cc429f405b80b6081c318405b8f7a07e402d89a5040a113c4bb405b80b61ef40fc89a507ba164c3bf820503ee26044a48565038e19c43d1818b127a1124299405b8f7a23940fc896900ea2b0429c8aad1592113c20b866700b611a203ac1f911ca1ef403a89688ed31ee4026863b012505a61e8850d02d205d401b444d8372143207cc0e901f200da0a8c45b007101d62d3858b0f0207243dc84191f5250a4518846500b61c4c38e8075056a11342b087af09c21da4016801f004e05442868103027604fc239884292d32b4c3f7cabf0a72264227ec58908fa1b3427e94b9010600dc15a80cb1e551ef647287bd0bd62b4c4c2941d0bb61efc5638a7b03ee103c20589f320ce065441787ef279a14923dec8e503f217ac4b485930efe1ef45638aa90b3e159c0918ab88f7b13543de8029286600e2472c8e503f2081410389b7138625c42ca877d0ad2071c3d1882d081a103c44f892b290a26643829215130e176c833896a938707dc4dec9f913c226e636390ea936f08144cc941d133d26c696d84f6935f1aec10c49a9802e003c207840d038e0f6c44f867110f606641aa840492272b2429c8ac08b3f103c20681c7256e167a472c1f703f223944d481c7122526a62c985690efa103c2068873127a167c489c2051291167e1f4859e91cb244c47249a5840a267e4c385391301266e4f5853913d125be5448539150d244e2878205040e07dc4b785930ad21df400b800f081e10344c0894912e2071c1f48671133e0ecc2338873124624f49de89132a8925be2c985690efa103c20692150e0a25244b881c726da52124abd5450f5b1c14aaa4467881e10340e3887308cd0c8eb00846908520b120fcc7ad03f2266c19182050ad21dfc4c4896e91cb08144c34323933607e43d6895703ee08144728987064605e44c043238efe07244c089a513e626242b38323157126963bd898091cb164c3bf856511ca27ac4d189f29337266c3d649a38f92024c3a894d893431abc429810b231d267e2cd81c7081e1034290869310f9266e022895c932f094423e8785000242fc03e8427288526162ca89688c6308144b841f98f5a255c318898503f22646a0e8ac683f301140fc895d840a26320fcc95d283a27ac0fc8986930b255c3d68631130a2b4a4c4c40f081a071c2ca916c930b0114567895d03ee27e2318c7c9130a50a4318869f157518c64c289890c622ac24c4cfa9131250a22fec5a30bf9263e3e687b915292626306844c930b121c2f580930f92016c4c28a31159126164bc9443155925e6360804c8f5b255c4df8045138225e42b385650ad226e44dd89c50f021eb24bcc945008a27044bc8593132226224bcc9c912ae50744df495d8b2a25724abc957008a27042c8898f130a26444e48979138a23944cac7b921a126463bf88e4931f255c4c5c945131307fc4ce498592ae01144e0897d8aca26ec2b389b90ad234744e24957808a08144c68957040a25f44bd85670b2207dc4a488e511821dfc4b5864b133125f64c9897d124216444bc896e93071e4433f884892fb01142b48573156925e63be88e492af081420b895712df07dc4a4496983ee27ca4abc9211326071c2c8895692bb071c4abc40d081e1df42b4887312a723644614921808a2632472c40f081a071c8b648bda39a136413245f38b0617ca02dc3d10b16016c286805f0c02110430782de8a6b0204b688534906b103c206877f0b2e227a40ec1c50efe103c206857710e621d449e89352b0a1e9a022c213008a22f2405d4dd0aee20723e7c20113cd1eb63d682508f830c1c47241cf88fa202c26a81cf039a1f040d5845b26751f0605f8037086a14123d6c1cd039e1024205908b20d6116c21a8036897b12f42764045842201122dcc0010023) (ReplayFast.packedGroup 6 0xa2c4044383841e0e0a1a8c05b03f215ac2ca840d081e071404e854310521fcc419887500be143c2e6800f06a228ec1dd8f8d03aa0e1402b83db080a47f414e8389073f0c6429e438582ca2ab453f85fd15350d461e7887f08725a8c3098798813b017c20590a502ca0d4420590a50a1e05942e6800f0b8a0bbc3a688cb07f2441c444873b2082248c94b809d20bd0e0e02f81e300b607440228215080205941a8c44f1559017e0fc838306a20e7c02f950112dd017e1c1835100be078c02d81d1008a0ffc10a839f0f721024841840b214a0e1479b800f001202549a788f50816429420490830b8a16fc32390e708c244e43488342870b02dc29a405f80be0e0c0fc83510b2a016c2b581c5081e10342a18833070a47f40c5899f038213ce05b80b52d690e160fc838306a20e1202fc38303f20d441cf87b90f02016c02f83b1070b25bc107899e80bf05640fc859500b615ac0e2840f081a075440f9209113e0e140f4805f20bd0e7e0b2891303f1017e20485c50816420c852805f037e3cdc7f9904119de0e7c873435183f216540b2805b0ad60714207840d1f0213cc2a188331052183c54a835123fe062c0ac8aad11fa2662307c71f0b06016c0fc856b0f7218ac952838b075607540ac85090a0e183c2a787b30f6a19d410c44f382ca13cc55687c902ca1c7c9bc8a2a89e71c7c27187810f121734204800f001216fc20587b90c564a9484190a51dde440c1c6838b0c1e1c3494e89170aaa20043d8809511923cda1c1c1f902ca016c2b589890e5a0e0c271805b03f215ac4c485950b66235c45d878902ca173420785c50b7e102c46096510e7a246c983870d0e3e43221c1c05b03f215ac4c483830b2a16cc46c882103aa22d446b88bb0f1205942e6840f0b8a102c3e788c12ca21cf448d8811260e13ccabd8ac10c9629da279c05b03f215ac2e68409002e002420785bf02ce1c3c27947cf82ca1cb64ca8ac882cb0594396820f12ed1cb60b282010f9e1cb4207840d03f2016ca27893d0ad61dfc0e2859322da1cc47b287a713360f8c4a747cf908a0592396c16503f2164c02d856b081e1034a2788d90b6a1dfc0e28875126a21cc4148f81116607540eb815901aa1cb4890879129161c1433f930f103a4a1c3e7481d80b607e42c981651f021cb41f487d510391cb63968164916705947c0805b03f2103c2068593289e24f41c083b7077e1e9c53787310e4e1f543b9459f8e4e54f2024c32510360122233c7c90ee61ddc3748713035f194c048416582ca22cc23381af1291119e0fc840f081a016ca27893d2a8a15ac3bf81c50b2645b41d8859f13524e2c23341af835e103c20681f900b6513c49e83dd0ad621f41d895450efe07142028873105244dc4ed8379069a273c4ec887727a20a7411889d2916707e42c9805b0ad6103c206944f0efe07148b6882d127a277c9ff859f10a6557c7b286af1512042c0c587310a7d06be0fc859300b615ac207840d289e1dfc0e2916d10ea24d4416893d2a8a1cc40d7818b035a47f44cd861f13e6278489088a58e0a4a6a0d7c40f081a07e402d944f127a164c1ee87a90d5e21cc41491ff02b255143988373038202dc09e84c3023224eca39853082cb07fc0b283f3034a25c40fc859300b615ac207840d289e1dfc0e28875126a21cc414887d127a0ec41ee9545080a47fc39891b912ca55ec19289812936187c4c9416583fe07e42c9805b0ad6103c206944f038a24f44b883dd2a8a1ea439886af12d625b44c38951034e4cd40d785bd02c9197e32f86ec90e7016c0fc856b038a103c206877f0b26150a405c05b03f215ac206840f038a227c40f880b00b607e42b588cf0ef6298c0ac8a5290172a1cabd857114c51cb610789928e07104c3b8865d2b2a0142360c30f1e6915c6a6a8eb50e4202443a887728a9b1e047fb8eb507961c842a385450d321a342a68219072a1c0c3d786c10121149623694710e4e185c3b995170ef2086435c86690d7621547d944f795822b4c95284998c3e1a64346839b8ea21d1c02841f980b601141cd8ab503f215c42bb8abd1a3a2b2a1f7c4d52c1107e6022872d008a0fbc545880b03f22b3c02d81c5081a103c3bf887512824eb439885431066227c43d888f0a4a0d444298a5906aa042c53c963914450e6e405804500b60fbc54583b103f22b3c3bf81c5081e10342ba889f103e21ec45288b31256126456591210f22234433f8a45073627bc447852503ae075452c80d5064a2314535439b808a0e6a24cc05b0aea0114204840d0f9213dc5358eb5287e19fc52280df093113de02d8575008a21cc52285ff0c16160c38284f7157921ce02d8575008a102420680df2502126455e867f1949202e02281f9159e166c396c39b13dd17ce16281a28a4b016c02283ef151607e456783dd0efe0714207840d10ea150c4a088331ef90fbe10789208693016c0e2840f081a202a150c705270d07e6022887315961ee429281f9008a21cc56587b906922b141f789ef05422af402d964b14d61c843b941f9808a0d2456283ef13de1664207840b0e621d3c0fc8a7887df011443995ab15950a8602288731596160c15083ee8a030ec40ca85990d7d0fbe3dd962524ed0ad623e92b4854301144398acb0b4e17cc54587290e5a29ac38c82b50b4e01141a48ac510e62b2c3dd95ab0f5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ddcb01948524aa2c720b2c3c701022d1c5d087fb1256207c51994dd1076448406a81590cfe1c14160839d067d02065d08081041a2d641a48b33076a05941038b77163a503c5b48379120e096c04943498c220592106d44d02c902065d08b9f01022ccc0b2820716ee2c741068b59077a0fa43bf81c70cd2503c5b4837905f62904483887b10fa092c223885f06ba430c1c3420d82ca2c741038b7707920ef43e08b6925aa23441048177171a2e74a1585892386526c0f0870500463f72040cb9f17420d245ac83b902ca0f3414680c3171a15cc0408b77041a2da496a83791f761e3c3c88907172a1c1433f824b02f20af41ae873106a3142494d886a841b577c58e4081841a02021a4c24316ee0ecc0b2828d29220f340e4822f16d24b541048177173a4a542b4949b0f221c1433f8fdd004648ba0b2caeb06a22ddc1d88165173e0e445ac834916660e7c58e8b8d0812482449c88e704b6095c5b494e107161f241bf4409903e55ec68e8b94869305945cf87c902ca2e7c1c88b5906a22ddc575887f171a15d41a48b950747160c2ff434982c655ec167881f06f20d221c8c165173e0d440f18390873f3e3406f809d0692207a1c8d22104290596575835116ee0ec42cd83e907222ccc146816516b2571c3d486af073e48e4ab7838b111e49b443d439f87d220b443e8853080a042c1bc82ed07e22da21c8caeb06a22ddc1d883e90efe071c1118b1d241224e4473825716d24b54a9c883b053e111a0b2c16516390d46575835107022e7a1c2c3c529d10e061e294ea86a30fb41df958d1666088ca708349ab1e2da2111c577103e24ac40d883a841b15a41dc83ed051a49b449587910cfe1b2c20f41f9871e45ea0b2c3c7051a577c118922516d2405c06a867f134e2e7c3558b8d013a090c5bb409d8aea0fa44a38f4b226d02561c5927e810308345ce405f905a24f47b2955f0e62062c44640458faa45ea004c165008a00240ff899880b71ee42a64049903e235c4958a33291616d2022c3fb001300240b289bc802f08c49e8401582ce1c443f389148013016c0fc856b001201144c4400f816a0502004c01503f2165402d856b038a103c2068017001e1df41df854310ea1e8c414893511b244843c8892700125404543400f802e005400787ef03f1005e00b80458efa011200bc015001e07e42ca805b0ad60714207840d0a8621d441989350092005c382912100be419c53d874f0e461c541d1405f80b60714206840f03f215ac2ca8875126a012400b87052242150c4198015001e2b1c02f91fd03161d6202fc00f00b60714206840f03f215ac2ca8875126a012400b870522420054a808a908093016c0e281f90b2a15ac206840f0a8620a400781590692294c0bf8a6e802f016c0fc856b0b2a103420781c50a8620cc00a8783001e142400b838107620edc1df8671152229bc0c584ff14f6419c56384d50b4624440e0946b0a5e020411186171191005e00b805b038a103420781f90ad6165443a89350cfe20ec022c015001e26e4554401780b607e42b58595081a103c0e285431052075c06a8509261e21d449a84e3002a003c943801710762aa42d386c70dce118425f401780b607e42b58595081a103c0e285431052075c3d188d90b6a003c24a8ab900122a0c107897a8013016c0e2840d081e07e42b5859510ea24d489087a311b216d42a1882903ae12540ea87f30b9e173400485c50b7e172c1ed80490809005600781f90b2a059402d856b038a103c2068ad30efa0efc1a4854310ea1e8c0ac8829126a23640eb91210f2216d406a948b0e0a249c33f8abb10062b02007c05f001e13542c187c9002a168c00b9459008a1e6c38c80950c3a1bfc1124095894a155429640458b460e2c1c887b528a617b200bc5a309aa160c3c0879724a61ca41c583910bda19e43da40158f92059400784e300be1e2427b400f80b6005400b800f0762027200bc01507b60272007c01500be078c02d81d1008a02741ff821506a202dc00780170a561dac238401783f2016c2b5804503a2078c00a809d07fe0d4410a80b7002e52a40ea401783f2165402f801506a2207c90482c903d5003e0f1805b03a2011400a809d07fe085402f850f03f216542b581c5081e1034007881f1042482444f887d03d2101400b8094801f07e402d856b03aa0564022805b03a2078c00a809d07fe08541a880b722c2003a04ac50f081241f404a813f070a3dc2007c01503c6016c0e88045013a0ffc10a805f0a1e07e42ca81650ad61734204800f001217148fe8671105a20840eb838520fa3f3439d81bd124647b4784438581aa143c04a81bd00aa02dca1e936f0876161c2554095812a0d460b287bb155902560b285cd001e00242e2840b06a2118484e8f0f012a4e3439d435186a2438c6778f3086a305942e6800f001217142df873b1246233440088f3012a4f6478f401782ca173400b800f0b8a0d5441a873a813b05944c7401580be07e42ca805b0ad60714204840f0816103404e8543106620a400a91dd06a20e14405820f02ca10044cc438583c607e402d81d1008a0ffc8fe91ff042a0e0e0c5890e802b07e42ca805b0ad6071404e840d081e150c41487f31066017c287838310160ec41ed840523fa44dc8ff81eb070a21dc14e8014870b1734007839e802b005400785cb0596) (q (ReplayFast.packedGroup 6 0x1f9eacb91a708dd1f761e68f510fb50cc60018330896b0f741f384b48cc7099426e83170071196632c866300a11f5e22c87510a650b7e3a3876705bd19e603592fc85bf19e416f47cf81ce15fc38481c08f8b113ca2b47b3a41224e4aaf8f6503161cc43d985328f6b194ca5547b3a75e239a3d8c93900e91e8e0d687fc8f3b116c29947938462028ca1147698eaa06b4a0b473d8e1218ba39dc3ad2bc100a62c2817903060784073870909aa00a401c470983561c22396c1e10d2b039c34a472b8c421a549174729889e074a0b4cfef0c421a540b4471b861a03f238cc171084a1974a6847119d263a347dd8e268e1f0de438588ee8e1b13542c08ef48e13068401b46ffa65606ac87f46fd8e9a1da429946fb86f22c4a018c3cd006108ae11588aa8deb1b1c93b91a114621c241c5874504320244b1346ab8ca61b8a353c2191e5d1a5607b8036868b06641a280188cf31a9c34a80508ce33e3c36483f90cd21efc83b87b10e8a05c2205c66924d61de420587768cab19043b2464784b2028caf6461d8cd25732307c3b32ade29022fec9af0dc903062fc80c08bdb0edc0eb45e18cfe4cf22e8c7bf2a2d030606093a08a5b216c29645cf904248122e6c70521b1172e1e381cb060e06941f994bb25e2108c44b45c58fa654222dfc6690ee116ee3c292888b0708c4901454d87ba0f6c67040c191f614ba004c0090181145e00485168a2b002428a415f8012057a00cc0090031150e00487d68a5f0024450452d801222c227fc00911c513de00485d089db002445144e780121f720a4c6ed0cfe070c0a444d387860112255c56f0e1657a2252c7170e4a0b12230c6fd2c5e1382081c11909b209f203bc07702064c64953443b8cd24a12206c8d711b224e490687a90f221abc3ce440bab46190412b8764881315ac62543918f7e0e421c3c3071ec10dfe40d95e8860b20b4417885910ca57ea0a4d59f0f2502060a4808107f62c120a4c14901022c145d0859306090cf61e38231060e0cf2182c203173905260a48b9d0102080c58242458ad2004c122827a8293052404081f7160905260a487c906fd059635085a90f02072c2dd85872b6211f4b6992c10c264a3c07d82c5084a4ed42289360829305243df837e82932e842048b3315d62e7c1df877d038a0abc0408b0529262d1c1f38165171a0e1c5bb843b01562e0c49e887d11b2199c3d487a7080a16cc3578731059a1b9c3ba867f0e0a269c41d91b5091624ac44f84470dea0524273834d0632134c18241659742020458284091666524c5a383e70b522bac5cf83bf02ca24e43d486af27464d840988349226910262058b9e86ff0204582840d06fe10245cf887f079e020458281cb0d42182c2308b47051a0fdc41e922f01fa185402c930d0df60bb609282ec88c310245cf837f0bfe160c5ca86a115d60f9c5c1846116b255ec40f89390f521abca9244618c161a84395871b058a109432a86e2881302045828409081910ee1ec8aeb077e0abc2da88d911be482c3f98b1d080a08c4ab78b5888132bac1bf82af070e2ddc20485b50876236446f8b47104248343f9923929ba448444783c7064a2d62204c38716ee2bac2048b8d170602ac49e93ad0e6213aa21dc3dd15d60efc3be81c5055e41cc2da82cd11ae236458e844710424834905823129ba448418f8b5888130e1c5bb83dd06fe2bac1df81651272575c3d4437f870e2ddc5998081160a102c5cf840917424c041bf4409870e2ddc599840b173e2bac1ee8409171a3e3440f8939275a1ea420fc7310d5e119a204c38716ee0f74599840b173e2bac9c9869f07962d6420489390f521abc3728669163910367568ba0881702045828aeb04e22e3498f8b47070e0bcc5bb43878102080458243498cce24ba040c38701020d243f6838706924d1c2054349869216545ce838701021f141c8d1a10d8e1d145188171084a19743714349973e0e445ce820915d60efc1c3808112162d1c1f2834916ee103441692091042483443d8a331076101406a867f2ade2c74a328b58881b02044858b4707ca1f140f5810b24ee1b1c1fa84c3111200ba1c8cb9f07221efc0404391810210341c8440f82e248ba206c3e506922ddc20681eb105a2e0c906949b0e0a545a206c40d0692020493b83f516d24684398839516ee0e1c1e682d1163a0d740188b58881b16b4205c08103c60e7ea808214872349645a3438781021efc1c38b4724b202021c3c34916ee0bcc599437f85e62d1a1a4d501010108361f4877f038e482449c9539088d059640f88d7125613b4519883b22422e7406a867f124e1f945ca4081974202045a387fb103e059459982f316ee0d245cf8f85171a3e34106416582ca2d640408b4717421fec40f837f16ee0e445cf83cf0c221f240328386872302045a38b1d17421fec43d816516b219a41f483ad080a24ac2cd877f038e3eec5ca8819173a526c382831b0eea1cc49d681ed127a0b2c42c437f82ca2d640408b4717421fec40f837f173e1a843e885e12852160c1c3caeb2af62e521bfc081168e2e843fd892b103e08341e18a331076035433f82c10faa43ba0b2c081168e2e843fd881f02ca2ccc1798b7706922e7c7c28b8d1f1a51345754349844608320b2d43f02ca2e7a106c20715d505960408b4717421fec495816515d652245c68573040e) (ReplayFast.packedGroup 6 0x118e2318534928f1efc4bc46c18e921b0235bc8d30d6d1b4e1f886d2829b0fc40a645538c26154a474c3b111d11afe1ed86be832f164c0cb4881877e22020fdc3c703f50906361875108b209024a2c3d907ba0f6c648492f87b20f745a6492580522cba490c5691241248e3fd88d692430ecc05c491b911211c248bc56b076202e2489c93d105a3d949ff955f10a61cc43578631831618c21cdc4d50b42113c33393372c0211a4216839b058a47e2477cf8d1b3122963aa88a4914339744688d809027204c00c402181da0afc43580208e5b2fcc39d8bf086fb0df4615449989323292286c06d244911d623a84c4880f01b4160405da9aa1c9402840598492017402c850c86275a54451932e8163079c0eb403b8cce02c4a2b402980520f0c01d83ed11de101a137c3132a6908f613781c0807322244898038807700a410087d50076134c08b872d047a2c5a396c6691142549c35e88c08b9f236407dd20d0b9d00ee01d88ef01f500ee477803b11de00a410388c50e592456ac582668b9f4d142e7491391125b123c3c7872a95243eabd8af082a306ac0a8476384c61d8a0abc39d02ae01aa3b1c76306e5073e2d081ce921707040a880be8eb70e7414883710eb60142483c457011d23ee34a81db036306c44b148f5ab320b0202ac77908d2015423848f38736104c3b948c18eee23043bc48b18ab622c202ac055266123be3ea80288e03156c38048e3905a482446ec821241a235c8fa48cb846244fc91248c991124c5c29948c58b42199c22786eb0dda58043618170883749ac20d48c18c2a0e6a45dd31b0107020c3ce47018ab21c041d4455d8aba52e400048b3806e1a5406948b189b61c049788050914b0e6cb1092f091470ee41db8c2a914319a437283a50eed225e33495ee90eb199cae14437877e10da404c57f2d1910de49e921b12810e8637586e90ca605c207dd29929aa03ec11fc751084903ee3b987770e4a194c21240e187ae0f6459e40b1a5d60382014c0b10b5a00a410a83a101f6240c0d3875129aa21d438c823f0e4a10dc8d882aa81f70e842d68029016208540d38903019a14cc351889308b603ec07543a18b5a00a410a83a110111f6e1e3906e887310e430987da90ff113c87f48758fae1092404c0b10b5a00a410a81a710e91b863708653101121d6a6a87d7084a1c64392865d0fb624943bc43a18162072c26a83c702fe11b40d39617266a4a5446e81c107422322439c3dd07ae32c241ec2c511a920d62b4856b185520ce2b585651849207621a80fb0951200e74e8e312af630b2330c42502e2198437345ff871a52d20dac6a1194902c6058811709aa06d4014928d266a1d1c48e8424816300a42d680b1042900ee2d085ff13a2182c2a3871300761092058c1b501621a84355c9d10c161c4c21282c50d5502c60d38803089e18bcaa9945709ba02c413241b5805206d494647f5a90a2db211ec00b0b42113c33382c92c0211a421682c4836b207426a81b5022e002ca0e85a10052069c3fa933526761cc43a38889084a57bc58a823d0bf62c8c2c993ad12861fcc202888f1dfd207601485ad103a0852191c5a1089e199c1918842903b069c49287c9100700a4396479f8f3e2e6a3fac1a70fae1dac32e933509b61092070c44f0b422494070812b29a51f7690489390f9f214c9c293fe8f6b2b945c087b1aaf62d4a3cfcaf116be57445d3472d95ca2e045a9870faba22e1a075c26501d51bfe1c591a488df0734a984431886211ba33cc3cf0e3a1e7a075c67901d600da0bac3cd006e1a540ba46fb879a1a54035817582ea07822fdc6fb162100a6a0e802888cb1d347f783cd26d240442fd83e38d2a0f8a226c5950fe90f8e2a3961285bf06ac0d0869508990b2622786fe80531844014412d8b161d4416f8464805300a45c483e30052522416481f710065ae40968b868a77563c5a5412d80020f340e4853b0eaa06b40e985c7287a0334a39808d0c8615847f784db0d2a07840ba81bf00d600dc9fd812d2b162274212453b8a762d8c1d992d517023eec5a9451f87ba235c96288de87c700a45c4851f060e072411783e28a3f00a45c394892d7200a40c281f705921f74a6a83b315fe2d8c96a8719290a1d443da43e38062562a164cb7100530f3401494892d720f8c5be8ba7173607dc98e8b0b07b6147c5af8fbb0e1624ac478920916de07ac0d682c88a3f05dca6a9295089e515c16281bd21fd0f8ea4481f70a3e1cb41ee83e316122d741d6870f080a0de43948b6c8e1f164c43d844f032d0f8e39496b90e5a0f8c29d947b103914ee5818afb0e1e2be21f1c7310eaa0f8caa289430fe614ec5ae873b16d914ee2c99545128221e42da89430fe624f490683dd0efe0ecca4d9603080a1ec40e381ed0a7621d42728b5706f22d9a3d8cb031f762be2396c59315fa202c1f487b11255147ea4488330e5a05dc94a96b90e620e6caa28291127a48343e7851f16111f3e4818177079a526cb0187050cfe473c3e782c090672bf428f87310e5b4da4b0c872c8a3f147c0f6481daabe20b490688a5293520461ee824587660912405cb7516f63eec5a843e3adb20a5c1f18b608e5b0f340bb89030e5903362a380cc901319f402848039fc2060c9ac92148d5315fc0e046978d521a5c02846798cf200da400c2c31f751fbe2b485651731))) (q (ReplayFast.packedGroup 6 0xc340b6934c939f11cc7cd8280899313240a0493f85e6381239ac7c90b0e1a7c35287350f2d23961798d0885d30fa4904893910a6557c085818b285a519c17448c18f9226ea3bdc3e9032a1ce449f954086c306541b090668db30a7422346ab853a08322efc2f924f9129e21a84a68bab05140b0800886ef166c988434582ba0d121afc84d03ad0ca62d381270db10ba61f8837680b30f442c593eb00b1096e3e486aa845739f43778edc83c71fec43d419186be08ac3e4825b0322273c6bd41918f9206440f1866913ea1c843bc41e38f9227d43908eb50bbe1a641ca839d0616024409294f705d1064619493c103c6064406f809d0f92273c71141919c9e06442b88ee2865308143e489cf1819096e115835f0652096c4f68d8706f24f046e083150f921fa46dc84991b6655ec40f92092abe279c67a425b86be096c2ea81ff18c517569e087c927a219a43bd88c124d6175434681108ef70c542054329840a2fac4f7825b86be08ac194877f062a4f043e4825b0aea037c02b881f2412557c0c5877b13d22394b19477b8aea037c02b881f24124f04ade81c7075a0c543e489e71a4a0bec4f19067106e05646a9877b1a99279e0c593d111cb19a420588c10b7a1754124425b86be08145ea87c9016a4f4433495ed04b61de4935861501220442194c1e3075a4f046e08e7d05f60de41028c510322356c7c68ee327a2208c24c822710c23b740b1832880d32394455940b0a8a01a2115c35f045607fc1f882050f9216fc4b88bd513ce393c6bd8c9f01be27c44e249e7840a1f244c5897117aa07fc1f8822b13ce370463c8db32af627c640f92092abe214c0c5810b12b2236eaf288da93cf08144b88bd5045607fc6ad89d718c5236e048915286bf1bd44f889f90f920d7c6e88721108215142a48d09016a19a4af687711112236c98b435f9bc235b41028bff075e0bec1bc835f0932382c940816310462184194822727a234221afcde106f20bec70c8e110e720d7c4f349f993ee16fc6e849f7862a1f244dd8d0893e327c41798d7b0f921c84a8b8da093e327c437a82f31b82361c1028beb038a0de417d877f075a0f640ff8c790fd236e424c96411b6527c64f882f31af616fe3e485be93eb07fc64f49f185e627c24f9c7c9131527c618a87c9137633d24f7c1ff1779262e652898b246527b60ff8c78844b1eec2d391a10232231c261863f044927ae05a95ec93d34f44b1949e783fe32324f2c121006d21be43784f68a1b240c28649e38aea037c02b882310c21fc41bc82fb2b420ca2195c3790655278604f80368a1b0a342864813824258123fcc16b02f600da3dcc7b91462024a3c9c18b295114363c9850c851f0a3c9dd454389ce1fe49be419199ca39f44098dc0807b06442a1803c902759247c641679026059a3f0c21b043a111a00cc7e10031122ea45848b26d9277ea6288d093bb21a41bd455f8d9222ac3a5855e936f0a1418e49818b36071c3bf89811f250afe03682be919726dc833469d8cba1a743764609877e18221d0c2c50741028611892251196028407949db8ff6207a4ecc19503bd275e7c6958f103d274e39c872e8f570b543d549cf908215142a493d4899b0ebc26649cd85b208324e5c80d1393042ca58422b8f7608aa4e3c0fb127917be2f784fe866b0de419a49c58aea44da20ac4b108291c6e14683f10e35270e08e80368a2b051428a49c187ba571c9ff860f105a4b624dfc239293126f62b4960290ef2fe440ac2f317c918f63bf83e7144e21dc399873709d9142e40a850b0c7a1072303c3c3293d08ae47286c9281608ac2a286990c0e1b924ddc6690dd61bb44b3869901fe1dc438981b32b4516fe1e587211d6a0c1c34c868d2a5203fc2df49b984b6537a4dbc831128255024dacdbb05e6384a4d9d6e917b519c63df86c90ce249d498549afa0ce36024d6cae91f1a2cc24d5cf8d1add26a668682f319f126966c582f31bc9267e63e82f319212676382949a933751345a54999873a0e3c19f44ed8fc213b24cac7c9119d264e5958f8d15c5255633f89549323235c46c8939241a3d6459488d116d9263e4688aee931b3d645d8498b8d321a3407f436f8eee0dc41b786690ca646aa4c4c22307664b54106829f107507ee11783a703f5261e1eb83db194d26163e6884083f31f541f6941f03f2140a4b5c13512d52606267889e92fb0ebc1d68b2692f7045c20946c58d8a550a3fbd23716f5140e3658503024e50022a1c5430fed0dde12b83771df525e649588d092ef2f7c4688c1c91df23bc6164971824e56924b7c12726e525b6093896b8d965002412cda5024e1b2c9b94049877e159c024431d877a1a243be8f8d01be207c41294c7088e213c18e4719904a531c4278705055a089c8704439918a535421c83a10d861c624b4c3e70efe58f24b2c7551089258e94c82c492bb113c12949578ffe1b9a4a8c69d218d101e1b88373073a0c34187825f04ba05c420342d385aa0b4c8a1463d8c7a46aa31ac7d1078a1c8475a943f0e860e54a944253927248242d086352abe3d942ab825291672bc406f8b38848b19a4122403b889e00ea280c06b11650cd61f0850086630cd4198494f878e4e7a2b8c7c90ae1147629c851c92931f4ca8b45258f7e1492494c7851251228e1d688a290e70f6c43946f58f761bd229ac0290101) (q (ReplayFast.packedGroup 6 0x254607085ad13360852497d6cd09d737f43a684ea9253038494648cf878e165428ac5690b9e16ca0cec06f0a2a07520c6c595241255748fe81eb06660b3c0c6819c91430f6cb4981952906378a0b3c04302cd21be2b5856517f50d161dd805701ae0754021834490870e54a5045f3a87e16fa0cec043001103860ff819d01c2080459f45878b0e26120cec1ff033a03841008b5080a709e402996368bc3236428e419d87f60672224ca33107603542f0419d83fe06720d9c9eb2a1206cc375419d840203845be80e110de15ac22480290b9602040ce8b7510862d820cec3c702fe06743939617252a473c1ca830b0be5210e39c8539144d11260708b2b08921f2401a8b7b108602040a3853916ea2dc4a38846d01763eca421c03b16e1112622487212a2e2dc2224cb2b16f611241388b728893210c04088a10a722dd42248b709143210c0a38080908753542b88b7b253209c41628b7310862dc2437c20103ee2b8a3f1c8a11ca91f6e132950c8c7b072c4cb40c18b2615ac2d988d9241a09ec3bf81c5077e004c3c7824f0181051e1f3877f050a0eec2b581c51e4609ec513801311ae236446f86b10e721a1c2238821049e18f40a381d484a30944219855c81c307fc070476b828e13b2361c0f50d465bf401940eb9042483407546979356381a322c93d11b23d648ba8ddc8c530f1c4f446279272088a22ec67f137905ce3af817302aa4a7a219c6c308fa24a4162807d0866544a211c23100650db607a86a3256225441b686ed25ea12a4329869727690a4607a83c725ce25441ce829108461abc4e388be884703d435184a90066535c89a86530ed61db4314805081d7206c4de40e181c203aca1f845d0ad603ac070943f0a6a06d43e48b570c16274432285390e262d7c14b87310e7210945a7934316210386075878908462cec4cd85bf00b61f242b882af01c22cf45a688cf01021ce45a285392db1108e075842313cd11760fb8ade88471c843e4951705e62cb2075c0eb1676108c2e581f7078e14d45a58add167a11743138b4c8cc70f1c07d893d1eb23762313c9c71eb1108e1fd8b2516962d3421180810cc655147ac87310c4e2cf2331c939044607dc56e4423969a164c4978b25034e07dc56e827104462d0c49c87a92a8a1abc3989335019a156433140eb884603ac5ae89bf076615a44b085350b220f643ed8b570a3a14e446c827b144e004c05c920d0d661ac4399873929360dec2fc886e8fb72c443348b53017611c4af6889d0c86222421287492b2903ae21181f7078e14d422e89ed01d62bc43ed8b9b0b9e14723edd47104622c8a075c1f7055e0f1c29a80eb0a3a14e446c8a2701f61cc439c862715c103ae0fb80eb0fb62c6c8128b808fb70f1c29a859128e21c9c857823116262c6456c8f5912720122075c6a301d61f8c58d86690462160c3ed930902d601aa4f6cb87204a2c824f4c7272c2e42bc3b987790616194c3b2445d82121efc94c40eb8b52072c0bf9471033a1c9c2c088850a0e24a494a800301d622f492b845d0849108e21189e785e62c9a4dfc3fb16bd108e0fb8422892b2e6c7ac8b6688470ffc21181090f7e525c77c865d137e59ba211c2af2ca60f641ff82f32db659bc59b8adb0efe164c33481c5084659dc02489390f5255141668731088e189c594834d20020ccc24a862c88470f642c989e702fe108c598950d086e4f124f3c5a90b26072ca1589e72a1a1abc16287a9125210dc59849e7ad1a02ec5964663a9aa069c0e587d72a1a01f421186632b6a224a4ddc6a32a1123ae07a86a311d600ca4c3c1c707c21df4833882d1042216414e8a32895f0bec1ef95f5095d256e2cd877f07ca0a141da8f8d103e482449c84472abe214c17c818b06e21cc43d5494b8cd254240e18770921b1efc36486ea91b73e5c3bc48638aee1df411180472b720cca409c68901be2434468479787d2166c0e3877d0f52218c49e829f10b11a5eadb89290d2d19460cf86508ef70fc493f46a5803e006c0db44b38f7e12cc10c91a08c730a3c01b436d81da42ea003c00706d9186631c805080cb019412dc6a104b501e602880792c59125e21282c52a8d099e4818267013e01b2133c0e312061c24133881300d90bae05a9590832303d4449406580ca51fc03287c90e42545c75780650f92083c390951703223a1a034c0690c820baa112c6c70449102e49e882d129508ae09388da84431b2c24b40658f920194110869f2a1233d2110c20f00ca36540c88daa80cb019411580ef8d3e1f242c387970e26347435295b123220b1407782210dc508ae1078e2d03223902032c1ff0456187c3988d1d0a6e279c3e48065071e0e2c4c58499040a083cb0e898719763a7c72d82fb0c3237bc20596330ef61abc8ac4619876a0a144b48619105a0b544ad4987841e06446678ecd0e5e39a2115c1ff0f92083c115869f0e6a54244728d3084570ed43e4820f137608ac74c8e911cb60bec1028c292502058c41188611a6219a49e88227065e1c143bc422b937608ac3bf820f0322261c7348ec706f20bec1028837187926ee10789bb118234c24ddc20f03220bcc4fb89711a8908ae3e4820f13d2161c20b869f0f2e1c144dd841918a208ac75349bb93d21cd43e4820f0c9626ec4728ea693d31bd44f3c20f1d4e064476949e3804a041c05f938282db) (ReplayFast.packedGroup 6 0x357c0d98dd301422fc4111920923fa062c27f8dcd0eb20fbc6ea44ff81c200c463f8d5f0366374c0508bf1044648248fe818b1676138c67d93d10cd202d44f585bd03825094b2387750eaa2322236c0b70f8906ce0188b3b19f61f24334926b03661de2050c031040a2cea02ec06f068900c6070803100ba028202fc38700bd0fd618396168523083c29a40a1841e02845a281978782210cb0b40a18142065c1488595041e0fd41f484370f4e1cc44228b4087eb083c5a64291840e083c56e4197841e2bda050c20f01422d2a07dd4d512c6463a050c20f0e4243645a0405d806200ae3e1802a8063038402e8197078e11b427f8945006202841fa82050c620a4428a83072c2e383c5fd8e09119e03ec49e882d1eca14b628c91fc8a2b0f1c6f28bf31bba377c07d87270cc624f4a3e929a8523165419c852d1bca37741488ef709aa14546ed463181c201740cb846d09fe251401883f5068e005c2968595078e03ec49e882d10fa47f429083550f4e3432296c2050f2d0fd605083c707ea2cf4183961716890fd629a94ad169902862b480a1040a0fd400b852d119e14e431883391a0d18c6050801719f914b66018bf306722ff429c851d2c9a09ec46b810b0d5e543c0a943f5814208141a38797014216541e384371102148407d882d23fa0d543d38d0d1bfe02d43369020814314d41fa85390a3a0c1c46788d9241a526c3828fdd15b900c623680e100ba065c27f8c9100623224a38823118ad00c62c98031040a2eb41c584370a7255146458c850e62240c9b4806d0142315a018c593076614d429c838b00262bcc5d6867f1ace00c227fc3c7190650bc6f984ff1bd63bdc39390af23ce061438684d517ea37a428acf93009113fe1e38b3f040a2fd427f8dd7070e236428e83391bd913fe6f98b3f040a2fd421b93ff0d5e3d9439883c7068e479c07d882d2abe18c4429446d8722065a1fac53507b615a429c9693032a2cf21c5c3c70a29065e02e80e109fe065ca38846d1f6610ec285846d28e23ecc1fa843b0e622d3499c818b28c202ec5a0419789fe017407083f50a5a165435d819710ce35a47078e09295a3774183820517f6088c904893924fe47f47b2838b0a320e1c4a9486787b60ecc2ca81c70ad21df44338d6b1ae214e4268964d2d26004c14b827b22da01bc3378737018e0dd2433c595088638546fc80b70cce08145fe84371eca1cc43a7c0350eed110e1ed83b30b2a071c2b4877d0a721474490969311ae23640ca818f241a0deca4d89bd10d21c1c14f8442832f081419c81971ad2383c5fd89891bb9065e1d98595032e35c46b08bdb0a3e4b5444092d12936557440f8926832f1d3c3cb82231312065c44489eb19f91e5e5fb80b70cce11c444489eb17891d3e1ed83b30b2a071c3be8c031bca22049688223241226a48fe81eb016a0d2c0858141088e035414f89a68d77017407083f509fe14b41ed83b30b2a15a45a286bb010214e428e8921169a004c14b827b0a3e1cdc33786b510ce0dea35dc52d169a2c941ed859516821aec56e843700e91aee5a081770d762cf4ac581ad2b751aee1d9856925aa526c4de87050cfe3f7417c966f0f2e19a4971452d9ac637cc59f852d1bd605fc393820517ea09c46f4903b1bcd14b61f487892c9e358c5278595038e15a43be86bb1bda14e428e84d100265b6434588d7113e1a2434386830e661cdc063852c8d772cfc19c8de7016e199c238888913d633fa27fc0e100ba0fd46418c6919222514b4384ff19121a5ea38846d1f6610ec285c9eb016a1994a3044ff8b260ecc07089d50ad2142c645853900260a5c49086870d061ccc39b873909fe2772285c59307661df41028339175a32040e284371102088caa2888f069a22821fac5250d2e142c35d87bf009a0dbc4378e091bba419c416920d137a341433f950886df1efc183874f07ea0dba437c3db0ad221bc29c851d2d2623640ca8821241a35844de881b040a2fca437c3db076616540e3877d1ad6377c1028bfd11024b4411192091a0e47f4a84834b0cfe21bc22348a1888e0a7c437c29d134d1aee34b850b0ad21efc02680810d7614e45a246bb87b65a4c0c58195083a2cf2285c50b0a4a37aa285cd630ad21efc0268ded0a3a235c46c9209241a419c46880851bae37a4382894b0a151a5e64196870d2e1494644469798d215a43df804d1916147446c8821241a26f4102881b175901764a8805d287e37c40708c8f0d2e51c41188d0a8d2f08146008a5b1c1a005c450958b1c26191628e84eb8ad60f6c2ca88d711b2482441084ea8bab10ac01b44eba3fa07ac2ea91fe80bb254407084eb02fe51c42368727040a3ecc05a9461031626546478df1180247f441688210d2e40ec6fe404d928e25d402686bb00b913ae0708961130a25443228df107b65a547068595038e21bc2758e1b0efe22841a383391c265b34268964d01720a5c13d916d0e6e19cc1bd911b10cf23fc43343398eaa06b4ac580b50cd20ce49e848a19bfa02dc3338471111209fc68544eb8f7e24bc45084eb1c2517562ea91368c8b1c841e595230ae21f242df805b2a2e479c4d589bf1bfe52b43228d612d56376a4dfcc03295a2fca4d5ce031c2a2ff46b58ddf1337037c04e4985991e2eb439083cb18d2548c2b885bf00b6321c6458c911f1a20843224961840a)))) (q (q (ReplayFast.packedGroup 6 0x83c00a80e101f653543ea92990b420b141648b7e88470b140c243a788fa16849ae88d508b20d0603e8892867311fc02843018152278207dc029040e1f5494c870d29aa168419180fb058a5adca8a935d276a116403e84a8830b1ba4375865300f9005605080e1002a0614040830106720d041028423002e0e9c2ca8d5517a601243fd83911aad108e1d3859505e62fa46dd80490ff633cc6de86690f7e523a1d3c721287e1f24252434185e631dc00b8c608673028400a8185060202041798da9002e350a180c3011d1d0ab64958933088e213c17c91bb05590c061808ea10102181c61382711b26005c69743018e421f24a8b8e84830b005405080e1074e0d042118439030a159c2ca83d9009a15c423483390b3e16e4448891305e613941808cf70cd227ac05a891b1b45139690696950b2a071c2b3897717ce2fb428f8791290a16d424484e50d2516e6b4a8595038e0f641798bef1b8636dc6c5877d00922204181852123fa17540f544698b2a5b6c1798adb166e0c063fd8048830b159c0268571040a061418096db05e62cdc1618b2d290a199c227870508d2471ca134423884610e61338028884715c402686452d0e167c21196a705e6164c63a8c7b07b210dc03a8c708847339c63e827117810e9e026942f068215c42118439074e16e4133c0170b3e0ce448182668b7350bc279c5a10ace13c44898821241a0df40f38f8d03ae365c41d8049091e2602278cea9185a09c46cc443987ca01342b8820500521fdc5be892b127201d45b844238ae2240c65e8afd040a0ce42cf8bb3084610e46374423877e0a14409822708134f4462d4341868201342b8890309e216e420483390b3e108c21cc01704cf10e401a80a9013e099c31c4423987e13cc40a842313b6244c8ff920d0b9e52142778da71312399a2e7c2f31b5916e610283012ced13c60268cd30b2615c4668834107b213c45db8b010b3e333421b8075198113c610283012d0d0d060268571196a59d4749942f1d2a0f945b982050672308c72a83bf1226208490681d52242056438283410b3e3a348e38437060613bc27887a70b7207a22adc7fb17dd149e05a884c89ff16542d988d70ff65b6a279c3e51122108e1798dae88130bcc49243a780522b8c5bd827116550db61df83a68603081429a421f878e173a021c2f318e500560508423002a13fc040847d00861c9c2c0888502e63bdc77a855b086612fc9d180871385010e021830101ea20ac3e1821f06d90c06116859507ca0814a3f8301081213cc01a840729361c14252d51705e6367a204c569189a2fa4161808518661c141a4c0b7006a545a116c7bf0691010ea3f80430be2102462583b10a4a3b944ed81d701aa56044da4043a8fe08b429382b30cce02dc238803508a2545c93584a50085149e1f2868b1122042c1a18ee4869311f41a186c70b4e46845188121097e1d141a4804289ff51fc75083e50b2a181c61384ff0a2e24f441681eb02160d0c77b87cf1d45145e410920d1466546c41d44ff8c0e309ca3f8ea101020f942ca8e97086e0c0c0f5810b06863a8c3d387311d0a199c05b874e86070efc471430188120f942ca889105e631341c58dbc845b15a42b28ed8808701f43714015a8fe02842118595002a145c2d08323045a1f0cb58969500860c044ed87dd0586235c3c782f31b3a249c5f14301845a0c8c3e1941d04a30bcc6d2404386460bcc6d14015a8fe028421183e5038e145c41a941d064608b43e18b710672094474d8e9d1b22309472b877d12260a141de8821241a21640ea81d7224220ec1818301008617e400a42518b2a30847448e8b1b1a394c1df8913050a083446e422d8b42535427f8251022e00a4116451783920f242c485a1064611f4000856108de05dc28b81e10a4e1d62211c0a101c2108c38686ba845b01f411646bb81c2028435d83230f861f161798c708f871b0c29a479787b20bcc4cf8c7b048a5a6a3acc0f92cd24cb235dc323196501363df804c8847020465c82f318c2108c63b46638ad215ac5df4645840a00a4b4346318ad615945dc44098ad21022303c2050101175616595048a7b14f422345b986aa474a2cfc2910d71145e48183c90b12470c0bb81e101d203e4384879c8a2b15a42b28cd889ff167c2dc4407925624d490487f103d21e4ca6e43a78b2a5a4c34585b309fe2362148c4d50b42113c05b846b085e1cf4242811d0981073e22780b70d9a11ac090811d0ba906ce4cb83a7039d0286070803118fe02840d98dc70522181c2698dd5295a3712148c0310366371c14880a0836703840188c7f0b2a292c1ed81b3080e08145f8856b076214546e985171b960124904893923fa419c0f58dc50c8a37340ce85db1042375446c8f650a32230a28bc0310a2a374c20380a1040a2fc40d980e118fe0f6c2ca8a4b11d619a44dd91350f7e1abc6ea934127fe064c0c784370a2d14560188407040a2fc40d980a11496038463f81b50c8a3732203c031167506ce070803118fe16541ed81b31ba6028429a820517e2373c2038dcb009248240f5810b23fa062caa98dc8880f03d44758669016a27ac5179135028244b43aa81ad10720e3420344ff90420672050c0310142371c1078b3a814300c46af80e118fe06cc6e980a117e209c46e584ff1b9e110c6e680991b9113fe070803118fe) (q (ReplayFast.packedGroup 6 0x62c5eb95a70baa307428f8ffb18a5035e04496b10b2a16cc46c920d10420eec06b881b0f2100662ca85b311b2235c0e396930d16093c223806f00310cfe1fc86c90f7e4f84993855e81af5ac404485950b662364410955b02b2015c06b80db0776235c90481c7062a07c419f83db2c9a245c8fe829d021601bc0a2834508aa0dec43484e715a21dfc127445591ae48248fe83db038e147c1a58ad11aba111c2a180b51e310d163df939d11560e741c782952a5e086219fc20f0b2a16cc46c882100ae3e341dd88d7067e3aa4ac786ab1cb90cfe10783291d250a061ed964d124247f4221829f00de14f2056c8d9241a0ef43c888211035022603d8089015a2ee456b814d8a722eec2368bb4815b022403d80ad1612336429c8cdf08da3322056c08900f609c40568b03199a083c65b82810c9e336c1ee822312721ea43d386af19861cc466d80b70cce4a6ca2b86e7029a1c5c03e8ca908aa1ce466a428187f21b243df85f0815b09c429c80ad05020b646628cc11206034c3d18c5c85b3083c05b846d295e338465c854d086e1ea4357803529c50a0636487bf1ff6538c66240ad8a7209c457f8b010102090c097866729aa0d3c57e8b0b263a21cc21b87a915e61abc05d80ad2a390226044828115de311429c8c4b08da30da140c08905b230c404482d915d2090c61290a3188e5ac414094ad0673305c4b88bd085b30ef485180892d6214e416c877b050230e461994d5069e304c96a84cd010a1e4461787050cfe2124334865d0ca60cfc0928338850302dc3338473068a313429791c705022f4a297c667077a14bc60c92d513050d1633380b708e611c4481834f08ae0d148e3828117b22f3c2668bc88ef714e416c8af101022b941a78ae1099a0c8c57342d984862b8c141cc2708da3082044c07b214602241418b991d723b7c3bd82d913ae14bc764428380f6428c04496b1058e14e40f8828307b61dec75f8ec5154e240c1a78e65031a207c7c68eb101a634f43d1c64727a208dc01b477b816e1dec3d187b30a5e275c767452f829a14ba3d9c0350a051e8e05b866708e211cc481834f08ae0d148e382810f66207c7c68d468ef702dc333847108e63b944818457068a471c1408d5c8507090c750846d1d11022612185952d620224141877b07b6088c904893923fa07ac0c5810b0f463aec4c4958f1eca4ffc39885190d5e14fc73747a38b2a0f6c111920903d6042c8fe818b127209c405b85d303820504398816b1eca3b2c04d86471aa11dee12183150776165474e8a8507d203ec3988e830ba702dc94d8407276503ee99c81ed01f63d92141cb751736088c4c485d316cd02261388315077616540e38539086e0c0c440828301120f6c11191fd080a07ac037877b080e02dc05a8d391a7e0d3c3d94089848602247428e8b1d0226849ff40898486199c05b847101123a8c747955f11ce034c0c5808d0ff20702044c0b70cce11c4239824312060d3c22b83451d2a471caaf88e70502062c044434581a6514401b428384864a3210ec59511020c0c3be83bb038e0f6c11191fd080a07ac037877b021624d49ce87f10506111c10e834b06891e062d089130982113c745477b8efa0eec890883b0e0e0a7c29e476587d201d2392ce8f0a723a3235dc5f908f519b6365847d02164074040463fa0ce02022e9c3070ef50d3e3aa87a2825f53543a6812f087d07c612181f0825f04bc1a744c78f8e131a241cf230a3a2f9a1c9c5690ad62fb2135d121010a2eaa0f8c07b2519060691a8084826b065435f4089a75e174c9bf407b83fe07dc8c2931f020a01ec7a3947911f206f413590b3046e5b0c39382810cda3d7a03dd47900f62664044407b80f63d1c0de803528f24bfc09a85ad263e1e542c687250e2e0e4c09281f10906014432987770c7e130a03dc78107961aec18381a527720604990829304c61fe403d47599d2a3d6472a474f935a2e2a35dc96b079651e493189b9073a01ea349c8ef1d2919164c98b728c8325dc60a463984f65b6434588712d2514be33387750386212223dc1c70b66235c90488d907d209ecb6c88532abe093c33786250e66146c297916d018e11ea2f8d119030917a660f8ffb1831175e73f8ffb1cf10eae1d59695075e17a45f744ed8c4a483489086f1241a1df41df883b2242093c22385f90cde13b202fc3c100bd120662394ad182d034e149811b0902039406945d59896419c60e45d38c8214ca1a9c47d217d05360a687250e2e0d4c126807d024a11fa2e7d57311b102b637380ad08e1066e0cd8352867f0e741c7833e89cb19543bb433fadc6447a053c3bb0ad60752047c259014e023a0f8c1cb03e101ee1fb81cb033601ec19f44c78782490a253c29325f912962eb85d30ec910e62c0847d0242047404d84a7006d0b6676f94ad1ce5094e3c185a7098d03eea85819c805f19b41404015805e00541078080805f005407d820f01c2028421c8571040e540401483e50b2a00bc59b8adb16720efc0249209127207ac0f48f65117e0b640c58731041a1292017d50107ca165427285b9241224e412981eb03d23d9445f810b03161cc4357888d11121f5401745b9903e24ac7c6898e89cb2bc41388ba6855b23441de8689055912964468b2888d349347c64439841e15c4014820715ae2bd41388b088593483448940fb802a) (ReplayFast.packedGroup 6 0x224135805b062a008c01883e5002a164434585b302162364410809509fe22446e18bef1352149c519409591b2235c1838d9717c2366404a838684d70c1c02d83150046005428783c12c2e09ac241851d068a36d402f8be684d70fac1e0830711ae236493f8dc3070e2fba044c05b062a008c01883e5002a164428780890a4a1efca80826b0a720b646ce8db517ce5a54a8b8293133909ae1f281c70b221a2cb49810b032a36246c2877d09a2169c363847522d903a61f280e881130c5401180150a1e038401885ad0112086c13583cb8f2a10ec285821484d70f9428783cb07f222446c54089862a008c01883e5002a143c0cb820f08a9016e18a8023002a038401885ad00b605dc10382052a66124c044826b0aca12060b98b3084d7096429c84e90795016e02d8563025f1f24420405b8a5e0c54011803107ca00542878543132a016c097947f0b7e1cc426384810a7253cc13581951821131e28784c722ea13a2263c2f3098d13a617984e91cad150e3908315004600542a18539132a1f24a8b8d9c8797143c1e583448a870c54011803107ca0054b49819500b604bc2df8731144e362a297c7cd0e421de43348634823f16442d988d910420f94b49819516ca3e3408f42e7840a2cdc1798b7a82cf079c0ce955b00ae2a340b3425987ca5a4c0ca8b6105e62ca20c3c31500460384b43417385e62dd208fc3e52d260654570411b8e660062074d693032a2ca2044c5eb01d101ee28b88d88047022403d8023040a1c9c3ca818709ce06f408d811f0a5e06dc0168173020e108208fc17f0e4e266408f825926960b9c1ca96168a5f1c342cf44eb909a44da273c0b528c1131e46b88d9127220847c684a58eb23a3a149c92b126a48243f881e9033b48243be81c703d61f840ce411b860e095c33d93b92c4600dc08d82931df507c675081951cb9008e044872728e21e540c3823903e23e24011917081d33e0410a40898112081403d80e90112129404084c70a3a2c0a263c19b2146235c49c8b0b1eb22bea074c089040a03a20b7c7bf281503a6044944d0fde428c0b780e90112066ca2684a5010205dc1e4852f0a9a470caa48395073a150c2ca85b311ae49b45b7416f8112081c0cd84a50102428c27540e98112081c0cd944d094a02040bb83c90c8e19a426390a309d614bc2a6858903c203a40b787050a86139a2a6c53d0a8714e45b3453d8b2a16cc5b2899116dd14be1ed94ad032a5a4c29c8b9a89d72d84274c3e1295a06543ab8e9c89cf16542d988d9241a1fd2252c089094a05dc1e48b170cce1b2c2d08323089e01dcb7944a58cd2131c481827d0949131e11b95ca894b53540bb942b024a0c9a22acb2907f352b40ca83452d25066e0bb83c903920c1c1f8819b270d0f2e29c94ad1b090d166db85391b790b666c885391b25086ea228d98811302241e5821a84d716542d9829711ae31343248c1e84371c842b885bf0f92016c0978799094a1a343bc86690c0654a20d7c77f07b60eec2b58595038e16cc46c824f09d501a636487bb00d23cba097c3cb0f921c843cd85470f321dc489581ae81833134aa98c38815b15ac1ed818d04360832044c07b2d6202240568c7b18ea2eac57a820f18de428c63e859307ba10dc3d493ad0c4a030429c82d918e103062c98bab086e1ea41df85b3002623643378821241a07540eb826b09d21c1ca27848f018102b6044812f015a2b6c5f38bef041e2f84b4a83450a3a0d2e5f4846d17c50d1646b851f2b1e2f7a056c12f015a165404496b1062a0efc1a283db06960fe45218db701f61cc42e98d9c87f30d2c18a82c72d620224056812f068a052c1ed8595086e0c0c440853923fa5b1c0c583f91eca1cc41aa87fd0ba6360a1fcc8251b790d2e18a82c72d620224056812f068a052c2ca8b31167210dc18188810a723d948fe96c701020d541a78b28868b16541a2820f1b3236441f4843706063d94473955f0e62062c3fe8d8120ce364c299943d0ba651cc9ea434584862caa19fcf6505031cc42e9412f815a0224b5884c7025e2f9c5f083db0f7e3fec9f088ab17d22f7c398892c825f0c5426383f90b2a0b1c1a283db029604bc3df93e11156446494c874b049a0cfc2af867f016a0a021a2c5951b220c0c7fd93e1135e364a140c407107509161df8821241a52540ea412f966214e4040812f1659052e1ed83bf0efa16540e385b32c9a5a4c46c8821049e13ac0ce40d796622cac29c8401010102b604496b117da2cdc6da820f1b2e079c8518dc3015a14e46dd846d1b4502b62ca85b311ae147cac78d88811301ec04480d7015a2efc56b820f1766428c5e083dd048a2ea2056c0d701125ac403d814b04e207c485180ad1e82334c461858f08fa4f520a5c3bb038a035c04496b100f62c241078cbd2146339c3bf8f41052e22541ee88d711b21cc44108c6500ae1b4c14e8caf069a111a06bc0892d620c540e385950b66235c46c9209241a035c1a2877d077a02143c888d10bf20a04107845507b624848fe829f088e1bcc0a5834b1096277222ac67f0b2a16cc46b920918460dec61683e904f6214c23d86af0216463c613437b8d921efc374428181125ac42ca85b311b2483406b8345077a1e44042877d11ae48240e3831515d2090c383828115c50d162ca85b311ae4824577820f18560ebcb2691fd0216))) (q (ReplayFast.packedGroup 6 0x32414d828a847307fc064820104720964135828b01920a6e0d2816d07e60aac0be84352b6a16c2145cd1d050202645b180db16e10a065bd80db16d909ae10081ff15c64c7cb754259a63e038211cc20103fe2df4179931f1699079e4598b9281d3187c074419790fa1cea0c7c0b70f79061e1bc8862819307dc06441479c5e1c444688d7281d3083c75040c987f603a410080c903fe12045a240e9a5fe03a406481ff04022dd2074c1ff01d20202083c2f31c1d03a607480c903fe2d141798b3081d303240ff801917362d5c06d918516cd03260ff80e90192051c2c981872af6207c410893911b21474083808104022cfc5b883e700e9061e100801916a1051e1008b7c819303a40e2856503fe0ec40a380e12af6058c40f8823104224e4430887d11b21cec28e8081034e061c3bf859307ba551445f87310c4a4cd4267889f0ce6063c1f9837105f2111c06482cd0d6a2404482828b119a0a6c3a086f1065d063e1ee859300ea2d8a0c3c3ff2db5051e07481ff230a051c083417387ba1dfc1d881c511ae236446f893910421fccaa281d7111e0d3436c41478032147446b88d912722084abd81471eb22d3a0a3d57b16bd03a60ff80e904022b8a074c0e903fe5bb2074c1ff01d2041e97f808081d308040ff80190a3a235c46f89390fe6461408380e9025f30b47ac8c10820f303c7ac8c0481d31cec57040899ad237740448e0081b73d64900873a812b36dc73a8ecb01130f5c1bc8062801b14e4006405b85e62f0a012c6a5004a49840834031861215fa011c1cd09b2094a00cc0310ac6006418a802301c204bcb3986630a2a07241e48177040a07843938ef7261e10cc46a403180320c54011801501c200c402d8089012a14e40a3852501d1025606d80e9012a022418a80230062016c00c80150b22143c07085b311b248341798cbd11a208b465a416791b2208417996be81d30254044805b00320c54011801501c200c406d80e90d2e14e40a3c2f3196d03a618a82f3197a32fc0a382051765036e00c831500460054070872101b614e43e489952a2e330a06dc315012a0814044805b0032008c00a859101c200c42d988d910420bccb5e947f196902560448019030d022610783c1293e065c18a8023002a022429c801901c22c0a044c207062a008c00a852f00b6006407080311616289c39888451612051c5da405b80320c5401180e1012a016c2928c7480b7006418a802301c2016c04a820f18de022463d83b3002a147446c920d2caa526c3c893d10cd208e43df87050cfe17f43b8409580b6006418a8023002a03840188089012a31bc06d869718e9036e29c8796812b083c02d4089862a008c00c80e10e421f24a8b8c7080b7006418a802301c22bd200cc315004600c402d8019011215a410382e68113006410280db02ce025404480230a4a0c5400a80e90061059e04a8089062a006402d8023002a164401880db0a72059c10280e882cf0a140bb83c907ca071c3938795129a3e248b880d505f20bcc21d8731021e1df41de82ad10b2532c0b3410f9d5252b472e40e98a7205ca06dc09501120c5400c81770792016c011803107ca00542c896930b66065446c920d05e608145bd8b610542220a04ac019012a036c10283150046005429c85251661036e04a8019062a008c01883e5002a5a4c0c5841d040a03a204ac019040a0c540118015012a14e400c8b31129a2ce4a568b28812b0c5400c8023006200542c885b311ae08143fd8b388113081c00cc05b00325ac461f817f0e4e40ec8a74019862a008c01880150112006404a80db0a72043c29282f31849043e18a8023002a14e402d80310b22143c0f3852507ca043c14991210e0a0bcc2e88e82821f0bcca6740db812a0064044805b062a008c01883e5002a164428796930b66062c0ca88d9083a483412c82f3045a1f8a04ac02b0031017e86c8b808033022402d8315004600c400a805f012a0d1c13580190a72043c1798c2501b63082087c3150046005429c8031050a016c1f2859103ce043c138829322421e4438286870d060bcc3be805b03ce0c54011803107ca071c00a859102ce063c3ca84e7031607a499c81df105a1cdc399824f0ed621620c7c3491d05059e74e8e9520c63a2a087c315004600c417983150046005402d850f299e3a2406dc7270f2a02dc01a9378803316442d988d9241a0bcc00c8c2b185a0df43be83bd00261a1c23d40198b2216cc17988d9241a208446b83e52d26063c345810f021a0a140f380b102ce036c08d8ea90efa4484383801882370f94b49818f0d1604343bf811b144d025602f808900b60c540118015006209ac34b80950a7213a2135c3150046017c494409587ca5a4c0ca82f31cbe30440a38e5c80bf016c18a8023002a0f0404a83072c2e09ac29c820f15d20f0418396171732017c5cd426b87d60c1c1e08315002a16442d988d711b249fc1078af1070e2e9a04ac3150046005404a8539032e083c5cd94ad16cd0256044805b062a008c01883e5002a5a4c0ca820f16da2b840a38b6e8113008c044836f0112016c18a802300620f9400a85910a1e03842d6826b012a14e416c969507960d146ce8db516622f9c521828101f50b6618a8023002a025429c808904d6016c01883e50b2203842d68d97146a2f846cc8d8d077e03ec1408214812b) (q (ReplayFast.packedGroup 6 0xf6c2ca9693017216cc0c5837911ae236446f8bdf178648343f995a707f2156c5ed40c18182006461880b70cce11cc7cd93d117a104d61bc813481830bcc15580c50032030441692091062483443d88d712821cec28e8287018a16541ed828903321ea43d386af0e62059c0d684670c810a262f4897127c22f62060c2ab018a00648fe818b018221ec46b892b0e7614740cc828797f21cb44d988c1178906660b386cb2aa614fc3aa8c1282cf2f4c4b88c18818347f40c5859507b607ac15583af018a059c5fc81990a3a2ff408a941d0181066646c920d13662f1405a93d10cd21f2446d81c082cf47f40c5859507b607ac15583af018a059c28e81152146030208ac93900de071c3bf87a90f4e18940cc8447022a083417f93e483330a1c144837482cf24e48fe818b07b6165400c88d911be48343f9873b07f20a6cad38c1f182a25dc3d387c90cd25622062c019018a2f745f3816710f624ac39d8fbb17be2fb44608bc282cf2f9c2b2801917ba482449c8343065e2fbc29c87cf0b422fa2062c0c50aca5ac4179873517f5031617782ab0b2a16cc062816710f60bcc39d833917f5059e1ed8595241224e48fe8343188e1e9c3e785190b423102062c59505de16d4155848707b6006428e84cb114e23fc48c80c510f624ac179873b1f7605841848145106225043d487a70c4a170a0a2c3db0b2a47f40a281ea818b165417784870b6a132c45388170a3a0aac1d783db003248248fe81eb031601bc0628285022a0d0c0604115838e1dfc106844705fa0662062c06f0316121c26588a711fe201c1d78145022a059c062820d0b810bbe46b920923fa062c17c416792724ffc0b38c0317fa2fdc3c184190f7e1d342d180b70cce1b44177876f287a03341cc855282cf0c24364834702ce1c2c47892750bd1059e0b38bd6861330e411c8bd885f30aac1ed85950032235c46c88df068a24e490687f30e760a6c05a82f902820c243d442ab80322f1c6048239816a4f447cd924882cf19a4486414580de132c4538097900e205c2e44069819208e4034809705560d240b3814518e9059e04b8167028b14e40a24349855603241a48c75199a336c17983dd1912018c1bc8c5f12e232a21a4c2ab019255ecae88539104221f439d834918e231ec63b8c6d0f9221d21a4d57b104221f439d881f127214e4ae8801905e60b6436583492a8a1cc42338cdf26e633221a4cce126e6332a16ccc81191e0ab64608c568557032400c8c6b193209c464b8ca1016e199c0a6c7c908e6132495840978c620d240a680971e460f2c0a2d5d105b20514179941d18ed05361a6957b1042236431b847b133d01a60648bb9029a08e40648bb900322ebc31882ab00d214745dd8bb50d8e4dca11cc0c90c62006411c83430902120c156849318ea12d41798c88896b556411086cb0b42130c49d8667016e11cc37384a30281124e1ee8593003255ec0b195d10a72207c167893906f21ea4357918f1956337c4608c6085b305bc1a385a319bd08e6064834305b208e2240cbb90a721202241cc9b0a7232743668c9689032ed43668bba88f755ec410887d11b21cec79185b30c6e33843c686cf196111d617980a088ab10746c88435aaf635ca20ecf8d014e3a340b18e2687f30fe41fd82f329062f7a1fdc72d17f2192c4d943f9868e4f8432043cb98ea059e6668271044a33620a2c225191d025e46c81451042025a034cbab11b2059c9068bad273a01a4423434d8c9e33342d988df10523e3463a4349803231ac64c8baf04720bcc13880a119420d1e9ce8069871e01a21a2c8d911be48343f9873b05e605847dd8c1727c22fea0b0c4190f7e30049ed8c1c828b236446f88210fe655ec39d82f31952317c3408c888237309431980ef1855002649c92091066006464a8e29180e35cc53093ff10a6557c053805707761abc0a281610012463c1428e2b041a046a197c3db0b2a0eb400c85b301725a4c46b88d906f2062c906829b016a050417c827b06131abc183d3d10cd2255a17ccc47183e2fbc7dd95a705e6230460042d98192006431882ab055a3d0444a88d906f22084ab7957b19b232a44608c5e855b336cae88ce70e6a267a155c3ad01922eac5e0859307ba02e4179837917522eb44b88bb0847300645d7863118d6328c7a083dd05e605cc11c827a85372f6402d85e3179108e60508c930d5e50b462c4189831207347fe40c987f6080415580c9047207fc04081f70b4a069c48892ff01c21cfc398829b0eaa164c25a8b630f4e24f44a188210fe61cec322429b83fe006459c8b5f040207dc57882ab05362e4a155c0c903fe08e431e8080847307dc11c42a182f2161499985050e4625ca135cb5516ba277c5a7423983fe08e459c81ff165a0804064801903fe2c9c59580db05162ca211cc201054209ac0ff823901920ab41388f8d103e24e47ac82d9034a0fcca5d816d025604c415580bf05cf3fac0e042d996c222bc5b642ad83fe00645aa8b7301b62d948c29676854307fc11c826b00322e4c5af820105372df47c682f310422d3443e91850e762dba135c20104d50a2e0d294bb02da04ac09880bf101109ae0ff823915e203245738ae315ca0a2c1358aee8517234449589391eb22b848c296ea84d7199c3e495ae84b3370c04c8da4847307fc11c8adb040207fc59c8019164e) (ReplayFast.packedGroup 6 0xf9cb5e8271103e32f449c889b0f4d03960728063822a0324004804300c650bc68e818f03663a2c1f4856b1d123a1428b893d105a23647b281e90a3216ca08ac0090086063c6104063831e32ca021c0090086013e36388c702321efc259865d28b21b8a021c115009e00240a38043030e06342b380b70032199c2398f9b27a2018c1798cf913b613aa031c06319d106360c680b70032199c2398f9b27a2016a0c6c0b70032199c2398f9b27a22f120c3c043016e006433384731f364f4403341679f364f42021c291016e032400c80432d52059c179866708e63e6c9e88c5482cf00640508c9118d2322c13880db05b1051e08a804f0012051c0c681a902ce0944179856713b644dc06a800f19d9059e6b2806381420ec42ca80c9128a00641388f8d00c6059c40f8379241224e40c380c48333598416a9072831b21dc2b58df51d66276c89b80d5001e019a0a3c11501920632021c0c90086321a08ac04f01cb002400c80e5016e05043658119118e278c00e802d06ca0c1c4b640e58012088436584c3001624ea027c3430012051c0cc804f031e15ac072825113b644dc06a800f05e633b2072c0c9128a37fc05081b30762165468e80e51ad6384c28b8223105a47f408a81ea81cb02846b28dfd02ce571c1119545241214b2027c00903aa02dc21382b506a611cc23580e50db6046402741d5828e06a65fb82f317c506660648147001205740c6c7c51909057606480b7084e11cc3359654829b0bcc5d64147801204be069955904421b2c32b854f0986013c49d410f821e026408dce8b295a394a083c71f253d02b60d481c0809f496c22980be8013013c00480191d06199c05b84731f364f446964095860e003a004c009009e03042ca80190a72041c0568095103e20844148937023604bc0a387112ba23a84a0e84f2825f0894097891308da3a2a097cded0ff63a8a08dc0190d96046cae8812f1d4225bc744412f8d960d1c097896f12263a2a097ce850f92538a08dce2512de38aa056c019015a55ecae88821068611f43c080ef1d4102b60568e24820f002429c804f0505002602780c10b2a20cc00c85b311b220840048e29184a17b406a800f1a59002602780c10b2a20cc2d988d9241a208446b801900120254611837d020e2fd411287fb11dd041e0278009003203042ca88330b6623644108095184648341be88d7127248241a388ef07d2557c9ff96d903161abc398853f184e563c0974009809e03042ca88330b66236441088d71272071c00c81072af635cc05383bb00ae057406a800901420a141f283432b62200c71793ff144e083427640098032013c0608595106616cc46c882111ae032400483291c61041e00c8c070686046c61640c18192006465980b70cce11cc7cd8408815b1b347154095883a10d2034d20912720176294955e809f01a4060856b0762013c02e8095012e02b46b489db03ae03540078cf0815b025c16381af1b0a25c4678409787620f6c2ca957b103e20844ed9209015a23648fe81eb0a3a0bd4037809710a1025604a8db70f7e5074a4691a11b62247c6c24095aaf65744410887d0e76006404487bf044a368c333948e8113370c6c588c119f1017600c8d7900ba0f6c6ba80b70cce053400c8d7f0b2a35f421b833e80bb0f6c2ca801900ba028411286c7098635f418181eb05aa0b4487587bf283a24ec8e8405da73a0a540cc404f81820064027805d02ce063404a82f3020e380404482710535041e179828707620f6c2ca81071f1a207c9048939030f47f40f5822b0f4d041e73389711a81025604a810705e6380404482710c96383204ad0a3030e02520c6c2f3031a0a1c02e816703aa00646ee828904460a6e70688c11a090a261ed8595241224e48fe87a90f4e062c28c86af0e6214fc704428785e606ba0eac2c7035e0ec41ed85950e6a0754ae382230f4e48248fe81eb0457146408a41d59ce625c46a741af87621cec056887a831b01740c682f30686383a0c6c34303190666364890d0f7e0dec30286a6831b0f6c0e387351dbe05cc73a818792e235420b9c3b105f6061a0b3c3b10ad60f6c2ca81c70032245cb4985b30316235c46c882103aa075c0ac831906420a740e08447016a466c801405d87620f6c2ca80192af6574440f8821241221f446c82f323fa07ac39d851d0316045402e80c5044a384c3b08de2818b386c4d488c113490176062805d0f92140c1f88959045503161a393e10bad01767628d5d215639fa027c0c10ad60f6c00c819900ba29a40278e3f138a09c4179881f1c8a02841a38e47031a275c70f405d8032031429c816700ba0bcc2b585950b6a02840b98f8d01be275c410809d122638820b9c3b10ad638cc0b980b7103e0d7a0b3c475003206bc0b3421d9f3611ca0ccc0c1003206641a18e4708ea1cd472289890446563c70f419985e600640628539090e0ec42b58595014206bc0cc805d0b6a05cc40f81d701aa050405a80b71a1d05ce1d89209015a051202ec77f076215ac1ed8595038e235c46c817324121f8441091fd00ba07aa0d7c56b043a0d1c364843f1c95066600c81679c7a02dc3688f9b27a2346a062c3b10ad60f6c2ca96930b660bcc0d7818b11b20284410920d03aa206c0ac8791038202d468d83471a3103060628c3b01822f9c0b385390695059e00c8bdd075a))))) (q (q (q (ReplayFast.packedGroup 6 0x48c59640c18cce2122044c667020d021e03e805b0012032457a8b31010e2ce4044851d01020314596408980322c9c46c920d1f76105c59b4087966215942ca8019164e25f424380870a3a16d420b8b371f7624ac96a82c324120512043c3db0b2a00644be88d70a3e482449c8b2903d622fc16a958f164901f6077941d01820064004805b011203bc0b68589039202040b3807d0f7e048c23e85a704a60d0c36391a1097e021c7a1407d8f7e0bcc58d8b450cd21b2445586e50e8a1d2c03e416d96ba05b40c2d41d010105b62ca83af0172176c087c13516d902e61ed8595075e1fbc5cc853901725a4cb2682f306f2062c0858b211696569c5b640ef8182016c00481c9021e03bc4cb8081295a048c5b182f3162e503c5a040ef821e1dfc04480c107b6071c1d7805b003203bc04085a102da0c8c3ee891310f624ac52089bd29360a7c42c831b16a505b61918b8681df016c044810f01820064a56813905e6059c5a280ef16cd059e074844282731fbc1ed8b5d17320a0428e853911ae224429d410f80b600240878b9b02462e22087c08900b62e9c2b4801916be03a4385808111e25b6c5b787691645041e05d89ce82072dbc8558b2281df2e048558b1a81d304e428e40c58392162412984db0b4e1e0c23e846f0e9a13f480840c180b60024064801915f2022458480c11606048c57f40c18ad21c2c7dd88f1126a2bec43c851d05e6020457b876915e502c636581028113105c004405b840a002606280ef01d20024085805b011202c406085950ad61efc93b83d503d611344169209020e20847c682231d2503be07480090216016c04480b1024e030429b80ee81d30024085805b011202c409380c101de15ac0d4813b10a607b4226882d0e6203a430f81079b1e02ac6cb40ef8b2a006422a881f241207ac1ea9477027502c6064928d0112016c004810b024e03042ca80b10b0206cc21c81070292008c09d81eb105a043c28b8ea081630064058815301de0572058c10b003203bc18980b08183016c06040b18ad6071400c877f07d2214c345882d2412208490680b102ce55ec6c88e9b2b8254ac3c841679c520914717415d9d523a74ae88e30820f048408e80bf08721364083414d8b2a15ac22685b507ca236441080ea82770fa41f28df281d70284abd8dea81130224062c0c925190226064805b176600240858089018a308c2ca87bf0dea0df4495920924ee0f540f540c580b60224611856701922ecc2ca8009021630b41f4812710a61a2c0c38831184a30844a0853900ea309a044c05b0112054c61640898192016c5d98019180e2f841da80090216214c4168831241a25049ff86af1796022441a8c2b0f223eec33f8c25060e1f92044c13b2b61016e06485ad042a016c004810b003205342ca83db03d620b4904883110f62504062812701d60574307873b0032022467b80b50cd24f4410e8da281131bd404481ed083e4ffa075c82101d63e341798e07014255ec39d8e0113e6376a0b0c1611daa3b242ed8e6a82c34f043e48ecb131639b2062c59502160f6c0f5882d104247fc0ac856b241221ec89b80d51062006409380c502c2183cabd816d1b6a33dc0b385b082db1a7c68e87c92a1233c20b0c01902bb33ac05a866927a23e6c2398d74818b15ac410913701aa0f6c1d892d123fe071400c80eb05e60a7440d82a5014255ec39d831907121dfc0ae80c50d3e38342ed8de282bb12a47cd900c829b0024093814d01920064b2a80b50cd24f447cd847318e105360a68009024e0574064805b0dea05820aec0c900b60534004812702ba05861798c8704e2323a0aec0c902c207140ae887d104255ec7c68c8719a633344b489f3194d057600c82f3055a05720b0c01908ea31aa0aec73b05e632020a6c14d00b603240b0815d01de31ea0aec0c9003231acae88c7502ba31c20b0c00908fa032402d814d08ea006407781610b0210e400f963527a25a6a0b0c2f319125744647414d824e00220a4c19f02d903ae2b580ea80b703242d6821500b600240858019029a16541ed81eb105a4824418920d10f62504093814905e60fec0c2414997c608e45e1405b81924a34004810b003205342ca83db03d620b4904920d10f606343d083ab022a075439d816105e6016c5ef88c10cd21efc5f683930291058639d872d02c2176c7dd8bfa83ab006423a8bdc831b165408583db03d620c44a0920910f620b490681c70032049c0c28bdd17de2f6c1d6877f017a4ffc16680ef10b22fb41c9831b0f1d061600c82f318061cb49ff8bc50d5e23043348c0108ba1b9a0b9d3ff0d5e21720a6c00901922eac093814c82a7507411641158f7e1b2445587450309039649e882d11b201742d94009819216b4004821480870f5c0b940098012013c021406385f654b483340438012010c03180c901ca04540c381a9285e03a46c7818d07d20324a17821b13e6365c024893902a63d949ff87310d5e174c87a40e98ad60324a1781d51f1a09c440f8821241224e41f788d92abe3d942d987310a3203a20eac0191d0202dc33384731f364f4469541a98d263a54278881f24123a2c1488ea320ce27cc72f4187822a308c61680c9285e061c613818d893213ca0c3cbe10032301c1da94ad182227cc615837d028f1a24495806900250456064942f176631bc65f8c83196a) (q (ReplayFast.packedGroup 6 0xedc09c405b807e0324004820f15e900fe0048207007e040c00480c9003203bc5818b9916ae0ed4b58805b2a021e7a02dcb8100be2114382873100b503be00487cd078a00fc08180c900322c0c5ab8ae9038e0ed47c294a30e9e04145c58b45103e037c14283e51eee111c17d960f16cd00fe0048207023e002486c80ef0faa0064333841b0c2a1c142b2810307fe03240b783bd0f1e24c445b81430102100419181050aca0ef486c87050f1e24d43f8892b1272211439887d5007e05cc7b2890e82e72b5c9fb8b00807f00fc57c41438aca14e426891d723d647040a184f482df047c00480ef00322114398810301922c245778b5d077604e4abd8539103e020449c84011eca2e9a0b3c95d125503be004820702ce040c08f80ef0a72020400483c5108a4364a51840112ca1bdc3a88091209a151c2a280392a3e50d459140ef81de0ed400483c50aca04e442294a30e622b7451387d915e1059e081811f01922b5c07780091f0a2c04940882111b25a4408287d102c6445c42290d90dee1c7428e82c5037221fc04040ef80123e1408287d101920064077803f807e2d5456f853901be3e34040881f080225948938b5f2aba2d3a09cc56502c6019a08fc009040e040c00c811f02722d4a08fc009023e14e41e294eb0206032400480190f6a2bfc0408b41103e10043fd8b8882731c3c572411f8012081c2b281030192047c09c83bb02ce57440b180671611059e00c8b5282730024081811f02720204200856507fe032400c8adf02ce16542d988d9241a3eec5774167a48218cc5df41398206047c00c851d11b220843d8810300322b7c0748aee823f00243ea8f85020a047c8948b170faa19a43bb926b05521d4404891ee823f00247c28565019204e408f957b104223642d986f5295d047e00483c529d63e143ea856507fe03248bd87d9295e16cc46b893902ce020408f8adc82cf49044c68bba8273032400c803f95be2be401f8b548207083c004407d977614e45dc40678b2a173c2d9405b842e1e3a02cd56f1ab900fe2ca856708d10026033818700ce032403e805b001223444958939007e2bf45b8859500b100fe468893510f224ac49c92090ace020401f85b315fa01748338b7d29062d82004c05b0012019c5bd4059a83a1d945be403f8b22165465c40098012016c05c805b00fa019c00485eb16ea0024a2087050126194c30d87c9003201642b3851d0a72134446c88b509ea47048f5803f23ad01f6033807d00b62dca033c06700b600645968667020e2c3205cc9a30101021e00c8b2680cf019c05c83db0b2a016c04380091346040c43d887d241248348fe81eb11a2062c0859553170d040e09c80b900b6002404389a305e61cec0b381031ff61d8459e416781720ebc52081390e760bcc02d80670032002404389a302ce19a40838b41281e2d8a0b3cb210bf62c3c0b0c1d511a104e605c805b00ce0064004808713462d7446882f3241a02847fd8913020502e602d8067010e032409c80b902c20bcc39d8af315f606b43aa941715ed058643e920d2cb504e606480ef80322be2033c009010e04e490a870500b60064064807d017203bc5aa8b910ad223c4b708b650ed2019a09cc0b900fa596402d8b8b003201f4043805b16aa04e47fd96e08273016c064800900fa02e40778b911f761c2c49588f11272040cb708b6502e62c62077c205160102e600489a3010f0024303818d01de0f6c2ca8009010e02e409c83af0032059c10285db021e1a24179900101420de459e410f821e2d72077c0090c0e002403e80ef031a0f6c0048087017204e427187a100fa006402d87bf27c205bc36488ab0aa21cc43a2874b123a093410c867d0cfe05848008b6506f22d520b0ce430e5e05820c6c0c902ce016cb314167a146021a09cc3d10c5503be10296e08173063404380090c0e00240778139214602e410282f3168902e60b382050171063604380090c0e0324004801901de081457c8147960603a45844139a14611d2077c7b90011021e02d8081010e04e41d7807d028e040c0c681d701de0bcc5a58b8721562c820ebd4ad2d72006429e826b050201a44bc41d5ab1e24aa0c6c07d05e652b45a18b6516fe42ac033410387b601f400c8b9316be2e9cb6d868920022e241bc8102828f17ac0044139819200645858af901b62bec1798af715e642ac57f408780b6020406494af075e01f400c8087028e06340ea80ef027107565cd8167174d06365c881671715051e043807d2dca00240a3818d295a01bc5b381a98f92024c32987530eed06365cd85390126593408596db0d8a2c8a0a3c3db2dca2e4c5c594ad05e6024c29c8b651686098c31c408780fa5b94064801916162be458183dd01b614e457d827b052e021cb3140ef828e2342037c77f07b6071c28e84d10a72235c44f88912c9a09ec14b969308ee11e4037862506e90316034887a80fb03bc02d80090b120724064818d001203bc03e805b019203142c481c90b4e094c1a186c70f7e428c23087ae831b094c36384db21460e9a0c3c05b165505b67418e891c4a0b247dd40ef80320324004805b00fa03ba0a2c6730d6a216c48440efa85e2bf45be841716f615a4077892b126a4834904893910f216cc091c05d12260202077c80b018b048c5b840878e621abc2d78af280fb016c03e80870012) (ReplayFast.packedGroup 6 0x1fcc968814b11b2208489b80d523fe235cb30810b02ce002406b8391001e050404f80a9006e06740c680730332346c10f8d5c833b16542b585b511b20f6c35c81d50292073405081991ca1063646c882123fe028409c81631c19052e46b88d9241220848fe838323fd04e646c882123fe235c90491fd241a0f6c1d885950ad604ec890813909de067209cc3db0ad604ec0a5402f913a00bc9248233088101ce1d881c502c60c646a8816f1a09003600481910019002e09382210d96002c0c690f4801b0034004807300eb03d436186a3016e199c12a945680e700248c6800d801207fc0398c8302ce32f403e856b072232fca1783e7027232dc0068c95002a14e496f92d2801b058c7dd800d125632e449c8075196504e600481ff00e6320c1c88cbf07ce50bc65a8167197a01f402489390f4e1cc409c8391016e1b44a2b839b085a114465c84252b2a12e209cc1ff196501ce0eb813900fa00240ff839100e616442c9864f002a57446514073801207fc03e8073016e1b44a2b91c7089e4f4490588d91186317c29c8c6080e71e240e88073002a0e2c29c8cc2827304e40eb420d8a22065e245820d066504e6271800903fe01f41c882170b22164ca5780150272221c65181d5032e32c210bc07d001207fc1c8894501ae085c05b86d128ae10b4217845108a6109401b87150622052441f88890e6227ac10c8c59078e585a10cc3152b8e091c9d685411961085e4a283b103aa1ae443e8405190a332c64b820d876207140f6816f103e24ac9af91fe83db0c6418d91b483cf002446c813b043e075464c8ca30cce02ac31641d783ae00240ff825b199202dc36891c727a231920ebc1ff0012035c0da8cc9016e1b44a2b842f08a600dc0a4888913d631920eac0091042483490591ff224221ac84341cd91be04ec3f9873b1a4d05ce016817283670b0ca45418780d2012209dc3b711b2423c46f40678ad6019c3c99692803f007c09d413999c20a4466d40fb877e03ea03ec20500fa02561c8800880fb083c0ff800901ae061c03e942f185a2ecc0b38c2b012a02dc3689457089e114c61394ad18222f2c812861d27a2301c01b88a3027205248e34095841e308403ec009030e035c04a80b7031a01f40b3945718a6113c2298c4d17b240944f5861d181e222401b80e90292311a0c6c0b70d96049c92e814107e225b48128306830f158c0c381b280fb025405b800901ae1b44a2b845108a601f44f5861d27a2222401b82350292067c21291c712b203d4517407d812a02dc03e945708a6113c3688167178a06345eb82c32c0619fc9588035178d06360048315234e03245eb8bd3058652b429c960317922f4433f8149057d01f604a80b70012035c0ff81670da2199ca2b8bbf1022113c229807d085e00dc0a4888913d62ea204acc39001206040d9818d051a1b2c1108127283e130c1f8893b12da143404a41b3987e06d461d418d831a00240c08167185e00240c081b30b2a302400a86b900de30c20d9c009186e2f3405a866913d622741258bf70586580ca42867f0e0a125c3ba87310e920d746094191851a1b2c093941f07e225b49e88231012906360ff8bb4830f1a8c0c841818d4656dc36141738ff2253a0b7c3e70efe22620b3c25b0011050e06b89e48277137439e413981ea03a409c8c250b662554adb41398a72308415a8c2480b7197402d403f8b5200fa097c3ad0655048e34d865e80471604011411f87b604ea081c59506ed03be0e6871a81c702846e840578532015a00ac3150029035e071828e81930f6444840a7873a09ba042c3df060901ee1e789fe80bf0e5c3ad405b8dbe1b8201fc1cb1179002602b80090192081c02d805f007e040c03d8b3715ea16540428049241224e405380d7126a483443c85b32a02048c59c40d78b9a4482053c05702062cb203dc05700b6040c597403f80123e0401f405f8ad6159c5f2405b807e040c02d80092a02029c2ca805f010a15ac01f8057003201ec15a80d5013209646be85ed103e208403492d280f716542b58da51b4601ec2d98517127a20b402e40a780be021401f80c900ae31ec04c8c70810b015c004820702062b6a02fcf850011015e01f80d700be002410380ef0ad6083c86c88450e0a1cc40538271010a24ac49a920912721fc47b280570132079c2ed84010c7e2d92053c0092a02002406b88450e62083c02f80ef0ad600fc7c08207174e3d9449e8939104216e4053805711ee2e42077c103001200fc7c080d700be081c1578aef21b221143828731010a24ac90489391eca2bc42ed84010c7e2b8206bc0d700be002401f81031f022e1c138856b00322d4c5bf85810faa03bc5c485db08022d8c0409067105a208490687b70c123e6c22440ef962e19a43bb87790e621c140c08f6481af0024103810315c9021e093812e80bf017c00c808902060324579405f8192040c57f405b8366020201fc05b007e040c598405b807e002402d810300be081c004808701ae14e4040840101de047c5f68be302ce3eea08fd57b2ba2207c4ae8da281df2fbcae88dc281af035c043405f8012081c01f8103010e00fc02d810300121f4406b853900be2ce40408b2d12ca2b6c5968b292af6545c17d881f0e0a5574196405f807e016c081800907fe017a06bc5950aca16cc46c88212af62b6a02fcadb01ae))) (q (ReplayFast.packedGroup 6 0x2b7c1e3819c80d300540188019014202f400484e300d200be29a94ad15ce2d9401784d316e501a61dc8667001214d4a5682af0b2a03242d98069125601243c78ae10e0a4a6c3a98749084a2b6405d889c81931dfc1f280090a6a16540e388d7081a01a43f087d501922b8c009c3bf0efe0f942ca81c70092482449c80692abe214c3d487a71e46004c1b68193021a1acc358873311b21a140af84f6817b002429a94ad0b5a01ec5b640a1801202545d380a117261a8c04a83531711028604a80090a6a2bc42ca85ad009248248338b6f00f7134c10a4031802a00c403d408b814602b203dc009079a16140bc81e101ce14d404a8b4d295a2cf40a48695015a15fc5a040318296002410380150032179c1e680ab02f25ae4018803500f60a8426c8695295a2d8c3ef80ac80f752b41e680ab01ce05e42c2807b01420b0c1d9878f0e0a141c26c86950afe0704045945681432db44a68b5c80f752b43bf83e5038e0eb4064806910f624ac05e840b00f61e3c382831b25362164398964280f70f34055817916da2c840a480bb015a1a5201ad4ad079a02ac073817916c2052434a80ad0afe2dc2018c3cd0156039c2878095174e2df403d8b5f2c2e18a401a80310d7101ee3be83cd0156039c0bc809500b22e245b781490d2a15fc0564019801206d400ac14d00f600540508b451696574456e401580f6053400a96b100322e64574897f001214d4a568b6709a62dd401782c3293603ec3d68b80803301ec0a681af002b165404a879f17362bc45d38019078e0054181851d20ce23641c38b6e829b002403d9489029a02040d981bb040e06620ddc0a1168a03a45a54199829a02043bf87ef0b2a071c0d78b8b16ea2e6416189bd29360664064870509122e0494d87310816144c99c41af829a06bc04041b3829a02043f7809517362d345d3800901d2147429c83e5079a2d7c46c969302ee48340ca8b6f040e4e1c4ce8b7c80f706cc00485ad287e1f2403d82148367184400441af924614720cec3f515c1057e41083b714a6093c0af402f8ad200ba0c6c3cd0e55043e0878b08830f2dec0748b7482db20842f0415d8bce00220a6c0290011052e29a80088273196c06a4123923a23ca08fc6670246106a088c6690ef21ddc93587230806044203dc60b0e26274435095e7072e01ec1629326823752643bb40eb9f3646443ff926e810b0b5c04240d581fe1dda062c68f0386536438140ab8b0a58ea031c1c700c501f61db8315044e469c8a5807c810b0bec1f0836080e71c14039407f8e9a1dda03ed57114a501ce29c85f480cf1b2c110812721e901668338195038e0eb41bc82fb0109003e32e86ec801b083c00481910012015c007800d00fa002402c80b700fe059c0398391023e3aa474e815d077e005429c806680e7059c03f8059016e003c006859500fa15ac00486d128ae471c228844f08a64f441348073015616cca678725077e482c024893d105a01a49ff88531cb227346f640ab91ae2364904920b2d5d01ce00780731a65025e90489390376214c4e593fe80ff016403f82910012035c05b800f001a165403e8391036a1b44a2b8e951d463aa42178453009200dc904814920ce397a03fc059001a002406b80b70da2515c217842d08a2114c21280bf006e1c5441f873128620d62039c9eb001e00342ca807d037601246954059801e01f4004805900e6059c03f850f002a0e440ae407f82ce01cc02c800f00fa002403f83911d52025c74a407f82ce01cc02c800900fa003400785950ad616d446c83911d524b7c0ae407380b2003c006816700e6143c00a816c80e7059c3d08059001e00342ca807d00fe01cc90489392abe01740f884a5012f02ac74285e11d0501ce2b588d700e61c942d9407f801a0fa402c800f0b2a01f42b585b5029a402c46c810b104203ac35790f505a5016602c800f00120e44745405980fa003400780590b2a01fc04b85a109aa0fbc01c89eb00e634aa04bc7a102363a1203fc595110e0174740807380923a2202ec3e9241224e40dd81eb27fe24ec4e44059836a0022007c0090322003a00fc01f039d003e004800f00af03d435187e500e9003e007800c805f032406289c0801f059c1ed807d0762002402b839100b2003c05b9457005e019c227807300ba354429c8d5680e7350429c8d4280bb16542b5805d012e01bc00a8d1480bb16546a581871a9d003e02c80090722059c03e800f0b2a074403f8ebb1d8a005429c838a801f0164039816700fa15ac02b805d019203540078e33002a14e4755400f80fa15ac1d8805700e6016402e80c913b644dc0b38009001e06cc13382b281ab01f402b8315012e003c76481e31381017605080971bed0166004839102ce035c1ed807d00ba02dc368866728ae2384217842d08a2114c21280bf006e1c5493588fd033e4a6c01a818b24ca1cc48fe89eb267220b402c8d1a80bb00241c8807302ce01f402e80d51d661ae41ed83b10b2a07149f68ec51c7a0754024882d10fa07ac96882cb03da111a06ac6b900fa003c7198eb103aa21f44e0400f80fa15ac1d889db226e06cc71d807d13b647fc0ac856b226e035400483db1a7a02d430e800f11c207040a18379033e399202ecdff014206bc1ed85950ad637f46ec81d50272571c443882d0b6601746fc407380fa16542b585b511be) (q (ReplayFast.packedGroup 6 0x241f881c9079a0a342dd8079163d01ee2cc813480a71624323867b04ae19a4a3180f904f2014c0578f9b2aae03442564079abba095c44b812480df00045d1807900de06a40fb8001160e274c5b5407983ee000403c8e5b197652b40374079800206a4752406f8002002403780791dce4f8c00083ad0b324f8409a8e7a80f3002400093c1174901be0008ea527823a9a004c20900022d241038001001200bc0378b3500e700041798b7880df00040bb83c9163e08c44a7866901e60a9c15d4069a95a2e92018c001174500be0008b5a801307dc00440159f762e5a004c20900022c1c1048001169201a4004802f041200043be805916d600540008031163d01a6104800100d200240178b97169220045d24069801200bc104800116921df402c948316d501260008b78806b028c01a403f8ade1c2c246848f136212aa01ac25d2bd900c61e680ab02f205240458694805f00040178209169100be1048001174600040048b07038e00bc5d2877f28823f043e480930c221c743468b3500622dac0ca873906f212ba018c00102722c7a017c7ed0053000400ac2f3166900261038008801b053c2224009800208245bc4001801a0024000802900120004a49801480530f0ca51401d8cd21dd200ac0152519004e0e486cb002500660ba801d0a01005600681c900020024034828d03ee081c01a804900e60f7400c8af9002a524401f8b0280330124000800900d2081c01a828d079a00a404a94ad00320574055818300622d3c39386b92c2e193494d8395061651a4114401980d20124a568001039200240fb8207006a01cc00c85910fde00bc979822f16ca01bc5b3402f8fde00bc906877f0b222d745ab83b30f221e3c29c806f0d7501ce5a88afd045e52b45b04049803200040048207006a01a40fb828d039202545af8ba716162df4117856907b62dbc833819510625a4c4a085392922125401fc0b11e7900660008009040e00d40fb8069012a162c33c945f16be2be4a568019169d00d601f816703ee01a401a80db009200c457d8001001207dc0348035075a16440b38315007e01240ae96b90062043c1e680ab01ce05e41468029012a00bc90687910f1e19fc38282bd0a124ccc1a8886b234e136426b86550afe57b2018c009079a02ac07381790b0a00041468030809301a40a3806901b60024000804901d22d9caef8b1a809301a400480010502577c5904035807e059c00481f700d2061c01a8afc807f059c0348591000200240fb828d079a02545d38b0b077203a45cd8585040e05e40558b7d01ce04d45b7803187e205240ba94f101590066310858b051a0f340e483f101de16ec07e8175024a098409982f0802716848c78133007d000603480310026003400c800101c2025459f8b4d01b62cf41458b40803301a400c804880d300340a540498002004c070800d15ba01a45a2403fa6ba162423e855d08de11642b080f909b60d02000c0310032004c2d480e103960024024807900f601cc351843306a62074a868001007d01ce00680090a6a01cc00980e101b6164c0748487055e16a41f3897f15d22d9c47695c702760fcc0d286af0d661ac43d385b512b24d7442a873309962e0422888a90bde014203dc789001a002429a8ae3030e02645b84079809201cc00680090a6a004c2d480e10396059403d86a3103a0a0421981490fb5012600682af001214d403983e70b261dfc00980e101420ee403c804901b602cc7a085b5017a071447695c70d5e1e9c28880c9032e2d92064c3f3034a05240d1817d05cd02f6570828b15c902ce09d8ae12976052456c861d04c90126050807900e60f9c00680090a6a164c0098ae316e6012449c87a71eb21cc45b083f3297606940a4813102560dc413280bf071a0e740e08101016501e600680090a6a004c07080e9077201cc1f3859300f22e2c57480db00920714ae38b6702de1e9c1f981a50bbd0286039800d001214d400980e100f606d414094bb034a0524098812b017e1aa45c3407b801a002429a825b15de01a45cc4079801a002429a8ae300d22dd2039c013012a00340048b89164619ac05d847104fe2274228845304da222421281a512b101a60b6957a80630804009401983ee004e006801315ee004c00c8069006201cc03c80090d460d4c57f407980260064034803100e60f9c2b480090a6a2b5c1df81c50efa164404a8b01009224e43d38f590e622bec2698afd15e6079c21d88c30b6a083457c4073801214d42c88ad716061474074843711b22be47ac83c7070e2bea034c0090032004c29a8ad7161250fc0da87c915f22c0c039860a8063004c04a8b0a8033004c04a8b0b07ce0054581820715fa002429a80190e4e1c543918af9084a2bcc06d85dd15f603fc12f8079037a0dca00cc01300120f34055817926661424987854f09ae2bfc216883c802b002429a8095161618445848569079a147429c80e911b25b6457c920d0e7205dc1038afb270e267457e4013801214d401880950b5a004c5a694ad00f62cf2009c031055e002429a8019002a028405e80130d460d4c5728517005f16540724013802a00c400c80a1017a002429a82af09c60324017806900262b92064c2af001214d41f294ad09c6165406483bf05264484382801316aa09d45b24013877e1dfc1f28595038e01243f080128193) (ReplayFast.packedGroup 6 0x654833882f10ca0d6c12589eb1ab100d6000821100161efc01a839124b235ec17980e2806b0004005821103fe58743be803518922ef400087bf0722523492c91a117d6306c5ff873106f2014a01ac00100161efc0ff821100ca00d41c885a70d8e054c87586eb0dd2013c32e86ad0d22112a01ac0010f7e084401a803d1dae335c01f948d1ce100fe00083b30efa0bec02c89871c1619c46d9403d80021efc9fb8391291a36e463c964b1b0d00d600087bf04220e4492c8153127e36aa005c00104220194005803d1c9a3b846278ee71db6165c0ff8ce3006a55ec40f808705d2276c70b403d800200f4005821103fe00fc7278c0d1c92390464f859700ea35ec041805f04460b1c02e8089012d00fe00082110016019442b8001042200f40ff800b007e312461e8bbd188600742cb807513a63eec334810718360174495403f800208440ff9645001600fcae88ed7014e335a01fc0010422025201ec00100160844032803d189e3b9c01f800100ca393477085971db6121c01a957b103e356405a93d10cd2471c239805c807b002c0008211011e00f400e8095aba23532047c487016a4f4433491c708e601a6034806f800238e2034c001186a574475b400b80020844032800b00de3b44043806927a1021e00080651ab101be00081ff001608440378d5b04220254047818f0302021c04ec00111ca33d2047c0012c8a3b3461e8ccf0b2e036c734808f014102560008e41031e060404388e51af501be000964527a201a47668c3d1c82333c0538ed280d316040c7818101d500760008bd480170004108806500d207fc0058ee119c63b9c01a801d1ab100d60008e4d004e1fa473d401d800201940a48971006a385c04a82f31b7d002e00081ff003a356c00081ff003a59142ba83b104e200f40059633059e1014474831f10fa1c1403e920b00dd002e0008d5304e207fc2cb809d000259140508c7900163232050c0012b8e4eb439885d300ce342204ec1ff0002318c047c2c71382025c43d403d8002345a00ec0012c8a00747278ee319ca00f419a8e7c807b00040e2814912e200d470c89b7012a370200ec001016a59142ba83b104e20284041801d1cee2b0c66e8379013a4b5408182cf0d7e036406e948b02b600f4886401dab8e165c047801d2759028600080b52c8a052405095c70146040c052401d8e620072053d5c7016a165c052c7a90d5e101c41d867f1171028e000809918f102860008d7b013300d404ac0d70c3a00da047c001224223c42038cac810700047248c9f295a388a00ec705003901a60008487042201946068c49189e31441d6857303fe036c5de8c1b00d22ffc17982c317d61e3cb0187050cfe020c33380b708e24a6c3e586e70c761d2421686bd00a1020e00080d71892036c60d8149004200dc01a8bd480d300044b88bd480bf165c3bf81c50aee088c13892091272557c4298f6527fe1cdc28d889f018e0512029c195095d00fe0ff8ce28037058c2688fbb125624d444f87f1007e0762009c20900320024040800d0026005200cc0090102072400c8585242a1e1c4bd4019800207dc1048009010200645ad8ba3172e1c2c029941d0035014e0008209174607dc583800d166a2e3c7db892b001202047fd8ba52b1e01a200cc009017100560008b79166a0bcc5a4400d840e002404083cd039200640068015074a48bc40281dd01ee039c38485a104fa5a04a7c4015801a006400480810106014c02f8015079a06b447d83f10ec62564207405f80123fec04040538012020400c808302d200360048081001a1d54096874d0029003600c81f72c5e5adc0048081079a072445d80832572023c00681ad03720ff40f0854b075247643ba82bb0cd2565a006c5a1079a072429980cd0fae14c425d81e10ab2136c00686612b15006e0008b5b16922de45d18ba5160e20045cb401980320024040808f0eaa014c00a4019811e006c02980090102017c00a81ad0b8e074ca39801880bf002402f8080811f00240c2405f83561e72013c0012ba5006e1e680090102009c146805f0eaa1d1c00d83a5245e063415e80f703b6023c0d09406811f0a341ca80a7017622741764015800207dc1048b5b16f22e945838b6b00d20eb496a85e70029006e146801b0356115c052808f0fce0e9415e4069800207dc104800901022d6c5bc8ba3174a2c1c5b58b8f075a4b542b98015245a5212013c1f7001202041e681c900d2009c04a81ad037a06e40d083fd0d2a07842a4850100be14ac452865d086102560e4800901020f340fb8069004e017c3aa83fd0c5e0f342a384dd0df61c0202fc00900be020200ac00116b600545d14027804e06ac9b480a50eaa241c1fe8915113a2292034c00908ca020200cc531287a033426e801880bf4da41e6933720223fbc1f1405383ee0024040858b05be04b433c86fd0a66014c02f845b0c423fbc0ba405f8b1619e409683cd07fa16843eb88b10a61014e29985c7011a190c7f788fb00be4fec0ba400983ee00040298009033608245838b6b00d2428c004408b8cd25204ad1926b09c901ee3a4875c80a7082402940798b3a1582029c00116b6081c029406f800233d2029c053009201bc0008b6b077207dc03d8b0680a7000400480790186014c58f407980de000400493e1174a07dc5838b8f00f2058459a40798002)))) (q (q (ReplayFast.packedGroup 6 0x1ce40ca84d1105a1abc29181df241a1ba42779268814b08543ea94d52532108a045c21504860854053808b010a036401794a30faa029440f957b01e603148a940a5871e0e341f6859b07d2482449c81e910a6062c085837128ce4aaa045c21501b20214053812d0116482442990670cd9022ea5183c30faa00bc40f957b01e6029404580a2814b1f5408880a28027081c009405b825e488c39d4055846a08fa013c0a5002200ac068803101f61efc04380a927a2009c00b82370176081408681ff012e0154a56864701ce240c01b80d31336043a013c011006202a49e882270cd202943df80870056034407d8027040a030c068810d00b61b54968873110fa1dd442f8705025d02a600880ae80ab049400b8054814b004401580310a060344092800500ab0bcc05d402b8022083c01840118022096c0008f85020e04b405e80550702081c09580a704020f7c14281c50776036401580850efe166c7c6881f241224e422388532abe0d5c3d54055800202f4096802f040e029c0e283b500023e1408383c50fa2490c09587d9050a02147c6877f104d0046000812d0f920044052803e8023000402487c900aa004405340558bb2004a008c7c9000202a401780110c160e8c38286ef01e5004617d80110f92000468e80f12c2203ca008c001017a07443e483d7020a01547a680a3002219a4ad780f281531f2400080a58e420266a8b806280f3165c01cc039010101a6102800a80cb15ec23e807880b707fc04b4055820e037c053404f8db619a447a403b818e02b407795d101a100e601c839b0cce113c01d832300a900e610181ff00c500cea1e877500b61dca011c69d074100861088004803f0f748b4401186f20bec41b4005872200141028011002e0072008c0110002001400b80ae802300440ff80050042007c00b80b28043001400b80a4803f00140c8801725be24f4416887d1eca4ffcaaf88530a421cc4357818b02160b541aa84c30572040a008c20f011e00041078053040a02b40ff80db000a064496f840b0131001610281ff041e004406b80010046036c0568053018e57440778391011e0fa42cd8191000a007c148804f080e1c24890883b0e0a19fc01040238002008c0618205021a07fc04b803301d655ec41083910322021c2058124806707fc0008023012e0f6c06180d7041e0814005801f09aa013c0a8818b035a068403680fb02821cec085919c80470ecc1078205001616840ff80d70722064409882410066135444380230072013c032818b0e1204cc0768405028221ec085920903ca02ca019c20f040a002c00080110b1a02a41c8813500d207fc09883b301ae10940b8865d0dce1abc01987310ece1d543d289430fe60374520813300462272019c65d00023fbc3ba83010c261b4401940a98b42035c3c2874709b658047f78151060201b431180a880d3081400088c500d200ca054c317028101a634e811711e61794212406581ae02d413b8709009f1354485403380d20252011c0d7003f0c04054870909ba02a404f81bf027e501c0ab85ff071a0bac16040118302008c07a820501ae02dc00f820f0282002c008402380ca035c07a80330302013c1078121024e008c1e3882b03fe10ac214845f006e0cec00188fd033e055407e813b0dfe0ff42d3849a82770f1c97884910cb2114423840fd81ea0f1c0118138809f035c07a813d006705040de8301120659fc3af854724ae118c937402381ae05ec0b5830102860502008c0f503fe00cc2c082b5087249bc11d81490046004407e804f011d00ce093811d00ca00cc10290f7003e001411880b082730c2c24e40e1835a171c1a7823d2b150376070873b016628e406e406581ea1a8c25440018002019209ac00110ad04ce000963282630004b22412d80022daa095c001169104960008e16821f0004768410d8002313a083c001171d040e0008de08203000473140fd8002396a07dc0011cf503de0008eb681e700045cb40ef80023a62075c0011db503a60008ebc81cf000477040e58002331a071c001199d03860008cac81bb000464f40db800232ea06cc001160d03460008ea48193000474340c7800238b2061c0011c9902f60008b34817700046df40b9800231e2059c00118c502c60008d30815f00046ac40ad800230a2055c0011869029e0008aec814b00046ad40a380022c7a050c0011a7502660008dee812f0004671409580023b02047c0011d4d02260008ed2810f0004773408580022e92041c0011b8101f60008ec280eb0004757406380022e1202ec0011bf501660008da080af0f7417b405380020844752404f800232eca568e9e807f00045bc8b6b06f22d6a01ec6690f921bb201ac86b12be43da002c001001607fc65d80651d4a1df47168c29076e3a7c6f783e5000a0e446ca82852906018c72d40058002002c6148e2d00ca3a7c0ff8cbb1bde3a9c752877d076e00d40028e5b00371ce41f28063010a232a002c0011c5a32ec000806500ae3a4475385991d4a006c74c8149013215dc1db8097103e24acae08a5314661faca459121000a1c14192807c803715dc3be81c5003500d6000800b185207fc65d8def000236541428e2d00ca0f947538ea5038a0c7474895d11d32145c205400b80020844032800b006a3b843df81ff19c6523400083db00ca39340138e7b05f6) (q (ReplayFast.packedGroup 6 0x1104321808d006e13642b08677017e104c283402391a6190c020808d094605042538009006e167424d84df0aaa3f6200dc0030c2e018435b88d30dce190c02080190036092400893130b3a008c0e0802909620622014c8d30c8601040e0859d096221b2011c0030c2e018435b88d3006a012c12b86e700360924008931304060234011401b8006185c03088d30c860104025803500321adc00b82570dce0b8c16e808d20420cc40e0802903fe050422780250942006a014c8d3011a002498982030047113c00dc4b7096255fc0db4019840a08240044017802e185c030800311a60b9400d82db0032471c23f864300a209f409384df00ca002200dc0170032471c001806111a6185c3218041093e0c5cb50827c802f000c03088d3006a113c00c80030c2e018435b88d3238e005c00d86430082023418b8023023a541c01b40238006018446986b70032471c00d8317011a008c01693f509c21be43ba4023826e002200dc49f04e5005e00c91c70006018446986b7003612ec00b849f0dcd006e03088d30032222400d83630cca471c001808d0d6e00dc067811300463e6c19b87748047032c15891550af6047400440198006018446980230032000c03088d30c2e190c02081c1000601844698023011a1adc0f7831709aa13e426c81b706d61dd2011c5790012049c030857900120234444814913850086332928480370b841b38888803313ec18b401782aa0c5a009c47300190006000800880230014004400f88e20032004c0130022003c1e4800902ee03848b340118012004c026801b003202f40428011006201240968013001e0024481801701b213340838589205203e4179812b0c8e028a00cc085002200c402483b3025a004c00781772c2a041c2b9801701b24b543c7870529fe028a00bc1f7001d002600780090101004e009800e801b005c00680190191005e109820f00c500360068017283a15b2006c033005200340108017165a00ac57f802f16fe12f4011402b804200345968029002e00e4015827116fe01c4b324029802a00845c3400d80520c540108015170e005c006802b2ba220645c040298042005c014820315fd00a601e8029002e00845a98209005600545c383b325aa20ec890867f0e0a28e458b403d802e00845a98209005600545c3833d162d008e011802a807307f400b40238412005a010c211002f018c00081ff002e00a4102802b004603a401080e5012a0bcc02e805f27c201f2011c039002e00a41a78005007e017200bc1ff01ca00e40008095002e03a4102804d005601f44c480218042016200bc1ff01ca00e4011882d241a00f402e80a1002e00fe1798058807b000404a94ad00fa0454338807511a2016201cc1ff014201bc33489eb27a2092c113803900520d74861805a8073000404a83ff007201f4072806f12e201741618fbb01ee221c03440398cd20ffc3df807f00d100ce03e8211171100be468827105e61334495802b0052563c1058b408033084c1088b70802b1e2400a878b004d005600a868d0d321f2406a80190afa00543e48653012244bc3604019ac1e00bc00080150d3e17cc00c402f8002003a00ac0150f921ba200ac78b000200543298093001d00563e486ed0f121e2c013960f0d321a3407f86a100021f243b880150e3a1b5a015cae5042202aa014c10104222d8a011d06701c9007e00582148037081c007c00f0402029c007801b003e00a40428049076204b40138577005600fc05186690c3a08c4984817300d6160c33f8791004624aa015c0a7001e006c00f8029010a04b402483d70762101443d80239272008a014c671021216ac44b80a2803f007c00d86a1007a028a00fc0310036003c05385cb005e574407981492976099430e80a2803702f4007801b1e3a04ac10080728037003c00d801f2bf2028a00fc085001e006c1008027014e04b405e801f007e028c01480810c4e3d62014c3f71206069c0fa85bd0251007e042800f0402012401380a7025a0f743bf80bd0776071400f80570446011c01482a323f500a61dd81c5008655dc0178f6110f9007e042800f0402012401380a70f1204b41ee8079017a0eec1c783d3003e23a439887390e0a0204a6a81a70065008e7ac80388037003c09582010051003e1cf8085001e041c06c80a7042a013c00d8023017a134c01540238062071401583eb0be6256c017401b814e003c083839f042a013c3ea83bf0036008c05e80df1f1a0a1434487188047036404283e90b36022c022812d00aa1f540114055a9aa04e4040815913b1006e10a80a701b2013c1cf8085001e041c1f4808b008a04b43ea83bf058e1dfc0e2802f136e006c05e8081014619a4935877700aa046a045c1c507860f0405e89b7005d013e10a800f020e029c09583ed070a00c43ea888b017a037c34494c70e0a0262014c0290091003e1cf82150faa0294045808501b2029c00780bd0786579ca6b86a3072e013c376400f9f0a00c42bb87d5005e0edc09583e90efe071414280a9001e20b4410920d10b2537418f837e8153047c031400f90a6042c2cd83e903d2062c3ea877f0152020400d812d07d62564062800f084502a6120918f0d7a048a052c2150faa10440968215014e0364042858700621f541e08743072a585c07980a9014a0202054c3bf0aee166c1f490671196) (ReplayFast.packedGroup 4 0x7200fc7550199005604e80b08023005401180110176025c043801f0f8202ba00fc2f30249005600f801527c2176c1b7803a803f5074a4b93e106de007a00ec009003a003e33480b513d64f44001c00f0006004a011c1ff001100861078008802f1de43bb80170dd5006e04182710111005e37b861880170ffc005400380c2185c001808d0c86234c0208017003622240118141004a1104010814900d9008600d8f9b0c2e018401284410046012c35b802109cd0096001806111a6005c30b86430082008c0a0808d0d6e026c25186e72d4212dc9bb40238036222400b800300c2234c01a8643011a1adc30b80090b3a008c7ec84410dce13142ab867700a20c3c2428037004a19941b4843d05620922012c30f0c2e0184220875d03e6180412488ad06ce0ac2011c6170012167403093130b6e012c36e85c48037005c001806111a6012c30b86430082095c00d8023088200a433a802500124c4c2ce8414804b185c030844103fe05043ff82b70032139c0bf86ad0bee0092014c61700c2000c4698035002e006c011804b0c86010401481410ffe0adc227801911a6190c020814103fe110412b802528c100a6001861700c2234c01a80170036008c35b80090b3a00a415b80768053005caa780090b3a185c03093130006234c00b801b0046))) (q (q (ReplayFast.packedGroup 3 0x2410793e1000219fc00f892b004e008c00d958f0021009e9f080230112563c0714025801215dc012401f801220ec012401384420022007c00f0011004613880b88007002400980112bda4f4433480028023002400280108027002400280b5002325b400a4001804e006400480010022014c00480070015004601380010012014c1028010800f1ca400381ad003e203a003c1ad0026002404f80b5005206fc09f813d03620c0447c93fb072e001a014c009016a16841868301090a047426093d5101a171a009c009035a1d54a1e81d308b61f5c2e388870b424f5413486690b7a1dd49098012802f259c00b4025840a) (ReplayFast.packedGroup 2 0x2122008c1f90011002e00480010182019a003c6e90eda1b9a000c00f001225b40038009041e4f84000800b003200741df802301b6023c1f4859b004a19fc03380b7080e1e42005c0090026098400583f10386034c328830101361082005c01304c60fc40048019002207ec0b8800b061e20e2008c019003a)) (q (ReplayFast.packedGroup 1 0x340018667002d00064a4800080071f4c000c009000a0084000800f0029000600580090002004400180130cba1b2c0938119000e01ec19340138002) (ReplayFast.packedGroup 0 0x680030002001430692b0800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41693 : (runProg 6 (evenMask 217) (s41693,get4 s41693 0) p41693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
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
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h36 h60 h64 h76 h80 h92 h103 h104 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s41693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z6374 u108 108),(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z809 76) 80),(R Z4256 u20 20),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u24 Z1611 24),Z5113,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2531 49),Z5552,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z118 65),Z3618,(R Z6566 u64 64),(R u65 Z118 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4516 u36 36),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1906 109),Z5223,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,(R Z5708 u36 36),Z2742,Z2742⟩⟩,⟨⟨Z295,Z3820,Z6696,Z295⟩,⟨(R u29 Z1266 29),(R Z4775 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2182,(R (R Z5330 u20 20) u36 36),Z2182,Z2182⟩,⟨(R u113 Z2939 113),Z5980,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z502,(R Z4023 u8 8),Z7495,Z502⟩,⟨(R u29 Z1468 29),(R (R Z4861 u8 8) u36 36),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z5443,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6118,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3452,Z6414,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4294 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1734 u36 36),(R Z5138 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2578 49),Z5592,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z174,Z3665,(R Z6597 u64 64),Z174⟩,⟨Z1102,(R Z4565 u36 36),Z1102,Z1102⟩,⟨Z1968,Z5245,Z1968,Z1968⟩,⟨(R u120 Z2775 120),Z5741,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u103 Z333 103),Z3856,(R Z6951 u104 104),(R u103 Z333 103)⟩,⟨Z1321,(R (R Z4797 u8 8) u20 20),Z1321,Z1321⟩,⟨Z2211,(R Z5354 u20 20),Z2211,Z2211⟩,⟨(R u124 Z2985 124),Z6008,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4126 u20 20),(R Z7531 u104 104),(R u76 Z542 76)⟩,⟨(R u93 Z1495 93),(R Z4893 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5468 u36 36),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3211,Z6178,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R Z6447 u64 64),(R u1 Z39 1)⟩,⟨Z929,Z4336,Z929,Z929⟩,⟨Z1763,Z5172,Z1763,Z1763⟩,⟨(R u113 Z2616 113),Z5620,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3724,(R Z6632 u108 108),(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),Z4671,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5268 u36 36),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u120 Z2818 120),(R Z5781 u36 36),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3885,Z7093,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1357 u92 92),(R (R Z4816 u8 8) u36 36),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2297 45),(R Z5383 u20 20),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),Z6038,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4171,(R (R Z7551 u64 64) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1527 93),Z5072,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2495 49),Z5502,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u124 Z3296 124),(R Z6230 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R (R Z6532 u64 64) u92 92),(R u65 Z71 65)⟩,⟨Z979,Z4425,Z979,Z979⟩,⟨Z1847,(R Z5202 u20 20),Z1847,Z1847⟩,⟨(R u120 Z2667 120),(R Z5666 u36 36),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z270 u8 8),Z3765,Z6666,(R Z270 u8 8)⟩,⟨Z1191,(R Z4756 u8 8),Z1191,Z1191⟩,⟨Z2133,Z5302,Z2133,Z2133⟩,⟨(R u120 Z2877 120),Z5855,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z477,(R Z3997 u8 8),Z7307,Z477⟩,⟨Z1386,(R Z4838 u8 8),Z1386,Z1386⟩,⟨(R u109 Z2328 109),Z5419,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,Z6078,Z3044,Z3044⟩⟩,⟨⟨Z722,(R Z4215 u36 36),(R (R Z7753 u64 64) u108 108),Z722⟩,⟨(R u29 Z1565 29),Z5091,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z5527,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3323,Z6278,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3384,Z6380,(R u1 Z7 1)⟩,⟨(R u80 (R u76 Z816 76) 80),(R Z4266 u20 20),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5117 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z5566,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3633,(R Z6572 u104 104),(R u65 Z128 65)⟩,⟨(R u29 Z1051 29),Z4531,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1927,Z5228,Z1927,Z1927⟩,⟨Z2754,(R Z5715 u36 36),Z2754,Z2754⟩⟩,⟨⟨Z299,Z3824,(R Z6712 u64 64),Z299⟩,⟨(R u93 Z1286 93),(R Z4782 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),(R Z5335 u20 20),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2953,Z5991,Z2953,Z2953⟩⟩,⟨⟨Z510,(R Z4028 u8 8),(R Z7512 u92 92),Z510⟩,⟨(R u29 Z1483 29),(R (R Z4867 u8 8) u36 36),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),Z5452,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3158,Z6134,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3458,(R Z6422 u108 108),(R u65 Z26 65)⟩,⟨(R Z904 u20 20),(R Z4310 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1750,Z5143,Z1750,Z1750⟩,⟨(R u49 Z2588 49),Z5601,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3690,(R (R Z6604 u104 104) u108 108),(R u76 Z178 76)⟩,⟨(R u24 Z1111 24),(R Z4583 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1973 u104 104),Z5251,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2779,Z5752,Z2779,Z2779⟩⟩,⟨⟨Z340,Z3868,(R (R Z7021 u64 64) u108 108),Z340⟩,⟨Z1328,(R Z4801 u8 8),Z1328,Z1328⟩,⟨Z2230,(R (R Z5363 u20 20) u36 36),Z2230,Z2230⟩,⟨Z2989,Z6016,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z546 76),Z4136,Z7536,(R u76 Z546 76)⟩,⟨(R u93 Z1499 93),(R Z5057 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5475,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3235 u64 64),Z6194,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R Z6500 u92 92),(R u1 Z43 1)⟩,⟨Z934,Z4368,Z934,Z934⟩,⟨(R (R Z1788 u36 36) u39 39),Z5178,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5638,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z3730,(R Z6643 u108 108),(R u1 Z213 1)⟩,⟨(R u24 Z1149 24),Z4691,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2029 103),(R Z5275 u36 36),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2822 120),Z5800,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3983 u8 8),(R Z7169 u64 64),(R u1 Z415 1)⟩,⟨Z1362,(R Z4821 u8 8),Z1362,Z1362⟩,⟨(R u109 Z2315 109),(R Z5389 u20 20),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3029 124),Z6052,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4187,(R Z7565 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5076 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2499 49),(R Z5511 u36 36),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6244,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3582,(R Z6540 u104 104),(R u1 Z90 1)⟩,⟨Z985,Z4441,Z985,Z985⟩,⟨(R (R Z1865 u104 104) u108 108),Z5208,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z5675,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z282,Z3773,(R Z6672 u64 64),Z282⟩,⟨(R Z1196 u88 88),(R Z4761 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2146,(R Z5313 u20 20),Z2146,Z2146⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z5898,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4002 u8 8),(R Z7312 u104 104),(R u76 Z486 76)⟩,⟨Z1404,(R Z4843 u8 8),Z1404,Z1404⟩,⟨(R u45 Z2332 45),Z5424,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3080 124),Z6086,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4227,(R Z7810 u104 104),(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),Z5096,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z5533,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,(R Z6292 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z6386,(R u1 Z12 1)⟩,⟨(R u80 (R u76 Z821 76) 80),(R (R Z4275 u20 20) u36 36),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5127,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z5572,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z141,Z3641,Z6580,Z141⟩,⟨(R u93 Z1077 93),Z4547,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z5234,Z1936,Z1936⟩,⟨(R u120 Z2764 120),Z5720,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z321 u8 8),Z3843,Z6876,(R Z321 u8 8)⟩,⟨(R u93 Z1299 93),(R (R Z4786 u8 8) u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2192,(R Z5343 u20 20),Z2192,Z2192⟩,⟨(R Z2970 u60 60),Z5996,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z529,(R Z4042 u8 8),(R Z7516 u92 92),Z529⟩,⟨(R u93 Z1487 93),(R Z4874 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z5457,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),Z6148,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z6430,(R u65 Z30 65)⟩,⟨Z920,Z4316,Z920,Z920⟩,⟨Z1754,(R Z5150 u36 36),Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z5607,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3704,(R Z6612 u104 104),(R u76 Z182 76)⟩,⟨Z1128,Z4599,Z1128,Z1128⟩,⟨(R u103 Z2015 103),Z5257,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2802,(R Z5759 u36 36),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z344 103),Z3876,Z7082,(R u103 Z344 103)⟩,⟨Z1341,(R Z4806 u8 8),Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R Z5368 u20 20),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2999,Z6023,Z2999,Z2999⟩⟩,⟨⟨Z554,Z4146,(R Z7540 u104 104),Z554⟩,⟨(R u29 Z1503 29),Z5061,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2446,Z5488,Z2446,Z2446⟩,⟨Z3259,(R Z6208 u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R Z6510 u92 92),(R u65 Z63 65)⟩,⟨(R Z959 u20 20),Z4380,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1797 103),Z5186,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z5652,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R (R Z6651 u64 64) u108 108),(R u65 Z233 65)⟩,⟨(R u24 Z1154 24),Z4729,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2084 45),Z5283,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),Z5809,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3987 u8 8) u20 20),Z7205,(R u65 Z441 65)⟩,⟨Z1368,(R Z4827 u8 8),Z1368,Z1368⟩,⟨(R u109 Z2319 109),(R Z5402 u20 20),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3033 124),Z6062,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z671,(R Z4192 u20 20),(R Z7629 u64 64),Z671⟩,⟨(R u93 Z1536 93),(R Z5081 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z5516,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u120 Z3305 120),Z6260,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z6548,(R u1 Z100 1)⟩,⟨Z1019,Z4467,Z1019,Z1019⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5212 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2687 49),Z5688,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z287,Z3795,Z6680,Z287⟩,⟨Z1200,(R Z4767 u8 8),Z1200,Z1200⟩,⟨Z2156,(R Z5320 u20 20),Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z5954,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z492,(R Z4007 u8 8),(R Z7319 u64 64),Z492⟩,⟨(R Z1409 u92 92),(R (R Z4849 u8 8) u36 36),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2336 45),Z5430,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6095,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4246,Z7835,(R u80 Z757 80)⟩,⟨(R u93 Z1590 93),Z5102,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z5540,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,(R Z6360 u92 92),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,(R Z6400 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4286 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5132,Z1712,Z1712⟩,⟨Z2574,Z5580,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3647,Z6588,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1095,(R Z4553 u36 36),Z1095,Z1095⟩,⟨Z1949,Z5238,Z1949,Z1949⟩,⟨(R u120 Z2771 120),Z5733,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3850,Z6918,(R (R Z325 u8 8) u39 39)⟩,⟨Z1310,(R (R Z4790 u8 8) u20 20),Z1310,Z1310⟩,⟨Z2199,(R Z5350 u20 20),Z2199,Z2199⟩,⟨Z2978,(R Z6003 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R Z536 u12 12),(R Z4047 u8 8),(R Z7523 u104 104),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),(R Z4887 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z5463,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3206,Z6156,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z6440,Z35⟩,⟨Z924,(R Z4330 u36 36),Z924,Z924⟩,⟨Z1759,(R Z5156 u36 36),Z1759,Z1759⟩,⟨(R u113 Z2612 113),(R Z5612 u36 36),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z186,Z3715,(R Z6624 u104 104),Z186⟩,⟨Z1141,Z4615,Z1141,Z1141⟩,⟨(R u103 Z2021 103),Z5262,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z5772 u36 36),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z380,Z3880,(R Z7087 u104 104),Z380⟩,⟨Z1353,(R Z4812 u8 8),Z1353,Z1353⟩,⟨Z2243,(R (R Z5376 u20 20) u36 36),Z2243,Z2243⟩,⟨Z3018,(R Z6028 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4155,(R Z7544 u104 104),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1507 29),Z5066,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z5494,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 Z3291 124),Z6216,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R Z6520 u92 92),(R u65 Z67 65)⟩,⟨Z968,Z4403,Z968,Z968⟩,⟨(R u103 Z1808 103),(R Z5195 u20 20),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2662 124),Z5657,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z256,Z3759,Z6658,Z256⟩,⟨Z1164,(R (R Z4752 u8 8) u20 20),Z1164,Z1164⟩,⟨(R u109 Z2116 109),Z5296,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2833 103),Z5841,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z459,(R Z3992 u8 8),Z7209,Z459⟩,⟨Z1380,(R Z4832 u8 8),Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R Z5410 u20 20),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,(R Z6070 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z696,Z4203,(R Z7725 u92 92),Z696⟩,⟨(R u29 Z1555 29),(R Z5087 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z5522 u36 36),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z6270,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,Z6556,(R u1 Z104 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4495,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 Z1880 45),Z5217,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),Z5696,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z291,Z3811,Z6684,Z291⟩,⟨Z1254,(R Z4771 u8 8),Z1254,Z1254⟩,⟨Z2170,(R Z5326 u20 20),Z2170,Z2170⟩,⟨(R u113 Z2927 113),Z5966,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4012 u8 8) u36 36),Z7491,(R u76 Z498 76)⟩,⟨Z1414,(R Z4854 u8 8),Z1414,Z1414⟩,⟨(R u109 Z2356 109),Z5436,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z6108,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u80 Z805 80),Z4251,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1594 93),Z5106,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),(R Z5545 u36 36),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,Z6368,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R Z6375 u108 108),(R u1 Z4 1)⟩,⟨(R u80 (R u76 Z810 76) 80),(R Z4258 u20 20),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u24 Z1617 24),Z5114,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2532 49),Z5553,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z125 65),Z3619,(R Z6567 u64 64),(R u65 Z125 65)⟩,⟨Z1042,Z4519,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5224,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2743,(R Z5710 u36 36),Z2743,Z2743⟩⟩,⟨⟨Z296,Z3821,(R Z6707 u64 64),Z296⟩,⟨(R u29 Z1267 29),(R Z4777 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2183 u108 108),(R Z5331 u20 20),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2942,(R Z5986 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z503,(R Z4024 u8 8),Z7497,Z503⟩,⟨(R u29 Z1472 29),(R (R Z4862 u8 8) u36 36),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2361 109),(R Z5444 u36 36),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6128 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3454,Z6416,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4295 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u36 36),Z5139,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2579 49),Z5593,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3668,(R Z6598 u64 64),(R u76 Z175 76)⟩,⟨Z1105,(R Z4568 u36 36),Z1105,Z1105⟩,⟨Z1969,Z5246,Z1969,Z1969⟩,⟨(R u120 Z2776 120),Z5742,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z334,Z3857,(R Z6952 u108 108),Z334⟩,⟨Z1322,(R (R Z4798 u8 8) u20 20),Z1322,Z1322⟩,⟨Z2212,(R Z5357 u20 20),Z2212,Z2212⟩,⟨(R u124 Z2986 124),Z6010,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4128 u20 20),(R Z7532 u108 108),(R u76 Z543 76)⟩,⟨(R u93 Z1496 93),(R Z4896 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R Z5471 u36 36),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3232 u64 64),Z6180,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R Z6448 u64 64),(R u1 Z40 1)⟩,⟨Z930,Z4341,Z930,Z930⟩,⟨Z1765,Z5173,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z5623,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3725,(R Z6634 u108 108),(R u1 Z201 1)⟩,⟨Z1146,Z4673,Z1146,Z1146⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5270 u36 36),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z5782 u36 36),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z406,Z3886,(R Z7099 u104 104),Z406⟩,⟨Z1358,(R Z4817 u8 8),Z1358,Z1358⟩,⟨(R u45 Z2312 45),(R Z5384 u20 20),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3024 u60 60),Z6046,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z618,Z4172,Z7555,Z618⟩,⟨(R u93 Z1528 93),(R Z5073 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),Z5508,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u124 Z3297 124),(R Z6232 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z87,Z3574,Z6534,Z87⟩,⟨Z980,Z4427,Z980,Z980⟩,⟨Z1848,(R Z5203 u20 20),Z1848,Z1848⟩,⟨(R u124 Z2668 124),(R Z5667 u36 36),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z276,Z3767,Z6667,Z276⟩,⟨Z1192,(R Z4757 u8 8),Z1192,Z1192⟩,⟨Z2136,Z5305,Z2136,Z2136⟩,⟨(R u120 (R Z2887 u104 104) 120),Z5856,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z478,(R Z3998 u8 8),(R Z7309 u92 92),Z478⟩,⟨Z1400,(R (R Z4839 u8 8) u36 36),Z1400,Z1400⟩,⟨Z2329,Z5420,Z2329,Z2329⟩,⟨Z3045,Z6080,Z3045,Z3045⟩⟩,⟨⟨Z724,(R Z4216 u36 36),Z7761,Z724⟩,⟨(R u29 Z1566 29),(R Z5092 u36 36),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z5530,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3324,Z6280,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3385,Z6382,(R u1 Z8 1)⟩,⟨(R u80 Z818 80),(R Z4270 u20 20),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5120,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z5567,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3635,(R Z6574 u108 108),(R u65 Z129 65)⟩,⟨Z1065,Z4535,Z1065,Z1065⟩,⟨Z1928,Z5229,Z1928,Z1928⟩,⟨(R Z2757 u56 56),(R Z5716 u36 36),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z300,Z3825,(R Z6798 u104 104),Z300⟩,⟨(R u93 Z1287 93),(R Z4783 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,(R Z5338 u20 20),Z2187,Z2187⟩,⟨Z2965,Z5992,Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4030 u8 8),(R Z7513 u92 92),Z512⟩,⟨(R u93 Z1484 93),(R Z4869 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),Z5453,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3176,Z6136,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3460,(R Z6424 u108 108),(R u65 Z27 65)⟩,⟨(R Z905 u20 20),(R Z4311 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1751,Z5146,Z1751,Z1751⟩,⟨(R u49 Z2589 49),Z5602,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z179,Z3691,(R Z6606 u104 104),Z179⟩,⟨Z1114,(R Z4584 u36 36),Z1114,Z1114⟩,⟨(R Z1974 u104 104),Z5252,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2780,(R Z5754 u36 36),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z341 103),Z3873,Z7029,(R u103 Z341 103)⟩,⟨Z1329,(R Z4802 u8 8),Z1329,Z1329⟩,⟨Z2235,(R Z5364 u20 20),Z2235,Z2235⟩,⟨Z2990,Z6018,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z547 76),Z4139,Z7537,(R u76 Z547 76)⟩,⟨Z1500,Z5058,Z1500,Z1500⟩,⟨(R u109 Z2424 109),Z5476,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3237,Z6196,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,(R (R Z6504 u92 92) u104 104),(R u1 Z44 1)⟩,⟨Z936,Z4369,Z936,Z936⟩,⟨(R Z1789 u36 36),Z5181,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z5641,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3732,(R Z6644 u108 108),(R u65 Z221 65)⟩,⟨(R u24 Z1151 24),Z4703,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R (R (R Z2053 u8 8) u36 36) u39 39) u56 56),(R Z5276 u36 36),(R (R (R (R Z2053 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2053 u8 8) u36 36) u39 39) u56 56)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z5801,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3984 u8 8),Z7174,(R u1 Z420 1)⟩,⟨Z1363,(R Z4824 u8 8),Z1363,Z1363⟩,⟨(R u109 Z2316 109),(R Z5397 u20 20),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3030 124),(R Z6058 u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4188,(R Z7598 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5077 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2500 49),Z5512,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u124 Z3302 124),(R Z6252 u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R Z6542 u108 108),(R u1 Z91 1)⟩,⟨Z986,Z4451,Z986,Z986⟩,⟨(R (R Z1866 u104 104) u108 108),Z5209,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 Z2673 120),Z5678,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z283,Z3774,Z6674,Z283⟩,⟨(R Z1197 u88 88),(R Z4762 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,(R Z5314 u20 20),Z2150,Z2150⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z5926 u108 108),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4003 u8 8),(R Z7313 u108 108),(R u76 Z488 76)⟩,⟨Z1406,(R Z4844 u8 8),Z1406,Z1406⟩,⟨(R u45 Z2333 45),Z5425,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3083 124),Z6088,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4231,(R (R Z7822 u64 64) u108 108),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),Z5097,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z5535,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,Z6350,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,Z6392,(R u1 Z13 1)⟩,⟨(R u80 (R u76 Z822 76) 80),(R (R Z4276 u20 20) u36 36),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5128 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z5575,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3642,Z6582,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1082 93),Z4550,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z5235,Z1937,Z1937⟩,⟨Z2768,Z5723,Z2768,Z2768⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3845,Z6887,(R (R Z322 u8 8) u39 39)⟩,⟨Z1304,(R (R Z4787 u8 8) u20 20),Z1304,Z1304⟩,⟨Z2193,(R Z5345 u20 20),Z2193,Z2193⟩,⟨(R u124 Z2973 124),(R Z5998 u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z530,(R Z4043 u8 8),(R Z7520 u92 92),Z530⟩,⟨(R u93 Z1488 93),(R Z4875 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z5458,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,Z6150,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,Z6432,(R u65 Z31 65)⟩,⟨Z921,Z4319,Z921,Z921⟩,⟨Z1755,(R Z5151 u36 36),Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R Z5608 u36 36),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z183,Z3707,(R Z6614 u104 104),Z183⟩,⟨Z1131,Z4602,Z1131,Z1131⟩,⟨(R u103 Z2016 103),(R Z5258 u36 36),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2805,(R Z5760 u36 36),Z2805,Z2805⟩⟩,⟨⟨(R u103 Z345 103),Z3877,(R Z7084 u92 92),(R u103 Z345 103)⟩,⟨Z1342,(R Z4807 u8 8),Z1342,Z1342⟩,⟨(R Z2239 u108 108),(R Z5371 u20 20),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3011,Z6024,Z3011,Z3011⟩⟩,⟨⟨Z556,Z4147,(R Z7541 u104 104),Z556⟩,⟨(R u29 Z1504 29),Z5062,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5489,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3260,Z6210,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R Z6512 u92 92),(R u65 Z64 65)⟩,⟨(R Z960 u20 20),(R Z4384 u36 36),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1798 103),Z5192,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z5653 u36 36),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z244,Z3741,(R (R Z6652 u64 64) u108 108),Z244⟩,⟨(R u24 Z1155 24),Z4731,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2107,Z5284,Z2107,Z2107⟩,⟨(R u103 Z2830 103),Z5810,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3988 u8 8) u20 20),Z7206,(R u65 Z446 65)⟩,⟨Z1369,(R (R Z4828 u8 8) u36 36),Z1369,Z1369⟩,⟨(R u109 Z2320 109),(R Z5403 u20 20),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3034 124),Z6064,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4195,(R (R Z7690 u92 92) u108 108),(R Z693 u16 16)⟩,⟨Z1552,(R Z5082 u20 20),Z1552,Z1552⟩,⟨(R u113 Z2506 113),Z5519,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z6262 u104 104),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,Z6550,(R u1 Z101 1)⟩,⟨Z1025,(R Z4474 u36 36),Z1025,Z1025⟩,⟨(R (R Z1870 u104 104) u108 108),Z5213,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2693 49),Z5691,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z288,Z3797,Z6681,Z288⟩,⟨(R u24 Z1203 24),(R (R Z4768 u8 8) u20 20),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2157,(R Z5321 u20 20),Z2157,Z2157⟩,⟨(R u49 Z2902 49),Z5956,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z495,(R Z4008 u8 8),(R Z7363 u108 108),Z495⟩,⟨(R Z1410 u92 92),(R Z4850 u8 8),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2337 45),Z5432,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6096,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4247,Z7844,(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),Z5103,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z5541,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,Z6362,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R Z6408 u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4288 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,Z5133,Z1729,Z1729⟩,⟨Z2575,Z5586,Z2575,Z2575⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3649,Z6592,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u24 Z1096 24),(R Z4555 u36 36),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1956,Z5240,Z1956,Z1956⟩,⟨(R u120 Z2772 120),Z5736,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z329,Z3852,Z6946,Z329⟩,⟨Z1311,(R (R Z4792 u8 8) u20 20),Z1311,Z1311⟩,⟨Z2205,(R Z5351 u20 20),Z2205,Z2205⟩,⟨Z2979,(R Z6004 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R Z537 u12 12),(R Z4048 u8 8),(R Z7524 u108 108),(R Z537 u12 12)⟩,⟨(R u93 Z1492 93),(R Z4888 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R Z5464 u36 36),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3207,(R Z6166 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,Z6442,(R u1 Z36 1)⟩,⟨Z925,(R Z4331 u36 36),Z925,Z925⟩,⟨Z1760,Z5158,Z1760,Z1760⟩,⟨(R u113 Z2613 113),(R Z5615 u36 36),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3716,(R (R Z6626 u64 64) u104 104),(R u76 Z187 76)⟩,⟨(R Z1142 u88 88),Z4619,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2022 103),Z5263,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2815 120),(R Z5773 u36 36),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u80 Z381 80),Z3881,(R Z7088 u108 108),(R u80 Z381 80)⟩,⟨(R Z1354 u92 92),(R Z4813 u8 8),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5377 u20 20) u36 36),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3020 u60 60),Z6030,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4163,(R (R Z7545 u64 64) u104 104),(R u76 Z593 76)⟩,⟨(R u29 Z1508 29),Z5067,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2491 49),Z5497,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u120 Z3292 120),Z6218,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R Z6524 u92 92),(R u65 Z68 65)⟩,⟨Z969,Z4413,Z969,Z969⟩,⟨(R u103 Z1809 103),(R Z5197 u20 20),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 Z2663 124),Z5658,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z264,Z3762,Z6660,Z264⟩,⟨Z1186,(R Z4753 u8 8),Z1186,Z1186⟩,⟨(R u109 Z2121 109),Z5297,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2867 120),Z5845,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z465,(R Z3994 u8 8),Z7213,Z465⟩,⟨Z1381,(R Z4833 u8 8),Z1381,Z1381⟩,⟨(R u109 Z2324 109),(R Z5411 u20 20),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,(R Z6072 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z708 80),Z4207,(R Z7734 u108 108),(R u80 Z708 80)⟩,⟨(R u29 Z1556 29),Z5088,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z5523,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z6272,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,Z6560,(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),Z4507,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1894 u39 39),Z5220,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2720 113),Z5700,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3813,(R Z6686 u64 64),Z292⟩,⟨(R u29 Z1255 29),(R Z4772 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,(R Z5327 u20 20),Z2171,Z2171⟩,⟨(R u113 Z2928 113),Z5974,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4015 u8 8),Z7492,(R u76 Z499 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4857 u8 8),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2357 109),Z5438,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,Z6113,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z806 80),Z4252,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1595 93),Z5108,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),(R Z5546 u36 36),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3353,(R Z6370 u104 104),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R Z6376 u108 108),(R u1 Z5 1)⟩,⟨(R u80 (R u76 Z814 76) 80),(R Z4262 u20 20),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5115,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z5554,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z126 65),Z3620,(R Z6568 u64 64),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z4525,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5225 u36 36),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2751,(R Z5711 u36 36),Z2751,Z2751⟩⟩,⟨⟨Z297,Z3822,(R Z6708 u64 64),Z297⟩,⟨Z1278,(R Z4778 u8 8),Z1278,Z1278⟩,⟨(R Z2184 u108 108),(R Z5333 u20 20),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,(R Z5988 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z504,(R Z4026 u8 8),Z7499,Z504⟩,⟨(R u29 Z1476 29),(R (R Z4863 u8 8) u36 36),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),Z5447,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6130,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3455,(R Z6418 u104 104),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4306 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u36 36),Z5141,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2586 49),(R Z5598 u36 36),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3671,(R Z6599 u64 64),(R u76 Z176 76)⟩,⟨(R u24 Z1107 24),(R Z4572 u36 36),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1971 u104 104),Z5247,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2777,Z5745,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z335 103),Z3861,Z6953,(R u103 Z335 103)⟩,⟨Z1323,(R Z4799 u8 8),Z1323,Z1323⟩,⟨Z2215,(R Z5358 u20 20),Z2215,Z2215⟩,⟨(R u124 Z2987 124),Z6012,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u76 Z544 76),Z4132,Z7533,(R u76 Z544 76)⟩,⟨(R u93 Z1497 93),(R Z4897 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R Z5472 u36 36),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3233 u64 64),Z6184,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R Z6494 u92 92),(R u1 Z41 1)⟩,⟨Z932,Z4351,Z932,Z932⟩,⟨(R (R Z1786 u36 36) u39 39),Z5176,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2628,Z5636,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3726,(R Z6636 u108 108),(R u1 Z206 1)⟩,⟨(R Z1147 u88 88),Z4675,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5271 u36 36),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 Z2820 120),(R Z5788 u36 36),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3979 u8 8),(R Z7106 u64 64),(R u1 Z408 1)⟩,⟨(R Z1359 u92 92),(R Z4819 u8 8),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2313 109),(R Z5385 u20 20),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3026 124),Z6048,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4183,(R Z7556 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),(R Z5074 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2497 49),Z5509,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u120 Z3298 120),Z6240,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z6536,Z88⟩,⟨Z983,(R Z4430 u36 36),Z983,Z983⟩,⟨Z1854,(R Z5206 u20 20),Z1854,Z1854⟩,⟨(R u124 Z2669 124),(R Z5670 u36 36),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z277,Z3769,Z6668,Z277⟩,⟨Z1193,(R (R Z4758 u8 8) u36 36),Z1193,Z1193⟩,⟨Z2139,Z5306,Z2139,Z2139⟩,⟨(R u120 (R Z2888 u88 88) 120),Z5862,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z481 u12 12),(R Z3999 u8 8),Z7310,(R Z481 u12 12)⟩,⟨Z1401,(R Z4840 u8 8),Z1401,Z1401⟩,⟨(R u45 Z2330 45),(R Z5421 u36 36),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,Z6082,Z3051,Z3051⟩⟩,⟨⟨(R Z745 u16 16),Z4218,(R (R Z7781 u64 64) u108 108),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),Z5093,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z5531,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,Z6284,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,Z6383,(R u1 Z9 1)⟩,⟨(R u80 Z819 80),(R (R Z4273 u20 20) u36 36),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5122,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z5570,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3637,(R Z6576 u108 108),(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),Z4545,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1931,Z5230,Z1931,Z1931⟩,⟨(R u120 Z2762 120),Z5718,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z314,Z3830,(R (R Z6831 u92 92) u104 104),Z314⟩,⟨(R u93 Z1292 93),(R (R Z4784 u8 8) u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u108 108),(R Z5339 u20 20),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2967 u60 60),Z5994,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z524,(R Z4031 u8 8),(R (R Z7514 u92 92) u104 104),Z524⟩,⟨(R u93 Z1485 93),(R Z4870 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2381,(R Z5454 u36 36),Z2381,Z2381⟩,⟨(R Z3179 u64 64),(R Z6138 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,Z6426,(R u65 Z28 65)⟩,⟨(R Z906 u20 20),(R Z4312 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1752,Z5147,Z1752,Z1752⟩,⟨(R u49 Z2590 49),Z5603,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z180,Z3692,(R Z6608 u104 104),Z180⟩,⟨Z1120,(R Z4587 u36 36),Z1120,Z1120⟩,⟨Z1975,Z5253,Z1975,Z1975⟩,⟨Z2785,(R Z5755 u36 36),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z342 103),Z3874,Z7039,(R u103 Z342 103)⟩,⟨Z1330,(R (R Z4803 u8 8) u36 36),Z1330,Z1330⟩,⟨(R Z2236 u108 108),(R Z5366 u20 20),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2991,Z6020,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z548 76),Z4143,(R Z7538 u64 64),(R u76 Z548 76)⟩,⟨(R u29 Z1501 29),Z5059,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z5479,Z2435,Z2435⟩,⟨Z3242,Z6200,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R (R Z6506 u92 92) u108 108),(R u1 Z45 1)⟩,⟨(R Z957 u20 20),Z4374,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1791 u39 39),Z5182,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z5645,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R Z6648 u108 108),(R u65 Z226 65)⟩,⟨(R u24 Z1152 24),Z4706,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R (R (R Z2055 u8 8) u36 36) u39 39) u56 56),Z5278,(R (R (R (R Z2055 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2055 u8 8) u36 36) u39 39) u56 56)⟩,⟨(R u103 Z2827 103),Z5802,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3985 u8 8) u20 20),Z7202,(R u65 Z434 65)⟩,⟨Z1364,(R Z4825 u8 8),Z1364,Z1364⟩,⟨(R u109 Z2317 109),(R Z5398 u20 20),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3031 124),(R Z6059 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4190 u20 20),(R Z7614 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5078 u20 20) u36 36),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2502 49),Z5514,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u124 Z3303 124),Z6255,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3586,(R Z6544 u108 108),(R u1 Z92 1)⟩,⟨Z988,Z4462,Z988,Z988⟩,⟨(R Z1867 u104 104),Z5210,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u124 Z2674 124),Z5679,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z285,Z3793,Z6676,Z285⟩,⟨(R Z1198 u88 88),(R Z4763 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,(R (R Z5317 u20 20) u36 36),Z2151,Z2151⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z5930,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4004 u8 8),Z7314,(R u76 Z489 76)⟩,⟨(R Z1407 u92 92),(R Z4847 u8 8),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2334 45),Z5426,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3089 124),Z6092,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4234,(R Z7825 u108 108),(R Z749 u16 16)⟩,⟨(R u93 Z1581 93),Z5100,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z5536,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3331,Z6352,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,Z6396,(R u1 Z14 1)⟩,⟨(R u80 Z827 80),(R Z4278 u20 20),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5129,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z5576,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3644,Z6584,(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u93 Z1083 93),Z4551,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z5236,Z1940,Z1940⟩,⟨Z2769,Z5724,Z2769,Z2769⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3848,Z6903,(R (R Z323 u8 8) u39 39)⟩,⟨Z1307,(R (R Z4788 u8 8) u20 20),Z1307,Z1307⟩,⟨Z2197,(R Z5346 u20 20),Z2197,Z2197⟩,⟨(R u124 Z2975 124),(R Z6000 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z531,(R Z4044 u8 8),(R (R Z7521 u64 64) u92 92),Z531⟩,⟨(R u93 Z1489 93),(R Z4883 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z5459,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3195,Z6152,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z6434,(R u65 Z32 65)⟩,⟨Z922,Z4325,Z922,Z922⟩,⟨Z1756,(R Z5152 u36 36),Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R Z5610 u36 36),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3708,(R Z6616 u104 104),(R u76 Z184 76)⟩,⟨Z1139,Z4603,Z1139,Z1139⟩,⟨(R u103 Z2019 103),Z5259,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z5768 u36 36),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z346 103),Z3878,Z7085,(R u103 Z346 103)⟩,⟨Z1350,(R Z4808 u8 8),Z1350,Z1350⟩,⟨(R Z2240 u108 108),(R (R Z5373 u20 20) u36 36),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3015,(R Z6026 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z557,(R Z4151 u36 36),(R Z7542 u104 104),Z557⟩,⟨(R u29 Z1505 29),(R Z5063 u36 36),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5492,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3261,Z6212,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R Z6514 u92 92),(R u65 Z65 65)⟩,⟨Z962,Z4388,Z962,Z962⟩,⟨Z1799,(R Z5193 u20 20),Z1799,Z1799⟩,⟨(R u120 Z2660 120),Z5654,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z247,Z3756,Z6654,Z247⟩,⟨(R u24 Z1158 24),Z4732,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2110 109),Z5292,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,Z5816,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),(R Z3990 u8 8),(R Z7207 u104 104),(R u65 Z447 65)⟩,⟨Z1370,(R Z4829 u8 8),Z1370,Z1370⟩,⟨(R u109 Z2321 109),(R Z5406 u20 20),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3035 124),Z6066,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4197,(R (R Z7698 u92 92) u108 108),(R Z694 u16 16)⟩,⟨Z1553,(R Z5083 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z5520,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z6264 u104 104),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,Z6552,(R u1 Z102 1)⟩,⟨Z1031,(R Z4476 u36 36),Z1031,Z1031⟩,⟨Z1871,Z5215,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z5692,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,Z3799,Z6682,Z289⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z4769 u8 8),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2159,(R Z5322 u20 20),Z2159,Z2159⟩,⟨(R u49 Z2907 49),Z5958,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4009 u8 8) u36 36),Z7390,(R u76 Z496 76)⟩,⟨(R Z1411 u92 92),(R Z4852 u8 8),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2338 45),(R Z5433 u36 36),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6098 u64 64),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z776,Z4248,Z7846,Z776⟩,⟨(R u93 Z1592 93),Z5104,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z5542 u36 36),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,Z6364,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z6410,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4290 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,Z5136,Z1730,Z1730⟩,⟨(R u49 Z2576 49),(R Z5588 u36 36),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3651,Z6595,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u24 Z1098 24),(R Z4556 u36 36),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1957,Z5241,Z1957,Z1957⟩,⟨(R u120 Z2773 120),Z5737,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u103 Z330 103),Z3854,(R Z6948 u92 92),(R u103 Z330 103)⟩,⟨Z1316,(R (R Z4793 u8 8) u20 20),Z1316,Z1316⟩,⟨Z2209,(R Z5352 u20 20),Z2209,Z2209⟩,⟨(R u124 Z2983 124),Z6006,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4123,Z7525,(R u76 Z539 76)⟩,⟨(R u93 Z1493 93),(R Z4889 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5466 u36 36),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3208,(R Z6168 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,Z6444,(R u1 Z37 1)⟩,⟨Z926,(R Z4332 u36 36),Z926,Z926⟩,⟨Z1761,Z5160,Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R Z5616 u36 36),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z190,Z3718,(R (R Z6628 u64 64) u104 104),Z190⟩,⟨(R Z1143 u88 88),Z4655,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2023 103),Z5266,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z5774 u36 36),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u80 Z384 80),Z3882,Z7089,(R u80 Z384 80)⟩,⟨(R Z1355 u92 92),(R Z4814 u8 8),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R Z5380 u20 20) u36 36),(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨(R Z3021 u60 60),Z6034,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4164,(R Z7546 u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1509 29),Z5068,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),Z5498,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3294,Z6224,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,(R Z6528 u92 92),(R u65 Z69 65)⟩,⟨Z970,Z4414,Z970,Z970⟩,⟨(R u103 Z1810 103),(R (R Z5198 u20 20) u36 36),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z5661,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z265,Z3763,Z6662,Z265⟩,⟨Z1187,(R Z4754 u8 8),Z1187,Z1187⟩,⟨(R u109 Z2122 109),Z5298,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2868 120),Z5846,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z466,(R Z3995 u8 8),(R Z7282 u64 64),Z466⟩,⟨Z1382,(R Z4836 u8 8),Z1382,Z1382⟩,⟨(R u109 Z2325 109),(R Z5417 u20 20),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,(R Z6074 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z712 80),Z4210,(R Z7740 u64 64),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),Z5089,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z5525,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z6274,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z6563,(R u65 Z116 65)⟩,⟨(R Z1039 u92 92),Z4511,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5221,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,Z5701,Z2731,Z2731⟩⟩,⟨⟨Z293,Z3816,(R Z6688 u64 64),Z293⟩,⟨(R u29 Z1260 29),(R Z4773 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2179,(R Z5328 u20 20),Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z5976,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4016 u8 8),(R Z7493 u104 104),(R u76 Z500 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z4858 u8 8),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2358 109),Z5441,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6114,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4254 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1604,Z5109,Z1604,Z1604⟩,⟨(R u49 Z2529 49),(R Z5549 u36 36),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3355,(R Z6371 u104 104),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z6378,(R u1 Z6 1)⟩,⟨(R u80 (R u76 Z815 76) 80),(R Z4264 u20 20),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5116,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2550 113),Z5557,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z127 65),Z3632,(R Z6570 u104 104),(R u65 Z127 65)⟩,⟨(R u29 Z1050 29),Z4527,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1924,Z5226,Z1924,Z1924⟩,⟨Z2752,(R Z5712 u36 36),Z2752,Z2752⟩⟩,⟨⟨Z298,Z3823,(R Z6711 u64 64),Z298⟩,⟨(R u93 Z1281 93),(R Z4779 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),(R Z5334 u20 20),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2952,Z5990,Z2952,Z2952⟩⟩,⟨⟨Z505,(R Z4027 u8 8),(R Z7500 u64 64),Z505⟩,⟨(R u29 Z1477 29),(R (R Z4866 u8 8) u36 36),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),Z5449,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6132,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3456,(R Z6420 u104 104),(R u65 Z25 65)⟩,⟨Z883,(R Z4308 u20 20),Z883,Z883⟩,⟨Z1749,Z5142,Z1749,Z1749⟩,⟨(R u49 Z2587 49),Z5599,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z177,Z3689,(R Z6600 u64 64),Z177⟩,⟨(R u24 Z1108 24),(R Z4581 u36 36),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1972 u104 104),Z5249,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2778,Z5746,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z336 103),Z3866,(R (R Z6991 u64 64) u92 92),(R u103 Z336 103)⟩,⟨Z1327,(R Z4800 u8 8),Z1327,Z1327⟩,⟨Z2229,(R Z5361 u20 20),Z2229,Z2229⟩,⟨(R u124 Z2988 124),Z6014,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4134,Z7534,(R u76 Z545 76)⟩,⟨(R u93 Z1498 93),(R Z4903 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5474,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3234 u64 64),(R Z6192 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R Z6496 u92 92),(R u1 Z42 1)⟩,⟨Z933,Z4364,Z933,Z933⟩,⟨(R (R Z1787 u36 36) u39 39),Z5177,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z5637,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3729,(R Z6638 u108 108),(R u1 Z207 1)⟩,⟨Z1148,Z4687,Z1148,Z1148⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5272 u36 36),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z5797,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3980 u8 8),Z7165,(R u1 Z414 1)⟩,⟨Z1360,(R Z4820 u8 8),Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R Z5388 u20 20),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3028 124),Z6050,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4184,Z7559,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5075 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),Z5510,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u120 Z3299 120),Z6242,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,(R Z6538 u104 104),(R u1 Z89 1)⟩,⟨Z984,(R Z4432 u36 36),Z984,Z984⟩,⟨Z1860,(R Z5207 u20 20),Z1860,Z1860⟩,⟨(R u124 (R u120 Z2671 120) 124),Z5673,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z281,Z3771,(R Z6671 u64 64),Z281⟩,⟨(R Z1195 u88 88),(R Z4759 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2140,Z5312,Z2140,Z2140⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z5868,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4000 u8 8),Z7311,(R Z483 u12 12)⟩,⟨Z1403,(R Z4842 u8 8),Z1403,Z1403⟩,⟨(R u45 Z2331 45),Z5422,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3079 124),Z6084,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4219,Z7789,(R Z746 u16 16)⟩,⟨(R u29 Z1568 29),Z5095,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R Z5532 u36 36),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,Z6288,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,Z6384,(R u1 Z11 1)⟩,⟨(R u80 (R u76 Z820 76) 80),(R (R Z4274 u20 20) u36 36),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5126,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z5571,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z139,Z3639,Z6578,Z139⟩,⟨(R u93 Z1076 93),Z4546,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1934,Z5233,Z1934,Z1934⟩,⟨(R u120 Z2763 120),Z5719,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z317,Z3842,(R Z6849 u108 108),Z317⟩,⟨(R u93 Z1293 93),(R (R Z4785 u8 8) u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R (R Z5342 u20 20) u36 36),Z2189,Z2189⟩,⟨(R Z2968 u60 60),Z5995,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z525,(R Z4032 u8 8),(R (R Z7515 u92 92) u108 108),Z525⟩,⟨(R u93 Z1486 93),(R Z4871 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z5455,Z2382,Z2382⟩,⟨(R Z3181 u64 64),Z6146,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,Z6428,(R u65 Z29 65)⟩,⟨(R Z907 u20 20),Z4314,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1753,(R Z5148 u36 36),Z1753,Z1753⟩,⟨(R u49 Z2591 49),Z5606,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3696,(R Z6610 u104 104),(R u76 Z181 76)⟩,⟨Z1127,(R Z4588 u36 36),Z1127,Z1127⟩,⟨(R Z1976 u104 104),Z5256,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2787,(R Z5756 u36 36),Z2787,Z2787⟩⟩,⟨⟨Z343,Z3875,Z7054,Z343⟩,⟨Z1332,(R Z4804 u8 8),Z1332,Z1332⟩,⟨(R Z2237 u108 108),(R Z5367 u20 20),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,Z6022,Z2997,Z2997⟩⟩,⟨⟨Z551,Z4144,(R (R Z7539 u104 104) u108 108),Z551⟩,⟨(R u29 Z1502 29),Z5060,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2440,Z5480,Z2440,Z2440⟩,⟨Z3258,(R Z6204 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R (R Z6508 u92 92) u108 108),(R u65 Z62 65)⟩,⟨(R Z958 u20 20),Z4377,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1796 103),Z5185,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z5646,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R (R Z6650 u64 64) u108 108),(R u65 Z232 65)⟩,⟨(R u24 Z1153 24),Z4707,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2083,Z5280,Z2083,Z2083⟩,⟨Z2828,Z5805,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3986 u8 8) u20 20),(R Z7204 u92 92),(R u65 Z440 65)⟩,⟨Z1366,(R Z4826 u8 8),Z1366,Z1366⟩,⟨(R u109 Z2318 109),(R Z5401 u20 20),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3032 124),(R Z6060 u92 92),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4191 u20 20),Z7625,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5079 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2504 49),Z5515,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R u120 Z3304 120),Z6256,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3587,Z6546,(R u1 Z99 1)⟩,⟨Z1018,Z4463,Z1018,Z1018⟩,⟨(R Z1868 u108 108),Z5211,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),Z5687,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3794,Z6678,Z286⟩,⟨(R Z1199 u88 88),(R Z4766 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,(R Z5318 u20 20),Z2152,Z2152⟩,⟨Z2893,(R Z5951 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z491,(R Z4006 u8 8),Z7318,Z491⟩,⟨(R Z1408 u92 92),(R Z4848 u8 8),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2335 45),Z5429,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6094,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4235,(R (R Z7826 u64 64) u108 108),(R u80 Z755 80)⟩,⟨(R u93 Z1583 93),Z5101,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z5537,Z2522,Z2522⟩,⟨Z3333,(R Z6358 u92 92),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,(R Z6398 u64 64),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4280 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5131,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z5579,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3645,Z6586,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1091,Z4552,Z1091,Z1091⟩,⟨Z1943,(R Z5237 u36 36),Z1943,Z1943⟩,⟨Z2770,Z5732,Z2770,Z2770⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3849,(R Z6916 u64 64),(R (R Z324 u8 8) u39 39)⟩,⟨Z1309,(R (R (R Z4789 u8 8) u20 20) u36 36),Z1309,Z1309⟩,⟨Z2198,(R Z5347 u20 20),Z2198,Z2198⟩,⟨(R u124 Z2976 124),(R Z6002 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4046 u8 8),Z7522,(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),(R Z4884 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z5462,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3205,Z6154,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z6436,(R u65 Z34 65)⟩,⟨Z923,Z4328,Z923,Z923⟩,⟨Z1757,(R Z5155 u36 36),Z1757,Z1757⟩,⟨(R u113 Z2605 113),(R Z5611 u36 36),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3710,(R Z6620 u104 104),(R u76 Z185 76)⟩,⟨Z1140,Z4604,Z1140,Z1140⟩,⟨(R u103 Z2020 103),Z5261,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z5769 u36 36),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z347,Z3879,Z7086,Z347⟩,⟨Z1351,(R Z4811 u8 8),Z1351,Z1351⟩,⟨Z2241,(R (R Z5375 u20 20) u36 36),Z2241,Z2241⟩,⟨Z3016,(R Z6027 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z564,(R Z4152 u36 36),(R Z7543 u104 104),Z564⟩,⟨(R u29 Z1506 29),Z5064,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5493,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3263,Z6214,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R Z6516 u92 92),(R u65 Z66 65)⟩,⟨Z967,Z4402,Z967,Z967⟩,⟨Z1800,(R Z5194 u20 20),Z1800,Z1800⟩,⟨(R u120 Z2661 120),Z5656,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z255,Z3758,Z6656,Z255⟩,⟨Z1161,(R Z4751 u8 8),Z1161,Z1161⟩,⟨(R u109 Z2115 109),Z5293,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2832 103),Z5838,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z455,(R Z3991 u8 8),(R Z7208 u108 108),Z455⟩,⟨Z1376,(R Z4831 u8 8),Z1376,Z1376⟩,⟨(R u109 Z2322 109),(R Z5407 u20 20),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z6068,Z3037,Z3037⟩⟩,⟨⟨(R Z695 u16 16),Z4200,(R (R (R Z7717 u64 64) u92 92) u108 108),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5086 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z5521,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R Z6268 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,Z6554,(R u1 Z103 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4487,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u45 Z1879 45),Z5216,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),Z5693,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z290,Z3800,Z6683,Z290⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z4770 u8 8),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z2161,(R Z5325 u20 20),Z2161,Z2161⟩,⟨(R u113 Z2921 113),Z5962,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4011 u8 8) u36 36),(R Z7490 u92 92),(R u76 Z497 76)⟩,⟨Z1412,(R Z4853 u8 8),Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z5434,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6099 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4250,(R Z7848 u64 64),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5105 u36 36),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R Z5544 u36 36),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,Z6366,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z6412,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4292 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1733 u36 36),Z5137,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2577 49),Z5591,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3661,Z6596,(R u76 Z172 76)⟩,⟨(R u24 Z1099 24),(R Z4564 u36 36),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1967,Z5242,Z1967,Z1967⟩,⟨(R u120 Z2774 120),Z5738,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z332,Z3855,Z6950,Z332⟩,⟨Z1317,(R (R Z4794 u8 8) u20 20),Z1317,Z1317⟩,⟨Z2210,(R (R Z5353 u20 20) u36 36),Z2210,Z2210⟩,⟨(R u124 Z2984 124),Z6007,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4124,Z7529,(R u76 Z541 76)⟩,⟨(R u93 Z1494 93),(R Z4892 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R Z5467 u36 36),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3209,Z6172,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z6446 u64 64),(R u1 Z38 1)⟩,⟨Z927,Z4334,Z927,Z927⟩,⟨Z1762,Z5163,Z1762,Z1762⟩,⟨(R u113 Z2615 113),Z5618,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z194,Z3719,(R Z6630 u108 108),Z194⟩,⟨(R Z1144 u88 88),Z4667,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5267,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u120 Z2817 120),(R Z5777 u36 36),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u80 Z390 80),Z3883,Z7091,(R u80 Z390 80)⟩,⟨(R Z1356 u92 92),(R Z4815 u8 8),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R Z5381 u20 20) u36 36),(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨(R Z3022 u60 60),Z6036,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4167,(R Z7550 u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1510 29),Z5071,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2493 49),Z5501,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6228,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R (R Z6531 u64 64) u92 92),(R u65 Z70 65)⟩,⟨Z971,Z4420,Z971,Z971⟩,⟨Z1815,(R Z5201 u20 20),Z1815,Z1815⟩,⟨(R u120 Z2666 120),Z5662,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z267,Z3764,Z6664,Z267⟩,⟨Z1190,(R Z4755 u8 8),Z1190,Z1190⟩,⟨(R u109 Z2128 109),Z5301,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2871 120),Z5852,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z476,(R Z3996 u8 8),Z7285,Z476⟩,⟨Z1383,(R Z4837 u8 8),Z1383,Z1383⟩,⟨(R u109 Z2326 109),Z5418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,(R Z6076 u108 108),Z3043,Z3043⟩⟩,⟨⟨Z714,Z4211,(R (R Z7741 u104 104) u108 108),Z714⟩,⟨(R u29 Z1564 29),Z5090,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z5526,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,Z6276,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z6564,(R u65 Z117 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4515 u36 36),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1905 109),Z5222,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z5707,Z2734,Z2734⟩⟩,⟨⟨Z294,Z3818,Z6694,Z294⟩,⟨(R u29 Z1261 29),(R (R Z4774 u8 8) u36 36),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2180,(R Z5329 u20 20),Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z5978,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4021 u8 8),(R Z7494 u108 108),(R u76 Z501 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z4859 u8 8) u36 36),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2359 109),Z5442,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6115,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4255 u20 20),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1606,Z5110,Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z5550 u36 36),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z6372 u104 104),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41693 ok41693)
