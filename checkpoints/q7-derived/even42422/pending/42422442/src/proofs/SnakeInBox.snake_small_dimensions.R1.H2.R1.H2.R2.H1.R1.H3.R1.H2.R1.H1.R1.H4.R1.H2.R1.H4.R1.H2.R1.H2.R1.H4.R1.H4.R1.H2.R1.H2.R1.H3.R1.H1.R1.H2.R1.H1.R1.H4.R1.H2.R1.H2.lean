import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s33563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (node (lf 11611234445) (lf 1135002774548742190) (lf 11611234445) (lf 11611234445)) (node (lf 13758980235) (lf 8264952078723155656732) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 972891877848842248) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 40133315338247) (lf 3359063) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716973740181) (lf 1117009268907638868) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158293) (lf 9371909855430677545006) (lf 64327135158293) (lf 64327135158293)) (node (lf 1957999) (lf 8781397854696597929998) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1126004373065187498) (lf 954868679756480528) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 123709622493385) (lf 1130484879457419272) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664576181) (lf 129753513033766) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351843) (lf 16107462768) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 136351522422836) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305041) (lf 891820483057057819) (lf 15101305041) (lf 15101305041)) (lf 2056435))) (node (node (node (lf 1204363) (lf 3359023) (lf 1204363) (lf 1204363)) (node (lf 61027123585063) (lf 918834384642531382) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724082829) (lf 9150593952646429409308) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 936830095748923404) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3440993) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 1117024657037197379) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771093) (lf 9150485879449511854132) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 1071971070053826574) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626117) (lf 112155286855696) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 1144052852273938448) (lf 12685058205) (lf 12685058205)) (node (lf 778267) (lf 1130494775330652172) (lf 778267) (lf 778267)) (node (lf 9298262528114529304756) (lf 127555697705016) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229502117) (lf 783715955829489692) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 117660629778496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 118761215451224) (lf 1892547) (lf 1892547)) (lf 14093884496544365527102))) (node (node (node (lf 4630814725) (lf 3522875) (lf 4630814725) (lf 4630814725)) (node (lf 1433773) (lf 1080969471201927232) (lf 1433773) (lf 1433773)) (node (lf 8707854107422429315212) (lf 7896125292435443646508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 8560181039900245147660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017453136398098442) (lf 3285391) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1405189058262908980) (lf 14362001424) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12617996332616565440534) (lf 9150485886046581620800) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16175177961) (lf 134150351650836) (lf 16175177961) (lf 16175177961))) (node (node (lf 12282159239) (lf 11544059948) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 98967589650476) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 1130531059751780372) (lf 6241820749) (lf 6241820749)) (node (lf 17114521783) (lf 1044949476047650886) (lf 17114521783) (lf 17114521783))) (node (node (lf 1908903) (lf 1134992876326379548) (lf 1908903) (lf 1908903)) (node (lf 57730333745221) (lf 123158993305676) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 1130537662727225452) (lf 7315693605) (lf 7315693605)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 1008918479804039244) (lf 16308936883) (lf 16308936883)) (node (lf 131956429430984) (lf 8264961095818015064110) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104396091621) (lf 7231799294908138962958) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961448974183116652550) (lf 3424633) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 516147) (lf 810743593928343568) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 9372026963314640552008) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415253) (lf 118757322850326) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14832345237) (lf 13422362659) (lf 14832345237) (lf 14832345237)) (node (lf 1597507) (lf 112161863598126) (lf 1597507) (lf 1597507)) (node (lf 9298167940976408625308) (lf 1130522264866586662) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 13872496542763149099064) (lf 9003056061838852423768) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11745468587) (lf 1008913530458210348) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 131956428636256) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 6124994647185017716744) (lf 7449944167) (lf 7449944167)) (lf 3490065)))) (node (node (node (node (lf 548871) (lf 3326245) (lf 548871) (lf 548871)) (node (lf 130303739125901) (lf 900818892459933748) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710789) (lf 9150449837458353291292) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040712) (lf 118756383326216) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9740205138888510980100) (lf 3490135) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702322573461) (lf 1144030862041055299) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995510293) (lf 9150666020136072118318) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523751535) (lf 936849887092736014) (lf 8523751535) (lf 8523751535))) (node (node (lf 29139004465171) (lf 548880) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575901) (lf 1080973869248479248) (lf 4362575901) (lf 4362575901)) (node (lf 1008925627905638600) (lf 1130511267736879112) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104933028021) (lf 107764488110136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1351717) (lf 16643981379) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 109963377180726) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 1130531062973005892) (lf 942181) (lf 942181)) (lf 14020088513050675216444))) (node (node (node (lf 1597587) (lf 3522863) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852366) (lf 1080963977066709046) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510062301381) (lf 7379481350381815316524) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712081641) (lf 90169349013516) (lf 16712081641) (lf 16712081641))) (node (node (lf 909820592747806859) (lf 3539297) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11437260579666835947542) (lf 1135043456478969976) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 9003002018649834406084) (lf 9371954894725486215220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788341934) (lf 129751902421006) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 810733704834072708) (lf 123156241842192) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091037) (lf 100066027552796) (lf 16980091037) (lf 16980091037)) (node (lf 1810643) (lf 16845471756) (lf 1810643) (lf 1810643)) (node (lf 16712097975) (lf 936857587298123844) (lf 16712097975) (lf 16712097975))) (node (node (lf 10847144907794593103878) (lf 900827138327379996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575462789314) (lf 138551351017536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 1704059) (lf 1925283) (lf 1925283)) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 1974447) (lf 1144019869408149568) (lf 1974447) (lf 1974447)) (node (lf 1504262754990112838) (lf 8855446056262632734764) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 68727060930637) (lf 1062963870664851468) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 136901614297269) (lf 16912449552) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564384967) (lf 9150539929242110165056) (lf 14564384967) (lf 14564384967)) (node (lf 7852679251) (lf 7305658333195195957270) (lf 7852679251) (lf 7852679251))) (node (node (lf 963870385950048390) (lf 11677491246) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 112161729380396) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 1130504671606538262) (lf 6241755165) (lf 6241755165)) (node (lf 1144050661036048566) (lf 127556637229126) (lf 1144050661036048566) (lf 1144050661036048566))) (node (node (lf 1351817) (lf 1144021518205829148) (lf 1351817) (lf 1351817)) (node (lf 114912455614661) (lf 139651667968076) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 15972917358) (lf 15906709733) (lf 15906709733)) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 1117004865827602499) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718215763) (lf 7896071250339426730030) (lf 7718215763) (lf 7718215763)) (node (lf 139104396091565) (lf 8559964868217642598414) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9346855575561) (lf 3375485) (lf 9346855575561) (lf 9346855575561)) (node (lf 417835) (lf 1135002771930857488) (lf 417835) (lf 417835)) (node (lf 66526963769429) (lf 9298113888429124780108) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306044981) (lf 107763145932836) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1237135) (lf 13691543628) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 131953073193006) (lf 680003) (lf 680003)) (node (lf 778327) (lf 1130537658029604902) (lf 778327) (lf 778327)) (node (lf 16712016089) (lf 134154915053656) (lf 16712016089) (lf 16712016089))) (node (node (lf 15772016811) (lf 1144008874291871788) (lf 15772016811) (lf 15772016811)) (node (lf 128107668971721) (lf 136355548954736) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 7969732104954111623176) (lf 7449927719) (lf 7449927719)) (lf 3195157)))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 12684992653) (lf 954870335466537012) (lf 12684992653) (lf 12684992653)) (node (lf 59928551661581) (lf 7896125283639350624284) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 134149546344456) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13490004103) (lf 3391835) (lf 13490004103) (lf 13490004103)) (node (lf 134702322458773) (lf 1135024764781297750) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 7379562419573154644020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449927727) (lf 107761669537806) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801187861) (lf 107212852920336) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 1080980466318344208) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454554312) (lf 1130531058946473992) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664461525) (lf 972891881070067768) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274414894044026257412) (lf 16913031292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 123157516910646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 13154345028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1139548161054703804))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 16040452267) (lf 918839882200670272) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323533) (lf 8264961094718503436332) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 7969822179145682452492) (lf 1925227) (lf 1925227))) (node (node (lf 24740152582149) (lf 3342691) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282388631) (lf 11543085072) (lf 12282388631) (lf 12282388631)) (node (lf 9003002017000365523092) (lf 9150485880549023481910) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 202317723713644) (lf 936849887495389204) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 954862087519248516) (lf 138549404860432) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592303) (lf 116558702215196) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 1130512367651176462) (lf 2056403) (lf 2056403)) (node (lf 16711999703) (lf 13960249412) (lf 16711999703) (lf 16711999703))) (node (node (lf 12282290311) (lf 954870333855924252) (lf 12282290311) (lf 12282290311)) (node (lf 1035945575395639430) (lf 117661166649416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1130537661385048152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 16174817453) (lf 1144024269602144328) (lf 16174817453) (lf 16174817453)) (node (lf 1504262754990080014) (lf 9150666019036560490540) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 110016382146554406048989228) (lf 127552744914956) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 774704907278172292) (lf 3506547) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16711622837) (lf 1116978477548142608) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 9371954901322555981888) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 8707610882799672016918) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 12080144436) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 131952938975276) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980386013) (lf 1130531059885998102) (lf 16980386013) (lf 16980386013)) (node (lf 2039929) (lf 1044953874765250648) (lf 2039929) (lf 2039929))) (node (node (lf 1908921) (lf 878307491996762156) (lf 1908921) (lf 1908921)) (node (lf 119311039013063) (lf 136353669906516) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443613413) (lf 7231754255613330292744) (lf 16443613413) (lf 16443613413)) (lf 3178765))) (node (node (node (lf 10134610055) (lf 3440975) (lf 10134610055) (lf 10134610055)) (node (lf 29140480991253) (lf 1144026466477916236) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 7822320302841473335342) (lf 14295916691) (lf 14295916691)) (node (lf 130307497500845) (lf 7305649321597894688782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 149534722326536) (lf 3473789) (lf 149534722326536) (lf 149534722326536)) (node (lf 1548459) (lf 954862082686615568) (lf 1548459) (lf 1548459)) (node (lf 12691900403601495457864) (lf 8855446078252865290324) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68727329169461) (lf 129753378816036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1581213) (lf 14227767363) (lf 1581213) (lf 1581213)) (node (lf 1728707) (lf 100067638165556) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 138002669436984) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 136905641107641)) (node (node (lf 59926403964965) (lf 900815593925050414) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 139654620758136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 91268592222216) (lf 15638257863) (lf 15638257863)) (lf 3277079)))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 1116991674574110772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 8265096193911231774748) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638257865) (lf 6124985642184786214924) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 3539291) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 1080987068958376032) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 9298023803242437673012) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735783) (lf 8707754993589701623822) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840616371454885892) (lf 95668450738192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953559221) (lf 1117024657037197328) (lf 12953559221) (lf 12953559221)) (node (lf 1007709) (lf 9127813128) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513108) (lf 1098992670636671032) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12148056197) (lf 17047249022) (lf 12148056197) (lf 12148056197)) (node (lf 5839069255) (lf 139650191573046) (lf 5839069255) (lf 5839069255)) (node (lf 1876163) (lf 1130533262130511942) (lf 1876163) (lf 1876163)) (lf 2089087))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 16040452239) (lf 963875879145463872) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132676) (lf 8265006130714777223212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 7969876222341210996748) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143932933) (lf 3309929) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737953558581) (lf 12885426192) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 8855446061760190873654) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107217) (lf 936857584076898324) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10256777044238822162438) (lf 139646432993296) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 136349911810076) (lf 8523341871) (lf 8523341871)) (node (lf 6510321749) (lf 1130504671472320532) (lf 6510321749) (lf 6510321749)) (node (lf 17114751159) (lf 129755526299716) (lf 17114751159) (lf 17114751159))) (node (node (lf 8486322024707295297670) (lf 1080949679992627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 138551887888456) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 1130534363923857512) (lf 7047258181) (lf 7047258181)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 963882476215304259) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 7379508373079091216430) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057873069) (lf 7305577264003856629774) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828892453707908) (lf 3342709) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 499763) (lf 1008900880973791248) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 9372081002112122585152) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 101165136543766) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606860) (lf 12885426211) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223011896) (lf 98967723868206) (lf 175926223011896) (lf 175926223011896)) (node (lf 14832803997) (lf 1130504672680280102) (lf 14832803997) (lf 14832803997)) (node (lf 66527500640313) (lf 15570960488) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1400875) (lf 954857689941966892) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 131955757547606) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547813) (lf 76974940848136) (lf 16443547813) (lf 16443547813)) (lf 3162383))) (node (node (node (lf 13355901063) (lf 3342675) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 1008922877850550356) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 8265060175009817395246) (lf 1744981) (lf 1744981)) (node (lf 8855504637150434525356) (lf 936839991487938574) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 954863182198259728) (lf 2056383) (lf 2056383)) (node (lf 136903762043093) (lf 9150666047623862812768) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104933028083) (lf 936857585284857894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 303139) (lf 14362001475) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 116560312827956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818520) (lf 1130534360702631992) (lf 193520556818520) (lf 193520556818520)) (lf 1040507)) (node (node (lf 11068532857727317475340) (lf 1008901984982138926) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663051) (lf 9371720694350722990108) (lf 1663051) (lf 1663051)) (node (lf 1892551) (lf 936856483759947784) (lf 1892551) (lf 1892551)) (lf 3473693))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 15906218155) (lf 1135014320159031342) (lf 15906218155) (lf 15906218155)) (node (lf 15772246155) (lf 9371756723147742019612) (lf 15772246155) (lf 15772246155)) (node (lf 66528037642341) (lf 1044949471886901256) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 40133315338245) (lf 3408215) (lf 40133315338245) (lf 40133315338245)) (node (lf 134702591025331) (lf 1135023665269669972) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 8855446057362144362542) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856929839) (lf 9002758783581515202574) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161436819) (lf 3539327) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 1116998268757737488) (lf 1548349) (lf 1548349)) (node (lf 136904298930389) (lf 1130485978969063432) (lf 136904298930389) (lf 136904298930389)) (node (lf 134706483601589) (lf 130853024677926) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1368227) (lf 16107044931) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 138550545711156) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272273) (lf 1130512371275055172) (lf 15101272273) (lf 15101272273)) (lf 2056427))) (node (node (node (lf 1335435) (lf 3408175) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 954863182198366262) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 9298167905236374257692) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016101) (lf 7969660049559096819724) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930791) (lf 1117024662070427760) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206597) (lf 8265060178308352278580) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262788374758) (lf 13959806990) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117108525670533) (lf 112163272884240) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091061) (lf 94568469331996) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 1130504670935449612) (lf 680011) (lf 680011)) (node (lf 9298276040562678857908) (lf 129754720993336) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8412526040113556504708) (lf 878297595318222876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 123158187999296) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 138004682899566) (lf 1892515) (lf 1892515)) (lf 14093884496544365527102))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 12953444525) (lf 1116998271643877440) (lf 12953444525) (lf 12953444525)) (node (lf 8707854109071898083468) (lf 8265060173910305767468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 108861046964236) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136196747268) (lf 3375473) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1405189058732695606) (lf 15033171984) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 119311441748167) (lf 7896125303430559924288) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175177937) (lf 6125057705276382412822) (lf 16175177937) (lf 16175177937))) (node (node (lf 14429642887) (lf 11543273516) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 100067101294636) (lf 1564855) (lf 1564855)) (node (lf 8389369941) (lf 1130534358286712852) (lf 8389369941) (lf 8389369941)) (node (lf 15503909047) (lf 13960265798) (lf 15503909047) (lf 15503909047))) (node (node (lf 12416508041) (lf 1135014318951071772) (lf 12416508041) (lf 12416508041)) (node (lf 48933166948361) (lf 131955086458956) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 16846258284) (lf 7852564549) (lf 7852564549)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3293511) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 1080976071694614604) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898653896) (lf 8855256906177794457646) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057823949) (lf 7305586271203111387150) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 516139) (lf 819750793317302288) (lf 516139) (lf 516139)) (node (lf 66526963769431) (lf 9298276015816687157320) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329415221) (lf 127553416003606) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12684861581) (lf 13423108168) (lf 12684861581) (lf 12684861581)) (node (lf 565315) (lf 116559910174766) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 1130531060959739942) (lf 6510338135) (lf 6510338135)) (node (lf 16712114409) (lf 127557845188696) (lf 16712114409) (lf 16712114409))) (node (node (lf 11611234443) (lf 1080971124496269356) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 136354475212896) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 7305586267904576503816) (lf 7047274567) (lf 7047274567)) (lf 3522833)))) (node (node (node (node (lf 155659) (lf 3162407) (lf 155659) (lf 155659)) (node (lf 12684992677) (lf 918833285130903604) (lf 12684992677) (lf 12684992677)) (node (lf 42336231399437) (lf 9298023790048298139676) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004680) (lf 127552476479496) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1188989884648439812) (lf 3211609) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103916265447573) (lf 1008923970718318659) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 9298276001523035996206) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574767) (lf 7969822180245194080270) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190509587) (lf 1597456) (lf 46731190509587) (lf 46731190509587)) (node (lf 8389140541) (lf 1117002666804314128) (lf 8389140541) (lf 8389140541)) (node (lf 1117015867454570708) (lf 1130512367248523272) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641205973) (lf 936857586492817464) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773132750418740527108) (lf 16644595832) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 112162400469046) (lf 125907840311429) (lf 125907840311429)) (node (lf 827427) (lf 1130533261996294212) (lf 827427) (lf 827427)) (lf 14020088513050138345532))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 1144014371850010678) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323589) (lf 8264925065921484406828) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145161) (lf 6789149493632830849036) (lf 16175145161) (lf 16175145161))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 12416639155) (lf 1144052854756982908) (lf 12416639155) (lf 12416639155)) (node (lf 8117540287063797563540) (lf 9298239976024551850036) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144045712696983726) (lf 130851414065166) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954848892909928580) (lf 123158389325840) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9298023808193998979228) (lf 105563585773596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810635) (lf 1130484879860072462) (lf 1810635) (lf 1810635)) (node (lf 17114800359) (lf 108864805060676) (lf 17114800359) (lf 17114800359))) (node (node (lf 10847144912192639614982) (lf 918823944650850332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 963880284776317062) (lf 139650862661696) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 2056400) (lf 1990851) (lf 1990851)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 16174817455) (lf 918844286085726280) (lf 16174817455) (lf 16174817455)) (node (lf 1504253957554880526) (lf 9150593961442522431532) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 68727060930605) (lf 13959790604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093893) (lf 3506545) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953526455) (lf 17046683664) (lf 12953526455) (lf 12953526455)) (node (lf 119311441649815) (lf 9298113881832055013440) (lf 119311441649815) (lf 119311441649815)) (node (lf 13651140117478999998514) (lf 936839992024809494) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 237595) (lf 13087653934) (lf 237595) (lf 237595)) (node (lf 2089151) (lf 116559775957036) (lf 2089151) (lf 2089151)) (node (lf 8389369885) (lf 1130511268676403222) (lf 8389369885) (lf 8389369885)) (node (lf 1117025763931635894) (lf 129755660517446) (lf 1117025763931635894) (lf 1117025763931635894))) (node (node (lf 1908901) (lf 783720904101576748) (lf 1908901) (lf 1908901)) (node (lf 119310502125765) (lf 117661971955796) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 16846274670) (lf 16443580645) (lf 16443580645)) (lf 3260681))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 1117004870861127756) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 9150449847353957941294) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057627309) (lf 8781325797102559870990) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1224988445433233416) (lf 3391869) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 94905178124558540946620442) (lf 819754091852234768) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66526426865737) (lf 8855446073854818779212) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528305913909) (lf 108862657576996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1564823) (lf 13690830915) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 136351119769646) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 16845684774) (lf 8523604055) (lf 8523604055)) (node (lf 16712016057) (lf 129757942218856) (lf 16712016057) (lf 16712016057))) (node (node (lf 8633859947400709554314) (lf 810743601377476654) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 138554572243056) (lf 119311039013001) (lf 119311039013001)) (node (lf 6912794663) (lf 9002749773083725561864) (lf 6912794663) (lf 6912794663)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (node (lf 15906218125) (lf 963869282075697204) (lf 15906218125) (lf 15906218125)) (node (lf 12249124504285601153092) (lf 8265060165114212745244) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132506789404873) (lf 6789041407241773760524) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13490004101) (lf 3440987) (lf 13490004101) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 1135024762163740739) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 7527136372163099492404) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735087) (lf 936857583674245134) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836931262867980292) (lf 94568939094032) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094009373) (lf 1117009263874179088) (lf 4094009373) (lf 4094009373)) (node (lf 778333) (lf 1130533257969762312) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 1044949475108126776) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12148121765) (lf 17046683683) (lf 12148121765) (lf 12148121765)) (node (lf 8412670170696942895236) (lf 131953610063926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 16845930564) (lf 1892581) (lf 1892581)) (lf 1139548161054572732))) (node (node (node (lf 2483101701) (lf 3178809) (lf 2483101701) (lf 2483101701)) (node (lf 12819226791) (lf 918841539252813888) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 9297978762848117375020) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282290327) (lf 11677319184) (lf 12282290327) (lf 12282290327)) (node (lf 9003002018649834291348) (lf 9298059833138968330294) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 202317723713640) (lf 101165002326036) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1237015) (lf 138546787147792) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 117658213859356) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 138002669092878) (lf 2056395) (lf 2056395)) (node (lf 16711999671) (lf 9002983993249698086980) (lf 16711999671) (lf 16711999671))) (node (node (lf 15503646887) (lf 1008895937198424092) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 14496235547) (lf 1876069) (lf 1876069)) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 1974465) (lf 954875282128011340) (lf 1974465) (lf 1974465)) (node (lf 123709085556937) (lf 9372062976718496792620) (lf 123709085556937) (lf 123709085556937)) (node (lf 110016824868412175078228012) (lf 129751768203276) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918820095354028164) (lf 3195253) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16711688377) (lf 1144000075715018768) (lf 16711688377) (lf 16711688377)) (node (lf 14430134423) (lf 9298239982621621616704) (lf 14430134423) (lf 14430134423)) (node (lf 1990867) (lf 8781397859094644441110) (lf 1990867) (lf 1990867))) (node (node (lf 10478020865789331144716) (lf 13087703092) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187619047702584) (lf 136350985551916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101304989) (lf 1130537656955863062) (lf 15101304989) (lf 15101304989)) (node (lf 66528306077785) (lf 1098997070293794904) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1908873) (lf 918828892922937388) (lf 1908873) (lf 1908873)) (node (lf 128107132035271) (lf 138552693194836) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 7305541231908302716936) (lf 15906676933) (lf 15906676933)) (lf 3195149))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 1144026463994478659) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 8855337970971087274030) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 6789149494732342476814) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 1116991671687872528) (lf 2056381) (lf 2056381)) (node (lf 12691900407449987498056) (lf 9150666041026793046100) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 112434676557187077582258228) (lf 130852890460196) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1843357) (lf 14228676692) (lf 1843357) (lf 1843357)) (node (lf 1613893) (lf 105565196386356) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 1130522266074546232) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1121530463204868280)) (node (node (lf 59926403915789) (lf 918829992434565166) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 139654889193596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1958119) (lf 936849886690082824) (lf 1958119) (lf 1958119)) (lf 3375389)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1135006073083625524) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601103884) (lf 9298113862040845713436) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 136905372803301) (lf 6789068428839538032652) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885787659) (lf 3318163) (lf 2885787659) (lf 2885787659)) (node (lf 9002857884217955877012) (lf 1135030262339436640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237781) (lf 9371810779537410097204) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192058031) (lf 8781541969884674048014) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 107214463729680) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559213) (lf 1135039055815114768) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 16845438984) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 13960151096) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15369412773) (lf 774708756574732316) (lf 15369412773) (lf 15369412773)) (node (lf 6912925767) (lf 109964048269376) (lf 6912925767) (lf 6912925767)) (node (lf 1876131) (lf 13288562758) (lf 1876131) (lf 1876131)) (lf 1720444884832075870))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 1008911880586788928) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 9298023798844391161900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 8560172032700990390284) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524279136309) (lf 13422362640) (lf 66524279136309) (lf 66524279136309)) (node (lf 12617996333166656897094) (lf 9371954895824997842998) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 16175194349) (lf 108861583835156) (lf 16175194349) (lf 16175194349))) (node (node (lf 1252047979033059334) (lf 10940022812) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12953575607) (lf 138548935098396) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 1130512368053829652) (lf 6510321741) (lf 6510321741)) (node (lf 16309215415) (lf 130855037943876) (lf 16309215415) (lf 16309215415))) (node (node (lf 1368229) (lf 1080971123422527516) (lf 1368229) (lf 1368229)) (node (lf 57730333745223) (lf 139651399532616) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 1130537662458789992) (lf 7047258149) (lf 7047258149)) (lf 3416479))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 7717937171) (lf 963882483530252364) (lf 7717937171) (lf 7717937171)) (node (lf 123159329734856) (lf 8264952088618760306734) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127639757) (lf 6051207674188580175886) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 499755) (lf 1116987273641295888) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 9371864833728054919240) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867123) (lf 107762206408726) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85837127663780156267462668) (lf 12886237248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 100067235512366) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 1130511269750145062) (lf 16980353229) (lf 16980353229)) (node (lf 1693419988130267192) (lf 15839395948) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 3154485291) (lf 954857684640227372) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 136353804124246) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 78074452492296) (lf 15369543845) (lf 15369543845)) (lf 3375377))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 1080980466318344259) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 8265096203806836424750) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298240007368015970476) (lf 7969741115451901263886) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 1116992771199516688) (lf 1466539) (lf 1466539)) (node (lf 123709622509769) (lf 9298240000213807661152) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641320661) (lf 108862791794726) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 319523) (lf 15033720928) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 117659824472116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556802136) (lf 1130537659237564472) (lf 193520556802136) (lf 193520556802136)) (lf 1007731)) (node (node (lf 11068532865973856059404) (lf 1008913530592428078) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 630859) (lf 8264925057125391384604) (lf 630859) (lf 630859)) (node (lf 1892519) (lf 107761266884616) (lf 1892519) (lf 1892519)) (lf 3490077))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 155655) (lf 155655)) (node (lf 95119232770189) (lf 1144009973803499566) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 7896026204447548293148) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66528037642313) (lf 13959757832) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1188959098322862084) (lf 3424599) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 99517816152213) (lf 1135023662652096579) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 9298167915131978907694) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211047) (lf 91268994875406) (lf 7584211047) (lf 7584211047))) (node (node (lf 945853788350218387) (lf 116561319460899) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362575925) (lf 1135012667535654928) (lf 4362575925) (lf 4362575925)) (node (lf 136903762026697) (lf 1130494775062216712) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104933028069) (lf 134151559610406) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1400995) (lf 16107724912) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 139650057355316) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709823844560) (lf 972885277557686299) (lf 123709823844560) (lf 123709823844560)) (lf 2072701))) (node (node (node (lf 1597579) (lf 3457327) (lf 1597579) (lf 1597579)) (node (lf 11142112669538808283150) (lf 963870381587324982) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 112713566560397) (lf 9371954881531346681884) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 81373255860236) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 1135039060579942512) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 9371909858729212428340) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317913796782) (lf 8781623034677966864398) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136348821) (lf 116559171977232) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 95667980976156) (lf 12684992669) (lf 12684992669)) (node (lf 614427) (lf 1130512367516958732) (lf 614427) (lf 614427)) (node (lf 17114800371) (lf 130854232637496) (lf 17114800371) (lf 17114800371))) (node (node (lf 30239724199943) (lf 864780749122306076) (lf 30239724199943) (lf 30239724199943)) (node (lf 118210990497927) (lf 131954281152576) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 138005085552756) (lf 1990891) (lf 1990891)) (lf 17114718399))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 16174669997) (lf 1116998268757762112) (lf 16174669997) (lf 16174669997)) (node (lf 5033746447) (lf 8265096202707324796972) (lf 5033746447) (lf 5033746447)) (node (lf 68727060930667) (lf 972891878117277708) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293049483) (lf 3408241) (lf 95118293049483) (lf 95118293049483)) (node (lf 1405189058732695604) (lf 16107044880) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 14564384979) (lf 9371864829330008408128) (lf 14564384979) (lf 14564384979)) (node (lf 16175145169) (lf 6789149499130388987926) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429905047) (lf 13087637548) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 105564659515436) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 16845537300) (lf 6241820701) (lf 6241820701)) (node (lf 1144050661036179670) (lf 9002983994349209714758) (lf 1144050661036179670) (lf 1144050661036179670))) (node (node (lf 15637733513) (lf 1144003926019784732) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 136353133035596) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1130537662861443182) (lf 7852564517) (lf 7852564517)) (lf 3383707))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 1080976068271767619) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 9371765740242601426990) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 936831195394785294) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222791) (lf 3187075) (lf 11745222791) (lf 11745222791)) (node (lf 516123) (lf 900815587817930768) (lf 516123) (lf 516123)) (node (lf 66526426882121) (lf 9372062992111659581512) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867093) (lf 91270471270436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14832345229) (lf 13422362691) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 117659421818926) (lf 581699) (lf 581699)) (node (lf 794719) (lf 1130533259983028262) (lf 794719) (lf 794719)) (node (lf 16712114393) (lf 129756868477016) (lf 16712114393) (lf 16712114393))) (node (node (lf 15772000427) (lf 1135001675037114412) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 138553498501216) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 82472499068936) (lf 7047274535) (lf 7047274535)) (lf 3358995)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185293) (lf 954862087988478004) (lf 11611185293) (lf 11611185293)) (node (lf 59928551710733) (lf 9298059818845317169180) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282196226605860044872) (lf 129751499767816) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1188989885118226438) (lf 3277145) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 134702591025301) (lf 1080981571400237142) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 7084369478396991160372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584210991) (lf 101164599672846) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004465157) (lf 89620666875920) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094074925) (lf 1144024264971190288) (lf 4094074925) (lf 4094074925)) (node (lf 1117012018962530504) (lf 138002669043720) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905641205941) (lf 9002902921859335503928) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10773348923200854310916) (lf 16912769148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167502018) (lf 116560447045686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 1130534361507938372) (lf 942183) (lf 942183)) (lf 139104664527037))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 900825489529700416) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 7527082324569524437036) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016073) (lf 91268860657676) (lf 16712016073) (lf 16712016073))) (node (node (lf 15944059559947) (lf 3195235) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416639143) (lf 1144052856904466556) (lf 12416639143) (lf 12416639143)) (node (lf 9003002018649834406036) (lf 7379562420672666271798) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 134149948997646) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519248530) (lf 131948912074768) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 109961632350236) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1130494775464869902) (lf 2056413) (lf 2056413)) (node (lf 17114800343) (lf 972891881875374148) (lf 17114800343) (lf 17114800343))) (node (node (lf 12282355879) (lf 918820090991370268) (lf 12282355879) (lf 12282355879)) (node (lf 1035937878814244998) (lf 112163608428616) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 1130531064315183192) (lf 1990819) (lf 1990819)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 1581229) (lf 1080973874818842696) (lf 1581229) (lf 1581229)) (node (lf 1504262753647902734) (lf 9298167914032467279916) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 62129722466349) (lf 8560262104693537964044) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835717) (lf 3539313) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 864776894657298448) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384919) (lf 9371900858127027437632) (lf 14564384919) (lf 14564384919)) (node (lf 2007283) (lf 7969741119849947774998) (lf 2007283) (lf 2007283))) (node (node (lf 221203) (lf 12080021539) (lf 221203) (lf 221203)) (node (lf 1581121) (lf 117659287601196) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1130512368188047382) (lf 15101305045) (lf 15101305045)) (node (lf 1144050660230742198) (lf 130855172161606) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 15637717129) (lf 819749701120606252) (lf 15637717129) (lf 15637717129)) (node (lf 128106595147973) (lf 123159530176596) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 16846323828) (lf 15638241477) (lf 15638241477)) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3539277) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579237) (lf 1135019264605519939) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 9298023799943902789678) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590605) (lf 82472901722126) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 149534722342924) (lf 3416479) (lf 149534722342924) (lf 149534722342924)) (node (lf 1564861) (lf 864790088797028368) (lf 1564861) (lf 1564861)) (node (lf 66526963769417) (lf 9150593979034708475980) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329300565) (lf 13959987236) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1564815) (lf 13691805772) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 138550143057966) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 1130511270958104632) (lf 1040479) (lf 1040479)) (node (lf 16711884985) (lf 130857453863016) (lf 16711884985) (lf 16711884985))) (node (node (lf 1417261) (lf 819750800632234030) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 139654083887216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 90169080578056) (lf 16040927463) (lf 16040927463)) (lf 3326229)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 1008905283517022260) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052438445024641036) (lf 9298077833243826683932) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136904835915977) (lf 78074720927756) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 109960357789828) (lf 3473755) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 1135024766928781398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 7822284277342989189172) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735787) (lf 7969885230639977381902) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981046450943836164) (lf 94562496643088) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8389107757) (lf 1135023662652096528) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 1130534357481406472) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 1062963873617641528) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11611185285) (lf 17046986878) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 136351656640566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 1130522267014070342) (lf 1925349) (lf 1925349)) (lf 1139548160517701820))) (node (node (node (lf 4630585349) (lf 3211577) (lf 4630585349) (lf 4630585349)) (node (lf 11745419407) (lf 954868679756505152) (lf 11745419407) (lf 11745419407)) (node (lf 121509793800333) (lf 7822284272944942678060) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 7305793435686459179020) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 3211625) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010591510958326464662) (lf 12080021520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 9371846809433940754486) (lf 1761367) (lf 1761367)) (node (lf 202317723697256) (lf 7305793440084505690132) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 1252047976952643590) (lf 138551552344080) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4228309039) (lf 123155772080156) (lf 4228309039) (lf 4228309039)) (node (lf 137453719142602) (lf 16845488142) (lf 137453719142602) (lf 137453719142602)) (node (lf 16711868599) (lf 118760409858116) (lf 16711868599) (lf 16711868599))) (node (node (lf 15503515783) (lf 1008913529384468508) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964805) (lf 131954818023496) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 14496522328) (lf 7315726437) (lf 7315726437)) (lf 3318163))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 131954281660588) (lf 954875276826345539) (lf 131954281660588) (lf 131954281660588)) (node (lf 132505178579145) (lf 9372080991117006307372) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091627) (lf 130851279847436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828891447050372) (lf 3277173) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1116998273120780468) (lf 918828887084204048) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14430036119) (lf 9298276011418640646208) (lf 14430036119) (lf 14430036119)) (node (lf 1990835) (lf 9002758787979561713686) (lf 1990835) (lf 1990835))) (node (node (lf 10478164980977407000588) (lf 12215148598) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028284) (lf 138550008840236) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832804045) (lf 16845553686) (lf 14832804045) (lf 14832804045)) (node (lf 66528306077753) (lf 14497218648) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15637880969) (lf 918828887084392492) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614601) (lf 139652204838996) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 936825697433911304) (lf 15906676901) (lf 15906676901)) (lf 3244301))) (node (node (node (lf 13355835527) (lf 3490127) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 1144026468625399884) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 9371846805035894243374) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 7231871352502177021966) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 1564851) (lf 1135006070465789968) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 9372062998708729348180) (lf 123709622509781) (lf 123709622509781)) (node (lf 112434528969722038816768052) (lf 101166210285606) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1843393) (lf 14362001443) (lf 1843393) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 109963242962996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 1130531062167699512) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2056315)) (node (node (lf 11068316684945203691532) (lf 918829986596020270) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262142083443769480) (lf 7895981168451274506268) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 7969822176946659196936) (lf 16040911047) (lf 16040911047)) (lf 3391773)))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 1135014320561684532) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 9371909845535072895004) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388489) (lf 7231790286609372577804) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 3375457) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 1144037461594194016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 7822320306140008218676) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735727) (lf 108861181181966) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670547) (lf 105564055535632) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980123837) (lf 1135043453861691408) (lf 16980123837) (lf 16980123837)) (node (lf 778315) (lf 666609718919331852) (lf 778315) (lf 778315)) (node (lf 9298276040563618382004) (lf 9002983986652628320312) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15369281669) (lf 774704902311346204) (lf 15369281669) (lf 15369281669)) (node (lf 5839052807) (lf 112163071557696) (lf 5839052807) (lf 5839052807)) (node (lf 1925351) (lf 16845946950) (lf 1925351) (lf 1925351)) (lf 1720444884832075838))) (node (node (node (lf 2483200005) (lf 3473723) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 1008913531800387648) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 7822320301741961707564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 107761535320076) (lf 16040943787) (lf 16040943787))) (node (node (lf 80999653353768227677749252) (lf 3195245) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 66524816023607) (lf 13690830864) (lf 66524816023607) (lf 66524816023607)) (node (lf 103366625961301253300994070) (lf 9150666024534118629430) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194345) (lf 13959856148) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282159251) (lf 10469531676) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 139648446742556) (lf 1581247) (lf 1581247)) (node (lf 8389402717) (lf 138002669142036) (lf 8389402717) (lf 8389402717)) (node (lf 17114652887) (lf 134153572876356) (lf 17114652887) (lf 17114652887))) (node (node (lf 1515687) (lf 1116999920441557020) (lf 1515687) (lf 1515687)) (node (lf 48933166964745) (lf 116561923440716) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 16846225512) (lf 7852630117) (lf 7852630117)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 1008918477656555596) (lf 12282405043) (lf 12282405043)) (node (lf 131955422757064) (lf 7084369475098456277038) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104127639725) (lf 6124994650483552600078) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973575) (lf 3375481) (lf 1140973575) (lf 1140973575)) (node (lf 499739) (lf 1135001672419213328) (lf 499739) (lf 499739)) (node (lf 48934106603593) (lf 8855392028460266979400) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306159701) (lf 108861718052886) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10537312397) (lf 12885450816) (lf 10537312397) (lf 10537312397)) (node (lf 1581245) (lf 105564793733166) (lf 1581245) (lf 1581245)) (node (lf 14832738461) (lf 1130512369261789222) (lf 14832738461) (lf 14832738461)) (node (lf 1693419988130136120) (lf 15973613678) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 7181033515) (lf 954870334929666092) (lf 7181033515) (lf 7181033515)) (node (lf 119311039013061) (lf 138552827412566) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 936830095480487944) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408145))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337364) (lf 1080980471888609364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 8855392014166615818286) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298226494919463764140) (lf 8560036925811680657422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 2056371) (lf 1135007169977434128) (lf 2056371) (lf 2056371)) (node (lf 136904298930391) (lf 9372081028500401651824) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641320629) (lf 13960003622) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 352291) (lf 15033172035) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 123157382692916) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890961617) (lf 12348489755) (lf 123709890961617) (lf 123709890961617)) (lf 2072827)) (node (node (lf 11068532865973856010252) (lf 1080959579020197934) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 876619) (lf 9150368772665060474908) (lf 876619) (lf 876619)) (node (lf 15503777959) (lf 936857583271591944) (lf 15503777959) (lf 15503777959)) (lf 3522845))))) (node (node (node (node (node (lf 286727) (lf 3309861) (lf 286727) (lf 286727)) (node (lf 130303739125925) (lf 864790088998453300) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 7896071240443822080028) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860044900) (lf 9002983960264349253640) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9740205138888510980100) (lf 3473751) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702322573477) (lf 1135023667417153620) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610133) (lf 9371954891426951331886) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856897071) (lf 7305739393590442262542) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 1335312) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 1144019866924613648) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930377) (lf 1130504670667014152) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104933028053) (lf 9002893914660080746552) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1466531) (lf 16644333688) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 105565330604086) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 1130522266879852612) (lf 843877) (lf 843877)) (lf 14020088513050675347516))) (node (node (node (lf 1335443) (lf 3506479) (lf 1335443) (lf 1335443)) (node (lf 11142328842320922066958) (lf 1008906383028650038) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130305886871693) (lf 9372080982320913285148) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803273) (lf 82472767504396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 11437260579666835947558) (lf 1144046257687216240) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 134704470204565) (lf 8855446060660679245876) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788374702) (lf 118756785979406) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136283269) (lf 116561319460880) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091053) (lf 98966515908636) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608356753915930) (lf 1130537656284774412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712098007) (lf 134152767569976) (lf 16712098007) (lf 16712098007))) (node (node (lf 56628540203047) (lf 878307490923020316) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044231) (lf 136352327729216) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 1703963) (lf 1925315) (lf 1925315)) (lf 140204511707326))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 1581231) (lf 1135012670153392192) (lf 1581231) (lf 1581231)) (node (lf 7449665551) (lf 9371909854331165917228) (lf 7449665551) (lf 7449665551)) (node (lf 68727060930661) (lf 1044949472155336716) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112710479093899) (lf 3457393) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639157) (lf 16643981328) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 8855392024062220468288) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587536) (lf 7231871356900223533078) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782145159) (lf 11678277678) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564847) (lf 109962706092076) (lf 1564847) (lf 1564847)) (node (lf 8389369933) (lf 1130494776001740822) (lf 8389369933) (lf 8389369933)) (node (lf 1144050661036179638) (lf 118760544075846) (lf 1144050661036179638) (lf 1144050661036179638))) (node (node (lf 1515685) (lf 1144000075715338268) (lf 1515685) (lf 1515685)) (node (lf 57730333745161) (lf 138552156323916) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 15972810779) (lf 6778560549) (lf 6778560549)) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3391821) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 1080976073842098252) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 7822284274044454305838) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091597) (lf 7969669057857863204878) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95667109314694) (lf 3219847) (lf 95667109314694) (lf 95667109314694)) (node (lf 1007679) (lf 1116988373152940048) (lf 1007679) (lf 1007679)) (node (lf 53332287332425) (lf 8265096220299510841420) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727597867061) (lf 101166076067876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 990895282651824268) (lf 13423370312) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 614467) (lf 123156980039726) (lf 614467) (lf 614467)) (node (lf 8523620447) (lf 1130534359494672422) (lf 8523620447) (lf 8523620447)) (node (lf 16712114361) (lf 130856380121176) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745452171) (lf 1135014320024813612) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 139653010145376) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 6789140484234552836104) (lf 7449927751) (lf 7449927751)) (lf 3178773)))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1106053) (lf 1106053)) (node (lf 15906218149) (lf 954862082686738484) (lf 15906218149) (lf 15906218149)) (node (lf 51132458639373) (lf 7822338307344378200092) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282196226605860028488) (lf 130851011411976) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1188989885118226436) (lf 3359067) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 134702859460773) (lf 1117010363385823299) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762089264516544363790356) (lf 7379517383576880857140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449960495) (lf 7305793436785970806798) (lf 7449960495) (lf 7449960495))) (node (node (lf 46731190509573) (lf 85766403489808) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074909) (lf 1135019264605519888) (lf 4094074909) (lf 4094074909)) (node (lf 1117015867454570696) (lf 1130522262853320712) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641074869) (lf 108863999754296) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10773348927598900822020) (lf 16912449603) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7822338331541218279556) (lf 117659958689846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 13153894427) (lf 942147) (lf 942147)) (lf 1139548161054703836))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 11745452175) (lf 918839888039215168) (lf 11745452175) (lf 11745452175)) (node (lf 121510062301325) (lf 7896026213243641315372) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579048063176) (lf 936849886958518284) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 15944059559941) (lf 3309923) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416639127) (lf 10469212176) (lf 12416639127) (lf 12416639127)) (node (lf 9002984002601856041108) (lf 8265006136212335362102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 6124994653782087483412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087049461892) (lf 136352529055760) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592311) (lf 112160655638556) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 1130511268139532302) (lf 1728715) (lf 1728715)) (node (lf 17114800311) (lf 1044949475913433156) (lf 17114800311) (lf 17114800311))) (node (node (lf 11745419399) (lf 918841536836894748) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 116561655005256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1597603) (lf 1098997064119549979) (lf 1597603) (lf 1597603)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 1974445) (lf 1135017070347386952) (lf 1974445) (lf 1974445)) (node (lf 1504262754990112782) (lf 9371954890327439704108) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 68726792233005) (lf 118756651761676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 3359091) (lf 112711552966797) (lf 112711552966797)) (node (lf 136902151184565) (lf 954848888546885648) (lf 136902151184565) (lf 136902151184565)) (node (lf 14430134471) (lf 8855446067257749012544) (lf 14430134471) (lf 14430134471)) (node (lf 16443662547) (lf 8560036930209727168534) (lf 16443662547) (lf 16443662547))) (node (node (lf 221195) (lf 12080930868) (lf 221195) (lf 221195)) (node (lf 1441187619047702584) (lf 123156845821996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 1130522263792844822) (lf 15101305037) (lf 15101305037)) (node (lf 1144047361695858870) (lf 134153707094086) (lf 1144047361695858870) (lf 1144047361695858870))) (node (node (lf 1515657) (lf 864785697394393132) (lf 1515657) (lf 1515657)) (node (lf 110514274869385) (lf 131955623329876) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 5460866824533992112136) (lf 15638241445) (lf 15638241445)) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579221) (lf 1135019269370642508) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 9371810776238875213870) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590573) (lf 6125057700878335901710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 149534722342920) (lf 3441021) (lf 149534722342920) (lf 149534722342920)) (node (lf 1548467) (lf 900818886352863248) (lf 1548467) (lf 1548467)) (node (lf 12691900407449987498068) (lf 9371909876321398472788) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727329300533) (lf 118758262374436) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12751913102) (lf 14228414548) (lf 12751913102) (lf 12751913102)) (node (lf 1663171) (lf 139649654702126) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1130512370469748792) (lf 1843297) (lf 1843297)) (lf 136905641238745)) (node (node (lf 24741897609229) (lf 864786796906020910) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 138555109113976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908967) (lf 7305658325498614562824) (lf 1908967) (lf 1908967)) (lf 3162391)))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 1008913530995081268) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124496039062568972) (lf 9371864809538799108124) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712016103) (lf 6051198665889813790732) (lf 16712016103) (lf 16712016103))) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759956) (lf 1080987066810892384) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 9150449850652492824628) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192090799) (lf 8560181040999756775438) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981059645083369476) (lf 107213926793232) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107741) (lf 1144030862041055248) (lf 8389107741) (lf 8389107741)) (node (lf 761931) (lf 9127026696) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 1071971072872398904) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15369347237) (lf 17046683715) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 138550679928886) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1130531063107223622) (lf 1990885) (lf 1990885)) (lf 9335178535360133824700))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 954870336271843392) (lf 16040452263) (lf 16040452263)) (node (lf 130305886822541) (lf 7896071249239915102252) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 936856484028383244) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217707533) (lf 3260777) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515577) (lf 12214255632) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 9150503894947532996662) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192107241) (lf 936856484565254164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1252047979033059346) (lf 139648916504592) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 8523341879) (lf 131951865233436) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1130494775867523092) (lf 1810525) (lf 1810525)) (node (lf 17114751191) (lf 127556503011396) (lf 17114751191) (lf 17114751191))) (node (node (lf 100617059360903) (lf 1080953531236483100) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 136352864600136) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 16846094424) (lf 7852597349) (lf 7852597349)) (lf 3326211))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 954875284275494988) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 7084360467899201519662) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057873101) (lf 134149814779916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828892453707914) (lf 3309941) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 516157) (lf 954857684640038928) (lf 516157) (lf 516157)) (node (lf 972895731106496662) (lf 9372062987713613070400) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16309182643) (lf 91269531746326) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606868) (lf 12214362166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175926223028280) (lf 139649520484396) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353237) (lf 16845668388) (lf 16980353237) (lf 16980353237)) (node (lf 66528305946681) (lf 1099005866386817128) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1044936279761125512) (lf 918841537910636588) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107668906183) (lf 123159664394326) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 7969624018563054534664) (lf 16443547845) (lf 16443547845)) (lf 3293453))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 1008922871206674499) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 7822338317239982850094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167084) (lf 7305658328797149446158) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564843) (lf 864791188308672528) (lf 1564843) (lf 1564843)) (node (lf 119311441764553) (lf 9372062999808240975958) (lf 119311441764553) (lf 119311441764553)) (node (lf 112434676557187076642734132) (lf 107763280150566) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 15033958556) (lf 14362632278) (lf 15033958556) (lf 15033958556)) (node (lf 97926681079912863791333380) (lf 112162266251316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818524) (lf 1130533261190987832) (lf 193520556818524) (lf 193520556818524)) (lf 1024123)) (node (node (lf 11068532865973856059428) (lf 954870335063883822) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443753096) (lf 8264916049926136627228) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 101164197019656) (lf 16040911015) (lf 16040911015)) (lf 3440925)))) (node (node (node (node (lf 1597575) (lf 3522861) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 918834390481076278) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323595) (lf 8855446047466539712540) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145189) (lf 7305577262904345001996) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476770955) (lf 3408225) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 1144037459110920259) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 8855337974269622157364) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773485231) (lf 1044949472289554446) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283283) (lf 105557613084688) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 1144050653250650128) (lf 12685058221) (lf 12685058221)) (node (lf 1007711) (lf 1130484879725854732) (lf 1007711) (lf 1007711)) (node (lf 9150688575524852891828) (lf 118759604551736) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99517413499013) (lf 878296495806578716) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912794631) (lf 116561118134336) (lf 6912794631) (lf 6912794631)) (node (lf 1990887) (lf 118761215164443) (lf 1990887) (lf 1990887)) (lf 1720444884831944766))) (node (node (node (lf 4630683653) (lf 3506491) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1080969474624847936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 8855337969871575646252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 7969885229540465754124) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524816023605) (lf 14227767312) (lf 66524816023605) (lf 66524816023605)) (node (lf 12617996333166656897046) (lf 9298276005921082507318) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16175194321) (lf 118757188632596) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429642899) (lf 13087506460) (lf 14429642899) (lf 14429642899)) (node (lf 17114341567) (lf 95669054717996) (lf 17114341567) (lf 17114341567)) (node (lf 6510321693) (lf 1130522263658627092) (lf 6510321693) (lf 6510321693)) (node (lf 17114652855) (lf 972891882009591878) (lf 17114652855) (lf 17114652855))) (node (node (lf 1368201) (lf 1134996726765027356) (lf 1368201) (lf 1368201)) (node (lf 57729259986953) (lf 117661435084876) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1130534364192292972) (lf 7315693637) (lf 7315693637)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 3211591) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 1008918473160097859) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430988) (lf 7379517380278345973806) (lf 131956429430988) (lf 131956429430988)) (node (lf 130307900154029) (lf 6789077437138304417806) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3154255887) (lf 3408249) (lf 3154255887) (lf 3154255887)) (node (lf 1007677) (lf 1144008871808172048) (lf 1007677) (lf 1007677)) (node (lf 66526426882133) (lf 9298239987019668127816) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306159669) (lf 13959872534) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12684861589) (lf 13087801408) (lf 12684861589) (lf 12684861589)) (node (lf 1581241) (lf 109962840309806) (lf 1581241) (lf 1581241)) (node (lf 16980353181) (lf 138002669289510) (lf 16980353181) (lf 16980353181)) (node (lf 1693419987324829752) (lf 16376266868) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 90068884478223274941366282) (lf 1008900885470511148) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 139652339056726) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455)) (lf 3457297))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 101716973740197) (lf 1117009266760155220) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 9298113871936450363438) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298240007367613317292) (lf 8707610878401625505806) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 2056363) (lf 900825483422728208) (lf 2056363) (lf 2056363)) (node (lf 136903762043081) (lf 2056219) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664576213) (lf 118758396592166) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 417827) (lf 15033983072) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 131953475846196) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 16845832248) (lf 15101305049) (lf 15101305049)) (lf 2089211)) (node (node (lf 11611234469) (lf 1116988376039227438) (lf 11611234469) (lf 11611234469)) (node (lf 15772262603) (lf 7896017197248293535772) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 108860778528776) (lf 1908841) (lf 1908841)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p33563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa246bc5810852092422f47e9800e00042f087590b761fa23f5c009053e016c02b80550fd6403446b829f201a05a473a8d2d07570f241b6902f0756164c2ce84d1175a14d420e840500220e425d6c5810852116a3f5c0090102016c02b90150fd6235e0b48e788fd702ac0b48e751a5a0f244b1824904821fac5da8b47016602dc5968bad085639fc32581f3177239bc19485db00a6068c0b382910f2d215e1e6903c8f6b1ed446b47eb8b0210a423147e98c16063c72d88b484670f2481741158bb6014c1c84009853e016402d805d00aa08cc7348e6706e602ac02c805b00ae01548068ecb1cba039c05280091d9a160c1e8846108b6094c36184410aba05da004c05b00aa403402c8ecb207e3b3c2dc80810012001c00081151d8a0d7c3f58ed30bea1afc35282550c6a071c0f68ed11d8610440c68fe506ed0dd644d8858822b016402d80571cba015476580e7014a0084008903f1d9e351c1b680810eb2045475788571da617d435f83b10d4a12d431a8ed108220dd423c84cf0256058429a411580b6016402a8ecb207e3b3c3ac836d0102121408a87e9096a3b4c2fa83b09cd308cc14f805b00ba015c02a81691cd2397c73b4e69853e08cc02a8169201a3a12733cec91cbf060c8144115890a001400081149cb7239c4004233853e091c040805900b6017402b805504663994819903f1daa402472e8e691cce08dc73581bb037a396c8218e5ea013016402d8239046a3b4c76787eb1d993b562c183d120591fae040805900b61fac75788571d8a3b5440481c71d853b563a8875305aa0a3476a48578102016402d87590fd24024404848308223b0c76a8ed10302013c2ea820f0522068a3f5c5e10b72020402c805b0012001400084850fd20de4762885510ae1ebc3d888b50fd6182c08b875104d60b52119c37300b6017402b807f00aa05a41198e931cf20db42fe902f0762070426583f68467015414f816900b6017402b90411cee08dc74d90450466396407c84cd029108ce0b4904100ae017402d8e77046640ae0de8e868467017402b8055053e05a4820824700b639dc11b8e9b208a160c0bb822d046634c4266814901fe0c04192805b00ba015c73b8081049206ec81d902b1ce1411602d805d00ae39dc0408e95038206ec0de8e971ce23a1c821c759101141060b48e85202b015480a503f87a640f62f8902e9d0b016c02b8e84a077101c05a80b708be40e60b98b22a06f03ec1805035809e0a4409748098bc216e400380012012182c05b88bb031a1ee63dc88088fdb1ee43f6488b846608b418047e9801200042dc85e10eb2182c7f08378822b13c41ba888b11ce02d43f48114a067398c11a8ec8911b2304446503186da0eaa732ce65046a3b2a817c36d0759409e1b69026a05b0924230502b84e63f9a7c7c5d50cf121ce7c788729cdb08d47364e61846a3982814c5fb0371409e2fe83aca02b0db42fe9014a04b060c0dc502382e62caa810c15102ed21be43788f91139407e0f3901d880202a280dc123023a00aa80cc24d167d405e2aa84aaa02b13541d8501386da0ec2808cff10aed403e0b88b24a01b060c2fe81b8a017153c229843a91b7190c35847d591b61f52804c5e11fc50b4e1698bf0a00f23e4437500591821faa801c6cd0e3140062a7843a9fff15447fec3231ff71df43ca4ff991ce21527fbc89d110323e44404ff58fea227a3dfc7bf10e5206647688189fe722742bb47c58f8a21bc2284ff19f0a227a444c8a711113fbe3de88849fdb0cb47f5c77f0f4d3fa65d5817116793f9e00480070002171c1bb818f1fcb216444d8806905b156c2204375801200041ba84f110aa239c44547f7905a238c3fb4fe3801200042dc83770c163f8642a88e711693f7e37383110f113f7631a867691ef23dc3584fdb905a238c4774fd98bde18ba7ebc5cb0e36167c3174fd58b261d1a7e9c59f0b4a1a8a7e8c5930b2a1a8a7e7c7fb11e53f362f987469f971acc47bc8f711f2230a7e4c127071212ca463c7bf118d3e9e1898fa69f8f3e0c4744fc58ef215b4344879a9f770c3c7dd4fc38dce2dd27e0c185030e0c027bfc7790d123dfa7dfc4010a693ef63be83270ce61e5a7c9c7771f253eee3bb854b0dce1e227cac32f1f293ee606d87bf0fbe03b27dbc8470feb23b43fa4fb59f3e0d423f0c84d01da1f063e087e09f67211c415c8ed10553ec61b783710a693ebe2b48fad88ce12fa7c3cf870d693eae08386d909593ea632581fa9f4f152c325878a9f4b09747d14c0d86160c246064fa383c20c7c1804fa18296152c0ab4f9f9f0a211a7cec777062a192c35888c3118a1f143dd886f11d61e2c7c0c5131f013e6e15f8b749f330c7c0c982189f2f0cc41978c5e9f2b09641544f938a961e227c8c5d7072522ae3ff86a991ca202a353c6a70b3a1aa2427c3510f871f0c42748298f8620a23d5c7ab11561642412c8250f413e3e46488fe904b23fc4648824904323e44104f8d88da12b27c5c19903ad3e26358878b1f0f23147c2c8ed11d53e0e47c88f69f03145c2274f7f866615b43d08f7d86aa3dee47b88f910893de61988f778612052c1aa80b3109a05643fdc7c10ff53dd60a580b302b23dce07687dd8fea23b43ee43598aca15da1abc35905ae0d5a7b8c14b0a7e0c240ab4f6f8d1a1aca2bdc3ff087115e62bd85130af1) (ReplayFast.packedGroup 6 0x19e43c68e86813b1ed442c408f813a039a046c6350cf100060468001011d42261e6862ea10f0d8c01a8378a10b18d435245ed8d6e17b43525083896a0a7c0a4506da0da19d2840c1e9060141ae01a906aa0ff05ec2f581aaa0fb05740248e7ca0bf0a943aa82771d02417a83dc00f003e175c24e8392a0f308441008300a0ef226c40850758b6a182a839c5f30e9e41c62d286aaa0df3b0c459506d8b4a1c62835c3630b86120c1bc4b1f8e8e1a7c2d84b1996321a2458f502780f6409a834c6cd0bae16c27c8c5d7093a3b3a09cc36b1f21000e02c81390006022a833c365074204d43f88860a0cb415402e88b901161f3644d87cca0c717e403783ae9d0b05e4742505f82f6417a830c17b03523f9c045505f8bca018c0d543a986da0ea2460c17b01e60a940d58139101e1fc646087f085df01d41d6429d8332049c14cc29d05de0a6282ec4c907511c8e1ef85cd0c5d1c7607c81288cff1c8c2cb871c8cf719fc2ca867a8f4f0bcc17687a6a0b7114c2a78442a0b31ddc2a380b71ce2193c0fd88f11037232440d50578dce1bac665481f90a2207a82ac5e30c15414e0ed8228a0a3176c0d14499893214d2827c09d01a14136366871aa0971b342eb871a9c93193405b8e48a0930d0415a4f159e263c5c3578f149d43037c3468ea0904b08a43bc8824a08f02dc60948bb908622ea0c6c179007207cc0c65045824a0a5a3a6c09d01a91d263a4859f0e99410e07381e3013a0862820c6491eb5210648182eb10a22102418c8e3106140ee3a387450566135a469c8e711a540ce0c281e3005540b600e85b0a0570d9403383a091ab230446a502984ba0c0280ac051025540260c185f70b613f9e35487c6898f040426384769fc73f8c57a86e515e13f8e37386eb1629022604488019002239c3e44f898d5222ca76bc85d11ca1f1a76ac48d1da723bc43ec8e310f93b463bb8f889d9f0dac1f2804707253b362d887810da614d2475c33106a11eee47587bb113e15d2470c8ef0eba1ef63de88e09d970d8c1bb4ec78072010470e4ec58ffe3b0e472885c9d5f05e40c647878eee1e1a74dc06b01293a663bb83110f0d3a5e2f6862e8d9f1e043674e958faa200a747c6a503c20c02743c20306011b3e36785349d0b09cc2dd803d031d3a0e2dc83c10c153a06160880b11ca20ca73fc7150f2539f607c812a9cf70fec29d841481b30d2c3d340d781ae004406c4e799cd615d273ac55506fa10ea739c3311cc91bfe38886ff0b611e6e3bc879a9ce30c54327878a9cdf0c2c29e85631cdb15dc735c3550f2b2294453884c88371dfc2f9831d0aa21e5431a8130882f105c28b841a9cd31df42ab87070f2d2eb62a386491f1122de3bf833f0f4d20de2ad879482631df43c987950d9a17442d8412d825a004c09847af80a20e3a3d6c7c9001a1ebc3d648098c7610123f4c02101421ec60a484d30a690ec603c83b08f4715dc3d083d19f0622721d8c36d09aa17e41d843ab8b9a0e32116c5bb0319001e0038059045a017476e422d800e016476f805b045a001c02c8ed6845b001c02c80550bfa08b40e081bd075508b602a85fd00ae0164003822d07a240341b6805d07621cd43a08b6b17e21de42b6833908a221cc3d144a38d4a18d410c44978d7e1a9a1e8c235046e39aa116c5fd000e016402a81c1037a08b41d5d02f07a23b8c76c87591dc108b602a822d0bfa0db41d8900d0e6a1d045f8869316d508b6003805900ae39b20dcc4c9075d001e02e8057045a001c5d64081892e128c29a4007845a001c02d805d1df5001e116805d00ae01540c18169000e3a6c11b85f7056606e2003c055000e00261598e5e800f06b4003822d00ba015c0b48009010207040dd81bd048e090474b8e711d0e2e1c5a18759057e02dc74a8fe70fd23a3a003c22d00ba015c0b483ab03823a5c2f0805d00ae070474b80090102001c00081bb037a39c474385bb0c1622d445b87af0f62200441b818d058607b40f9834d04aa1b0c74c43ab835a08b402e805702d200240408b95171218b40dd824904823a5c7388b931686202435780b71d1e3a642158b8a845b016c80a8efd202a016c02b805502d208b43a884d51cd239f41d58e7b0b060f4428743ab8ea21d643a98e731d0617e436682af0e9508b680a805700b605a402a84d51cd239f4696836d01020eac1d88e750b2616742ef85f51fc63a042038411101239fc1168e6e84cb09941804e778aaa10fa734c36d07a617c41d74e6780a204ba732c30b06a9398e72d88349cc323944594e5d81f2052272ccb991a630c1c7bf4233918220da116c6c3041e19e2004c29f00b2016c02e805700aa002411682331cc63b2411a8e5e84670a7c02c805b00ae01541198ecb1cca4032119c29f00b2016c02a82331d8e0f243f5c5f9205d08ce02c805700aa17f480682331cc108b602e80570fd608b45d6c1691d2508b63f5822d00b6017402b81691ced235e2368534845b0a7c02a818320521fac00480ab00ba015c0b48e8f00ae01743f4822d20551fa61ee8583205908b602b805d046e3a6c116836b0306015474a87e90a5e0404054802b00a22eb472c47e980ba015c3f481c11d2d1fa602b805d1d2a235c11b8e9b1a62020429a841d049206ec5d6845f1ce239643f480f900a209ac0b98128975b020402e8057038206ec74b8e7104e6)) (q (ReplayFast.packedGroup 6 0x1e48184de19d92378c03380651bc1378e7648def00c6378a764c05900b601747644ed780b60ef42f5808b1dae0e821edc3db1f11398e88182751cc5449e2f581a8a1831c7c38c825d2181449607d8268a247444c180423d80e608f2000c001011544863d48823045141de245907686ef0a7c1bb90c2919f176c1ee88cea23f1afc22f50a18b3e428288ec839108a0d52887c5db221d1b463688268a23716dc3aa8031175944662ed8053072920260508808a22f211c1a9511583d60c02889c63d03d544462d285950e3d00060038000a21f014c1c9510d80221012261c4c30a6943be877818ea2170d7c0bb51098792233a883c5cd07be233a81dc0512075233e02688cea1fb173487e485780f6215a881c2752205441603c903ca1ff17c487f51038b8a063a880c3ff0c81398e73182c0a1df43bc08b50ff87a60bba87ec3cd072143ee0ff8300a1f312d42c1850e9fc33b2c7f08608a1ef018c15290c290cb21941d050f58b8e3abc7f290c4875b01bc1d650f39cb6063a878c069012943be8028804a1db08e407350eb8472023a812c5e50351110e02d90bc887b10f42958442847b08f42fb902489371264095812f02be40a224ac49b092942ee03290baa1d31be42d84209841218e486d47e590361f92873c575102a227a872c0f91ccd438e0ae8298a1c307a42d850df894e0e5286ec63d21b7027c0f550d9868a0c027e9cfd30e9d435e2a8878ea1ab17d4809509780c6425a85fc4e3158142ce2a78438a14b16e43ac81aaa13f047c08250838b6e1d5430550778b864312834c5cd0721419e0239082a0cb097c08250618bde1d8c852505984c60412307c4ab0a5e10ea306c60f0b0e183281dc4a70271408e03790309f1301bc7c44fdf8b7218227e4d07720a13ea61c884b09d2f3f4474b4fa79f0a224a432c865102606a27cac5fd075d3e262f883ae8f6b17443da47e980321fa2252cfb109492c7e2f98b1e9eeb17ec81d4e7f80ca419a738c05b20c12eb61df906491f31ddc5d648ed86263dd2473c31520b123963c1853491a30c547d448cf86d63e22464c3bb217d162e031858a91630dac83448af80ce427a116c1790459229e3bb8e70914b1df473f441b883622da44dc56b0f3522660ba9022912f15547e441578296055a0c8c1790321062e0bc818a831f05e40c74159829605620adc14b02b5054e0a5815282ab052c0aa437b86c60dea44ac2b91f290e861b283a0835305ec0d4479d8ef21e723cfc7790f3d224e3bb8fa690a31ddc7ef47898eee1e223c5c7770f151e863bc87a08ffb21443fe47e390a21f8a41dc8a7107521d645388a490d7229c43a4843914e21aa3dbc8430f6d1f3e42187ce8f67226c3d948639136218a3ebc89b0fad21a646488688fbf23243ef481591da20523d4c8ed0f51219e4768866912323e4448483d91f220f207bc8f901ed20be47c882e8fa7239c3e9400d91ca0032365c8d10d95224646786ca8b2322c42c8488f915e1642293c8990a4d21e64498526907f2254293483d911e149a41dc8970a4d2056448852688d721e423542eb907e0baa3f2c83d05d51ea641d82ea83bf20540ef40f78fca03da006c7a900191ece3d9800c8f6f1edc006507f8bea0ea2828c06720fd0bbe1b682ee8b830604828418d8b820632263c371098d3b1e01e8ec690130dbc40448378efa20da3d7c36b0f5d0eae1b583aa83d706140f5440586de10120d1c18103450e3e1b5838e872b0dac1ca46418f0619023c9c77d0f251e463be87908f1f1df43c743af86da0eba134c18704d111de1b884768f2f1df43cb4f93862e3e4a1c8c36b07210e361b5838ca11717e485940d98efe0362806c07b201904561b581149f7b156c7de4f89885a0e420d5c5e502f63e240d5508380de0252831c06f205d39861ec836d0992418a405c5e31016398482a4fa58ba6422a42ec3411f49204e4218812901705ec1b2880b10ba06ac84183a0a1a7011474d4885880210fa42ac01101cd12261a682c486f317cc31a85b086ef00fc1b2880d1026239c421885510ca0ddc1bc83a1091211fc2b483fb0a4e221425f4f899f12182a82ec5f920b9434624690cf913e21ee476887aa19b00d404550cb9f6e0d3a85dc365217512963678535020211da07ec0fd0a6912662528498a19305ec11181a8a18f0c840bb50c586c60de2861c17b0355425e0bd85e5212d43061918300801301dc00450bf8b6e1d4c82a50bd8062022a85dc4b90741238e24f850c910b22144718892a173028429a50b78c6e14d285ac37d0a1522ee45d87ce892b125429a50b386da01e426a83ae9183018c46047a38ace1e8a858c4e717a122f647388bca15f170c24586f48fb323943ec50ad808e025241cc8f910720baa743c5f11d0d42ae1188300a1530c7c14d50a786420c02852c6cd0e89428e2e486350d6e19e2850c5a50d49427e152907ea13b011404a43ad86da17c41ed83ac8967128428844af895e14a4259439386d60e4a84dc5950d49426602180948fdf23943f7458b8b16161c84bc2a50355422e1b5804d21150a2e14582810601425625a8748a0ef41dc431509380ba022a848c05b0115423e010801301a1423642a88e70f92022a845c4370721422621a84250a693a1e2e6908887af133c29a41b986da17bc1eb81b8915b1c942d8485991ce22b42c847b58cea) (ReplayFast.packedGroup 6 0x193c94052ad816e03b2955c1e522014a3e282928ea5530cbc7da52a79f26041c36c84aea54b0e0c2ee52a38d3e4402950c68101b1239e18588a711ce23d4171929f8f860d5294ec34306014a6e06f8228a53314bc21c529782ee4a5618f8125019e059a8d7c649235d4a4e2a591c8a5230dfc2ee528f86fa12ba946c8930a963f3c8e4528b833616c2944c2fb04314a1e1428218a50b06240fc52838e521ccc2d85281816e07ea93fc07f01e1429e8538176a4f308a441088448d37057414946978d2e1a6c2d851538672454a3d1c7790f4549262ad9278a48b00f492452278bca489a849c3bd212542961e090a4a397175c8e5517d867245f27d6c5631f5947862e29244a3bb15b48f0515f8062482a87ac55b23b9224618f915e88870f1c221414d808243d207bc14d01ed1dee3bd889088d70da423546cb8ef61b2a0efc17d03bd49f61899202a4f70cdc8c452598646496292ac31724a9449e0339126a303150c8c0506b878641aa83bc03f20ed41761b6905ca48f0a2492350df8bae437a8e1c55f23853e5603d8f948b83014c2e0437986f222da93cc77d24ef107429a503b82ce40ec8e352758a7615da901c549240549ce2a483531f6e480a8b6c56722d949c60918166a4df1f0c7395159862e152c3fa8f8502ae45647c9526d835a4122935c54f08ae1612934c307069d472e1c6855d2395499e2a291c8a49b152492652658ace15d2931c5630a7e15d2930cf830f39497e2ba925d87a21e7a7d6c4db1f59496e1999152a4b31c243c85257861644fa92ac54b02b1494e0398e5ea4a3014424c9174a49f19cc41b524d816a0562456c72b115910ce06c869911590bae1a5816e844b0cbc0ed834f05d60a841124423884610cc29a48878ad2119c44384bca49700cc2dd8baca493121c13c8116a48f03ec368502580b6409286fc05121bd39760358e5ca0db1744836524584f2063a921c00f205d49060e38296a47f1a8c396914aa47b0a940d5523b8e0e1e4a7f2c5c700823f9291cc0410b8e3aba816c01f20593f967658fe51d5d48561ef9214a46f2ad40888aaea46b2004116523387924852857d0110f15027604e90aea4631b042e48678a45f17cc352522d808a04aa877c5c504f243ba915c49d0e3d48a602180d28113171c02080891d5d489e2da8608a44b152c18b878aa447206c42552218ffa23d43c5521f89723b5a907c5eb11810f862e9804707c2483a90ecfe51d9517b631a85eca3e7013c8f9408d8ba6023290dc0510e390236215808c800300bc000521980ba0e8290bc36b06da0fca90ac5d3241d484e31a8feaa423174c1ee920f88560e42906c59d0cf9482e02c8084a41322ac0c652078b961dbc317520588220f1476548a58aae0c8c452520381760562900c6570cc616c28ffc5d30ba212a28fec353106320c442451fb8f0618ec29a51f9827e050c015461388aa199c2ad846d09ee0df430984a90af61bfa8fbc5670ef2052c29f8814a3eb11b427b84aaa3e70a4465851f186d60dbc21c51ef8a7646628f6c6610caa16c28f5c7010e2616c28f4c56723b2479e1e88574a3c3076c06f91e0a3cb167c2c9871ea3c70fdc1f785f12025221e22587bf110d478619c8824a3bf031c01551dd8cce11028edc53f2391476619b919ea3af14fc8e48ff50ae947562b291d38a7e47247fa8576a3a315e48e7c0ed239b1f8c45446138c260e8c1f651cb8bae40ec1c981fd8196059a0fcc1fd05b607e28e4c313016605628e3c46108791ae67978e0307723d02046c6b9011947162ac870723870ca43c951c1901214d28cdc55f233546fe183919c996317640d14ca188ce20f234ec69d2379323e6588ca1057a323a658c2bf057232c28dec3491fd546ee7bd879e904b1a4c41251b98a7a21428dbc1db11cd46d623a8104a3670c747fd51b183b6193405d81faa25f08a4897844ea2b3041c8ac51af8a8e1e2a420c77904b221043cf51ad8da611da8d5c6d5224946a620c851d0ae1469e345879ca34b208411451a38a7213a42b851a18bb217543cb519f8ace1e7a8cec1db03f5466e1948ffa914f151c453519987f610628cbc133232b119c26f84bea3271c243c951918666463e344856d11ed06de0db9048a31b1ecc447518b8cca19642d851898ad61e7a8c3c3330f3d46163498eaaa2c315b48b0518391ea44ea8c0c3110de21e228a7c8f70d6214748a788c4a2d30c9c8b4517f83260a4a8bec68b0f4145ee1fc883ca2f3097414b51779f3e1e228bac5d3072545ce7da8788a2e306c415a516f9f3e1e2a8b6c68911ed45ae89484129fb70c447ed8788a2d315448a851678bae0e428b2d007089d458e7c187a090ff1ff443f51618d121e828afc1930529457646386b2a2b711b426b51598db20a5a8abc3fb089d45560838298a2a71a2c47b4c9d8dca1b9c64e51518cd23fea47bc8f70f41453e43384189fa717cc7e9514d89c615e28a5c5f9075145264398448a28f15b41fd9140a28b1a4c3d04fdb9fb609f28a1c8fb1f0a21428a0c7a110e6113a89fc5430dca1e2289ec56d226d44ee3728f92907720ec480513990fa123289bc3370f3d44d612c8838a25b44b420a5133861a150405d91318222056a897c82910ed44b643487f891132224480512b8bf2418a894c84311e53e26202853491e323c4764c869083137be250867e9bc7))) (q (q (ReplayFast.packedGroup 6 0x1a6e35d81d707ca1772102d0e302ee4b5406c869906961dfc18f8301040a07940f18fc1257e22c4366869b0b32199430e81a10e2e0a4c35f811b02c2048421e802b080a4be295fc31f03fe0a5234dd2bf0b621c642ac8fb0840b0c7c102869aa5ab4c1496a80d8a5af083414c52d58d321a5413082fb06961dfc18f8fc10e964b54989902d0b62009496b80e71d194b5634c869504c20d2c3bf831f1f82059406480c523823ec48fc84c50b62462c175861d03421afc96a50e386961dfc18f8fc10e4a03640bb86950d32438c95f870d086600a497350e386961c943bf831f1f820bec12f92e70e1a06848719312a5cf1cb406c86990d2a0d2c81692e7029205ba989c31f0cca068410c52e781b21a6434a8433205a4b9a8e0c165019e470296ed2dd01b14c3638c8296a5bb4c3496e8176a623076c9109292a5bb1a6434a872f068a09743bf83211f820c0486e81eb004a028c053816f028a4b7485a861d0d7e066c96585d726014b76285849525b94c3634c8695068a0974185877f063e3f040bb8739257e1b64458930d261f23d43e18e7316cd4c363a083450efe0c7c7e086990d2a1cbc3c487870a6e190c7d890b50c3a06841c1850b0d7e4b2a985c11b024200aa984c71905314c169828be2a60f21a48cc5305857a2e42961cfb706a9485e2aa9216a5830df421e5045864241123d2c42f0d3a2f9a33dc5470c9e4aba217cb7d17ce19ec21780d90f4a095418592eb25860d523d2c7a50efe095412e831f25820c0295fc31f052a0a5c0d081611f6216c2217cbe7085e036295dc12502ed397e0048e5f00e60baa84dc593213510be5f38b7d04fe19ec2174077847a397c03b816e91cb46bc62192bf11c945de36c870f0f12150c678442f885e1884386872f04aa4bac18581a106aa211c7c292bb186319c4948442f84aa18b41a58725085e1dcc282872d0be60d2c392831f0efe1a940f2863b02ee0c0412f84770a6a058421ac193053110be39685f3063e1dfc7e0830b0db21c3c3b2842f0b6227ec7d88e730a6e45da217c31f0efe18d40f2863b060230c412f828708ee086429a8435085e4b2a33dc67b01b22f9a0d7c1af0122075a980c2fb05e20a52853c0e30055397607281af047d311636c870f188919ee5f38b7d04fe0d24350867b1cba4c042cb85990b364c1c853874b261217542e48299047208dc0eb80930efe05dc0b7816126094c260cd86252521429e1a48231214d4c1e2cd85990b2e1a841a4877f0bb2172c11c82370462075c04990a70e9605dc0b7855d260b47e42698fbea14f1dfc12e90a6a6031a7c350868104820d243bf930104c208c48534c458f0e1e243258543188939765f38b7d04fe397204ec09d20ed4c0e197835493c3277c4f085b09cbb1a7c12093030cee17442ea85c90ee60a6427f872f047208dc0eb8e5d05d54c0e1a487250cf61a7c350868104824c04310870d03364a42980c30b0efe4bfc98085b113c23ec432585371da14c064ef8fc1251a0c844d952ff952e2a642d8467b8d02090433d845f061633ac47c8f5b0c96310a675cceb11ce3122618c45f259630c41ca52fd84be00aa97dd15d10954be63bf853508ee0e9426283ec84ff09fc5d152f78aaa0df494c84a8a44346943f94b1f862a152c910929284ff2f9c5be8b1f25da09fa97ac55d02cd4bce190855d1f823ec42d882610da60c049778534a5631b6414d50b58e7e4ac2625c1e7005530c6965800f008e404c1fa4c198f822132472cce7114e311213fc30b17ce2df458f824f056e1a7416382d125d60d3c42387f51f0a30c422a827f18320df421e80ab24aa2cd213fcc3108aa0b1c0e782d10c56312c1a5855d23e20c843bf8fc1216a09fc18092ef087e239406381eaa5df0ffc20081ea84ff0bec880827ea16b17e439e83f1216a0fd2472c59d0b4a23943a584c5099e0fd2625cc3108aa15748f883210c561dfc34a869925ea0d2c7e0827f060130c618582b7058e4bac1a788470fea0b446768c4b25de304c9498c30989718ac1a58c4b01b11fa606a874d0fd205ba625c77f0d2a1a649794c1998964a4c60c4c2183ce08fa60ccc2124ae3062870cfc121c20c0297ad0dd03d6029c21f427f850609fc13092910b614bce1908fc1024a15640b38fb121ba0c0413f8261070616c2975c33125d530c61858c3118860cbc977911699db312c473835719da339c4238f8524ad312e1858c4b186231141978fb524ad4bc67db8356a5df3e143fa88a7249a2fda976c6bb01b14bae1978c60a5d340b42d892e7804a039a972c26106010e0e1c187170bb94b8e60c924d19cd4b862cb85930e954b7e944829aa5bb15640b352db86023f040f285b0a5b340b407352d781be27ea96ad04325aa01d41fa52d580d2410a969c04d07294b460108148a59f1b4c2d852cd80d20baa58fcb1f17454b2e1fb83ed00de404a950d2a10d614b1e1cb83ec963f0b449638b1f04a9485e1be8438963f0b1c3bf8349039e074406c8231047205bc86383b10be63f0418082610e9613341f9921707ea2c7c1bf845ea593028c0f552c786160adc1ab92c3908e3e1496152c5a45e0362961cbe3257244fc5e692978aaa4a5a960c5f303ca1a9295fc5430c961e2a95ec12502cd4aee18592b997c24ade8d78bc0a56b1a842d852b384fe0862958c7390b614abe05b9198a503) (ReplayFast.packedGroup 6 0x411414c8261251520960928c7a86f315b441241a782ee1e740d3832306f222943c887930ab6094c5fd88b72426428c31a867903360a5412e825f1cbe48b40eb4bfb9856069c1bc83230f26156c6098253183e14dc3c8864317f630943ce8bf7016e453a624c55b189130ae61581769893199c3cb4c2b8f3a30ac5b381a706460de445287910f26190c29b855b1f02312462180b51f3a313c45b92130c6a428c083867902aa066c3fc82950fbe0974078807f1cbe075a7cec0b5229d30ae0d3832306f222943c893230c8630ac9b98f81862602cc0ed92e318f309fc0fd4c2b86f2069c19187930a6e1e443219323114a1e746158c7901664b8c724d3070ff133ee19c9260834f069c59a4c8597f647746124c2386660d520d3cc2302ed06960d381a52319308e5f28b6706320de418b93730166076c94987f9103607d40c4829504ba308a641c1db03e931ee27c8f8c9847052c3bb831726e602cc0ed92930fe61fe440d81f503120a5412b8839066a2e424fdc569200e22042278523097d0de61bc8176936b3e7c7c943798f3a0c64611877d0e021c4c642833f01b23f042f989fb136a2fdc1bc91eb106e1a5406b8c1308be392460f49fb990a308c06c85f30d020c6419f877d1f821c4c38087150e121e744fd8c7b169e076c9b5882101be48bc114863d066a43045c84c7b81b217cc3be8319067e3f0434a897f23d527ee38987010e2a0c643ce89fb185631ec1bc91eb0166151493388370d2a1fe463c8c8310d219348cc4c85966a308c38a879d16ce037c5a7825303b62f345f38be124ce0ce4345922098471e74642825319f6308c5fb8c1f01be1a347ce4cfb990a094c9b980b326e233ec06f91df200e1a347c088eca6eb155421c5371a6e24dce3ce8b4ea6e31b6434d536f828a05ba9b6c5f90e8d32ee19a833919754dae40b87f3062602cc97181fb0c8620da971c31324ce4b8a9b3c5fb0e8d4d863fd8900a3bf1f6c07647ad8f5a022a34dc69b2525321636c879d190a2fec34d91dea6671a5499951298a6214b4255479d8f3a4d9c8e182410f3a4d9c18f855f22520a340b38213233544a63ce87130e021c54384936703261df418f912904ba0a4c95c811b12fe0d0c6789033218144a63ce91290e124c14127936716ce4d840b680df1d194da606f80eca6cf09340bb514f86721a2c8a7531f86124c7a9b2c05b218545062b69140a6531df406c85f32651469e19a91a6a6c716842d386a2a6c30c7c927877d0abe470c8cd865d04261ed4144816682ab02d40aa535f862e49329aec3171f414d6e1db8dfca6b3097415a52cd80d64b329a0c31726814c3e055930ea62b0c5c2a59314a52b156494a5357860214cc054532fa65e38ca9aac5ef0e8d460e18b8fa10ffa460a9a9c4770a694d461428300a69f4214821530f8ff6495295cc31f033e0484149517180d605223cec79d225309345d1503b8fc623327ccc013029133e6022829899e305048b8479d869a1e745f24ce7890e1e2265cd29f11e922467bf8be08f3b0904185824f02ee0c7c448833306aa21144238f8519e20adc0c982d1058e3dfc4178f8306660c2c3bb8c831972339c89b81250a2614843ce878922521b6441c8257053533c60bb824f061622441998355108e3e140c98f9899cf33e492b8cf09123093c0bb831f04d601dc0c992b904ba0b1c4488293024a0c2c98786d90f121e1c29b85470a86190c67380cf20754ae60c9824f061605dc97592b9056e0d544238f851f314d3609982eaa5734bac127830b069e211c7c2817725720b449a652b9a5d6093c185834f108e3e140c981771f334ae4067855d252a2f342a1878b0f12190c36c93011f314d361858be32572495c2ae929517994d2e1a38fa2a6930ccc9a3c355268b21149a1cf8322894af62ac92bca66b097497c9334a6833e847c992b1820e4ac299fc107266d4cf61858788a6771c248e153398cd2496299bc0ab02a54cd642e878325054cce32b91008f631ec40fa53318be61d3a997c0e91bed484e14c82970baa0bd49098678a65b1c340cd82988867036434a8432a5bb46fc183881925b94cae961924ca6533ec4098532783320a4a341c1dd0d0608a2992c2f704314c8e3338836a6430c24926531f8a8a056298ecf7f197145162b69144a63718b43b953198a5214bc2205317830e4bf298ac78b1f9e4952989c78303ca0c0297cc31f03421c3414a4c19983203ba97ac0cf25e94b9e11582a5069d4b764238354a5ab06843868298a57f03b43e0881ca3bf30ac9498bfa9cef02ac73b512985d2087c153511584be3e8a871c54b062e1a6c0ab50a781ca429a676cefd1dbe0a9478d467b914e44a433d47e9824207f23d8c18905251e9606f854b11d91a6e7e78f92885f46fc13fc81b0ff1081622a866b0d8d01de0bb8be716fa09fc21787a525ba081403b80d887071b643c440778d364c141c1832106961dfc34a8077060207ac00c80210146029c3d8816e870715742ac8cec80ef09841a580770d321a5434d93050efe1fa4871861d03361aec35f838319da0dfc21e50e386423f044f092f30b62239c53047e984be09841908fc102ca3ec42d8861d0336075c049809123be1fa234dc32106961dfc06c86950d36008412f91148d370d2c06c80770e4a189c3bf83211f824b9c386877303361a6a435c86b1099)) (q (ReplayFast.packedGroup 6 0xc743f987f91072206c13681fb03ea190c13888372366035c2ab812d1c354d36189814b0fea20643d48153264f09c40fa531d8db231ea468c2e311a14c1697582eaa5e70afc5f14c25862e3092115c22b02ed4bae11c82548f6f11c4237826884770cbc93440a3860208ec051422b84562f92174c7f30ff220e440d826d85d209b40fa47a58d024a6a115c24704562cd2086c109021a1eda115cb4f0f4a2d9a113c22b05c6089a960c45525814ade9a2852f1ce94ad63fe88f51f754a167c18be7228b0ce48a2524181b208e49a682a8a3fb0e1c2ee513da3fa22527ccc70b0df6069a7b5cfa11dce3c0613c8f9299e30c3c2a2811102ad33461978352999f4d7c7e791ae995f164c38d4c39866e4582612c7f51f0a3e8413b8f92952f172c38d49b5861623de4da834e91cb1fdc13e488b8e1616c237bc023002a034a379c37106d612a22c4c6f70b121bca3d8ce2f1be603a4744479d866645820fbc30703ed07e6920829a834f1a7c95a40b19e023e6406a4077a27a01dc191877d034e0d1c7e091c3253a1c24058825d058e313c93681ad028a04f48228169152d02c63ce81a700ee4dcc89e824906461df41a38fc1253a470c384919b0c86157c45287130f62086c13588e506ae211c4258819118e23dc3f48b4f03f2059c1468289023647cc719830111163dac773823101623bd47468f250bd2017c0d4880d17c21ad472d8a3d8b76063a0fcc4070c8609ac055815d086210dc0fc921d03b20c041418eb3184a3c2401e83b30b8e33c247bc67908be42041418f1a8f630d1c61c8a3d19a2333c344856d11ee1ac417182d7066e2314657881904ba0b1c627926d027a41143d89326a43b0c1c0fd51b5865e15b48dd8356a27b4dcc0bb50c7801e04aa855c297009e0a527b5cfb1214d3c0600c800f01a930962888c251e213aa6012801701a133ae19187150aae1e5a625c389024e405a621c555088214bc2584c2597c62f342758bb298433edc93448e5a60a2e8a03bcbe500ee0b1c90e90c7034e01dc12e81b711ca48741a08177035a49b48228169028a04f45308a97952e2a662d685a30e892a5e54b87450b56312c8894a978b4217cc610802a91cb48748638077059248740d3825d0f3a05dc936824902d20b241a0825d035a1ca4399908111ca0a5414b92eb0302066c2ea81610b6227847d8864b1b852396164834104ba1ca43999081053e4bfc38687650ec623944f0864b1b863c8c7b58f011eca3aa47e0805f214a22c479c4a618efe42ac06c48e595322a5c941407797ca4dcc0bb81a700ee23945d1830b260a0d5c4238f8514c230945f38c43263930963f48407068e0c843bf80d91f82309497982310d420bac9bb911323f21d2a621d37300ee2e8c9828357108a3e0c89e8be694c30c2c3ce92b719d5239612481a680ef2e449b9817705a2069c124832117460c2c1978355108e20647c2879d14c22394203834704d6310c5f380770efe1cb406c8fc1184a1cac34f8bfb115a14243118772988705dc185832f06aa211c40c8f850f3a298447288451f0646d40d348e586160c843ce8ceb11ca46bc95e8125188602ac14c864b25094bce1a38321045e4bca8dad27b23694bce9798300a36b1fa44bf897b17ae46d40b491f926ef079c063901c8f0f03540b341f183e21e1a8aac6d922a94dce12381a6a43b05c40d3824b243944de199856d06a63dec89b537186163dfa8dac34702de039407187e925e600ac08d91b4a6d716942ce874aa6af13dc236934586fa405a993c02b214e079c9ab41b7828206da97fc5d10ced4bce12f82fd030e101c3f48c25214d17562ea8676a5d7420414a819b25fd4b963869282a1031e0c840521da6e62cd49468be0a3bf11b427b855506fa12a28c6c141027a00aa889c78125c90126024804b0531411e191919299e348740c748d78aaa235a5fbd04717ee02d462140a38146444a0d3c1a70efa0c8c8c68cf123bd4b8e7e0929d8abe466c994863501b149862ad88370cb64ca2823c0b3208d484e0b88ba2834f069c1638be5231a05c49099260a5174b3404a47e98aba0c843f45261834e0adc1908b6717462f8c18592eb069e211c4258f850fbe495c5e692bd244702ac9b4521385a2069a8efc79d16ce2d3c8ee8be6a31b442c0d351778d9a3f5438c50dd911212ea822c32102424c9a7ced17d17c131361838354988b1c548224a61988a45da52eca5d14c200aa612cfb10aba2982412c70f0ab220920d3c1a7064231343bf8c2519e3157c8cd834b01b23f0431a9328984b30943ce8255184a33c4626877f0f321e740d3832104d60d2c06c86950d324dcc86e8e5f17ca01dc7ce855d25e6187c0cd81d7259a1fa404a50dd81b21a6434a83210efe0d2c7e0825d0e821ce418090dd03d64af40108025014e11dc2d8853502c2430614985d9052d3e765b381db06621a0494d8307104620649408bc0989b2f9c3ce8c2504aa069c1908c4d264633c419991c32336190c452855f0f3a3e745b38b4f1782076c1839269016e488c0fd4f9d8caa1c0438485d10efa25fc982834321823f040f591ed0146029c0d9936f094a4d62678cc25174531365f38b670f3a30948ee8339187233c46264f818672037c349856d07f644ba3d8c321015605743d84cf1a68a39ca627c34319e130ae12e929c984b05c40d34bfb824a) (q (ReplayFast.packedGroup 6 0x136c5ee53b59fe21e22607c53f0a7614e4607539980a64e62939c31324e54ece19191eb0f2d497e2b3925ea6a7097c17e826126a54ec61909317052e0a540c0930aa75f157421c53ad89da2b1a9d5c391002a16c29d4c25d068a0ad284fc25f213d48362c9920c982b14f429f853b182942fe85f8ac6a5b70c7c96d4c1b8a7a14fc29c8c1aa74f3cfc7a883bf1c014e962e9838ca5a7174c96953a3854a398a9d0c4e916614e4e9c984e309d22f2a86cc77f04ba43629cfc5630ae94e6e031923ca7330c7c026805125bd4e4e5ed84db17a14e3617d82f105354d3e2b78176a65b0c1c18589e4a5fb0c847e092fd06013e7e7cf835699730c2c65c933c9f6b495c1858fb499d314f429d853919d14c365cf84e9174d430614b86cd21824c3297ac8750af1237646e92e3910212ea968cac7057a2ada56ec30706162b72745cc1906ad38c62b184ba9beb3a2c6fa80e91c61222e00c92d08df71bec4455261a4fa3edc626524f8696498240ec5571039205e05d864d102d27864f0816ea413155c37f8792a2471bac47250258db2493a7eec5c91fb93f9e350874a888740947f384429e43176438d4c139d4e3a343ab8eac93c303fc18048918042098c891480985a24cb2251c5590955126e1a5877f06524b8a158c72f0e5a0522115c22b11220d2c15883250482036403b849b13c20bac917913d2625126e115889106960ac4192824101b2126c1559398893722443bf822b01b20d2c158824100ee4e6c4048c13064a278417585f31e42128c0dd8195041e07fc15a82631e3648bc22f863b0aba4bd424d84408947090490482b505f6128a904c24103624d3a790c22b019e4e324f0c32513c1202644882b104821cbc03b822b064a03642f9834b0efe3c841758809241248bc842863d04314826397877f069609040ff8301227b4dbc9c94809819e20240b290790a6a040e08193929e432244158824101b20d2c115832500ee278607f939885634e6c448834b01b2095403b823902de44f460982b110cb0abc16a42b191220d2c9cd825501b208e40b7807701fe2984115886513c103fe15880fe93c3058c997486591224e6c12a834b01b208e40b783b1046e086c03b822b039221944f080ff14c20ca40b18fdd1dce3bd47198f0f1e46482489349e191220d2c06c939b04aa08e40b7869f0be608ac39c82b113c2298419481631fba3b9c71981f31e4521960e988910696036411c816f076208dc10d85f30b2e4e7c3a584b5099a3c7c7468ef51e423c3c1dd805f0bca21929cfc8910696036411c816f04563c6c2cd859908c2117c0499377231944f6448939b04aa0d2c06c823902de04cc03b872f01fe29841818ba317220cbc89e8b7ca65f4cbc746539d865e44f29cdc17104551f9600887e4a7334c4c91752cf9f624b3c29a53978cde1c143c85395a14e48ba930c77f1f82498207fc0ff27271b54134537d8ada037c9be5131861e151489853918aae12a2138c30b057246047cf88ea84df052c138826f02b54e3e19292f4a71b117c78d538b860a3dfa938c559064a0324938538984b22392909c31d1f39304e6098b7ca31f0c1413e489197ce08ac448921306662f848cd8643231d4e1e10982549123484c5f2830b11214e16185878aa7071c9c398918a9d9b17e4766538183b60c343d4537f8a8e21429bec69322ad41c62cf9070a49f041c13e5213a42608aa418c327249d0a9e12c832f19a220c4153537b864e1be43c94fa1864e0c02780cf011f4144f615c913ca68715542209343087d47f62eb871e8e171c2c8fe48e5861e239467846878d0e180630086b28f6f1edc1805379814a1012995c34b0efe3f049958ffaa6e71b449b7c0210036039a9a6c07520854d0e1be8460a65719749944823a09612b2290c229225e208c29087a8a63b155429a8425096144d619a9134999f0c5c667427b84b209ea979c3091efd48ee3c08267060104ee2d185a90d4504de1828cba800b04ec0028136a4070c24995519d9f423e4c083931ca1eb33c47e79180a1d33094427422b845605da7cec557247508ae126822a91cb04444724ea981ce05ba70dc5e5218533ee19c934299770ccc654c2bf06a5329e333878e994721147c191888fc31f841ab4c8797ee22b2642c36b06de3aa487a4c5b884612a25fbc55b17ed307e22f8e4a98274bcc5d1422b82ee091c1154c018d9a1d1a5fbc66d0e0a1e3a374c55b106e1e4c32d866d21d11b7e36f86e90b212076383878e8fcb003c073422b845605da174c0db05970d0c9b7426f84e609bc3f281f484e30c34174422b969e094c115426d81be23b2115c07704560c74136877d067a3f049308bf7059630046538c5b04e2328c1898817a33a09fc90142cb96ce0c3419e822b04da0c743be8fc124c22fdc0ed8817183e304c16581fb103a1f04630c0df2559205e0ed830d067a0c743be8fc124c22fdc5f08bc10c9a31e4901426d969e094c1368c848597190c3268837182509b61368b67059601dc5be8be703b602cc3bc8be1269a1a2c47d87a10a26472467d87f2859732ec6308337190d09b6115826d17ce0ce45b3426d81660c4c18e807704da329c6548c5b0d16076c13881fb102e20747c187fb2392144c3d042718c86193441b8ca284db2f9c1658b670ef202cc189814b00ee076c9a688fb04da47242898f9c84db) (ReplayFast.packedGroup 6 0x3bf40e288571db100360058769001a074c76c400d8ec6002c0068f5f010a0ecc8458edf00ae188c2f787511dda0604887811508f202fc13b8ebd07520dac393809b0b6102fe15282c1106602fc354858a810b015c00583b321163b7c15286230ea209d42e28085072611e416080bf906a20cc46986a92895026e1ff8498810b00b4731400d9b56002e1b586290766188c2f79107001643fc042800d05f20bcc3c082ff0f0634d491f85b12756372c0c08183085608646ab8d6b047e370c0f98223139500361d9800b001a002c1d985ef248502160059107010a215c7164085a20e015c1d9800b2116389c3b18e571a521d44152800d005a014c7318e28801b188c3b185ef07260e44214841d0932514a005c1d30ed21d8c02b91071dea002c10e802f001a3064406400d80161da4883821d0ea21d8c02b81c1001a00bc05f805b1dea0ecc8878e8d2206398c40382a50f9a0214074809b077a3c8c3e9409b9a323b82006c00b0ed2441c10e87510ec6015c0e080bf1dea11e42c38107005e016c0bd81cb1d1a09d42e291031cc61ffc40282a105460a9411988d5058a162437a87770616163c3648355108a03dc006814f013620e22c3c479005e1da43b18ef500ae1d443ea82771a2e161c2c686f511b21ee44014d17805e016c87b8e81077a3b7468b808501d23c8e0b48e9c9d0300bc7708d17010a03a468cc1691d4d345e01787c91833396c401d10303963a323eacebf077a3aea10ece4f077a390a05fceff077a3bea005c7690ec63bd43a8862300ae18a40e09107076638246ec8df11bfe072c74682750b8a00e4740818f05420a8c3ff8803100a1aa43ea90050466235489382c508ba00e468c8d17080e10ac70681f30016026410e80c306124472005c42b1c1a07cc20e84071a36002c6ef805109320e4a005c039090e49142c4800b1ce6306405f4e819d02414277acf691c220ef47a74ed99c0a3d541de8f429d1b37b477783bd1dd50f361e68f4290c309cc13a8ec08fa73d3c77d93a31db91f3e79583c31e8d13c62788e0907723cd2278c3b5077a37ea1e6cf55072e51320c6d42b1ddd021e01c82750321015e04383b30f9e1dac3b18f270ed23c7c311805700a2014c02680471d663b9c6fb8827077a201c78787cd21160f348af8ed880af074c6fb83bd1e363c3c884923321fe38cc1e68f231d1a00bc02b80850f92396c0c69454810f1dac04381d31bed021e3b587cf0ed23c7c7928ed9010e3c3c25c87631e4e188c3a881c11dea40ac430888d09e218b4a1e40878ed61f3c043944f079b01fc99790ff1e35021e3b587cf0ec63c9476c83cd28a243f420380590c463c6c884923321fe38cc7918e8d005e026404387c90fa602fc0f9945583963b9aa29cc7b07515146793805100a60a647598ee704f22dd2a1ec479090e0e4c0288eb29e4b1f3c3b58f251e1e0f348454f258ed6070477a87cf0ed650f43e487c71cb61aa47928e33289f441c78d4f258ed6449c10d81691d1a111c79285ed03963c8c0c68ee6a87b017478d91071c6600bc04547cf8ed63c243b48f1f0ec63c9c0e98df720d6216c3e78035287a07048488ef4a05717ac815543d8ed63c243b48f1f0bde0ecca1e544d9e620ed47a1544b8dea163487b54498bce1eaaa23c04103215116037903ea8874b0c7b85441866615ac8ddd1bb279150fe3fa935ca87b0ed41e18df720c63c3aa1dc54d095150e677d83b51ded50de297852b095150d65e18b5101762cdaa19c56724b950c62aa84a8a85f43d45d7542d9dda3d7c13a8f1aa18f006c863542b9dd60ed47745429863a1e427c6c54d09ea3e3296fc31f03264b7a959c31f05f64aca8ffc54b0ae23fc47c950b7a3fe19d43c190b6a84f159c2bb889d284b3e0c8c348e191c24cf2a11c30b0c9645bc62653e98e124fa2a10c68906b2507e358941d918e228aa0dc6671039506615f93de990f207432d8c86a82f0c749915415a5ea2132a09c53f155d50461a6934ea81f17c41d4540d8af21e5465d540ba28a50261e88578a80f0af49efd3df2299501633687110f2d32a61828ca8a807158c2718574a8030c3c0ab53978672497a94ec329253905562a481549cbb0d1c72e50938066424a61dc30918754a8e1939396a3c307a49514827807a4782112c8270449202e033880a90830cdc42050af8a7a42ba62ec33718b94fde18493f6a2c7159c8b18574a7ff0ccc198832f18c942c627690b0a7fb0c543c453fb8a7a14fc4e153f98626056261dc31318754fde8658158a7a317349e853f59362270c37289bca7e73f3c4534c5598aa4d7c5fc53f18032003c06845fd8bfa16c29f7c4ad09561c5c0268390a7db2fc42768bbaa5a710dc96953c3a7862aea9e2d3c515754e669cc838ea7d714bc29584aca7d30c8c3cb525da4ba15da8b1d16311394f9e2b39186a7cb0bd41768294a7c7159c1998e6ca7c315e49efc79506ad4f76010801301a94f6e2af8796a7b30fc41b5837f0b614f5e19987a298770c5c61d52bd86424af29d6d3ad1575427e238909ea7ab0f1479653d38a7e23b29e8c04d07254f3e2b38576a79b0c240ac4c778a7614e463b53cb8a7a14e454353c98616308a9e3d10f08794f162738abe809301243a653c389c22b029e0c53923d14efe2e68392a77b14f429c8ccaa7772e7c26d8ba0a7730ccc65c53b797a6))))) (q (q (q (ReplayFast.packedGroup 6 0x41441d0829f2129125e1df805d0d16177c3bf84970e9a2eb40458e710b6a1f3410d88b90c1a1ab434686a710691d360188d3c892f1a2c2ef8053092e00c4407820d085a1d3469585f3088e350a24bc3bf00ba1dfc5d6808b1ce216d43e688b90c1a1a3410d86ad092e20d61108dbe89130efc02e83970d16177c2ed80530bfe07243c0877d072a443c38c872107ea11543a8826b03260a44216842b101e20cc0458e710f96086c119848904a920ce6b285b517591fc66b587d50f9e1a2c2ed8d7f00061e043be85f30fe21274401c7650e311fc634585df05e60bf43f881f90b82083c1068803101e0efc02e808b1ce21f3445c90830d1a489c6e0480f805e00c468f48039b8a446c6a147f1877e03e424f910f07ba368c6d284470b6e1d54699807110151f560e48d1a8f9f1f3c6ce47d3878e4242303cc750d1231ca001c1c905f20bf415a81cb0006341c6ac8d751a92016c2f287d30faa35b43f885b90f021dfc7ef860b0d5a1d441108fcd0c0e35da3f8c8b90f9a162a3eac1c91a0e072c6ba87d30bca1e0c299852d03020dac2ed8ecd1ade1f5445988b91d861f3485d8d73000235c44678d228fab1a2c2f98d7903020dac29687830a66176c7668d6f00a6072468381cb1aea1f4c2f287810efa1fc46bd87d50326083c7908d770ea241d23f8c5e50b6e23243048d731ae21abc9088d768fab17040c0836b0a5a1e0c29985db1d9a35bc179877d05fa47cc69c8031243e35cc3b2849d21811f4e1e283bf1ada35bc3e7c5f90d15181e3578d788bab00bc2da920489e3104476542218f061df410785d48007072c17e82f9056a07243c0877f000608846888d051a06179484b85f90d521a2c3a787471166342426487511d06343a110c36d0f0614cc3c0852d0efe06041108d631a8e01642fc8ecd0d161d3c2ec8d5b099235a42c58d6109e21f22110c5f90441162e1e290cc8443016c1b687830f021dfc0c0868b0b6216cc2ec82210b161d3c26485e500b61e043bf87470ea248f43058d4b1aa6353c27888b48b1708843c0877f1b1236ec3a78035011613243e48dad09e33fe483542218f021dfc1108d890e9e0f0c2648dac84431e043bf83c7078a361c10fc4c90e9d000e0e582fd05f20ad40e487810efe087c34580030fa6162c3e7874f0b1e12d411083bf078a360a110c1c90c0e342a001cde10f021dfc27880031a22341468482a50e8e16e43a881aa800713c4001822089e31e043bf8d511a9a352c2c7874f0e8e12d43a883a120de13c2001c2a5000622bc84b8d9680071e043bf880f10221fc43e68003096a1d3a110c7810efe358c6ae8d5b0e8e16e401a87511759087e0e48de103960bf417c82b50efe177c10f8d631a0a351c6ae83bf04421f1c3e68ec311720e8485d9083096a35846b487650e9108861df80010116348401a8031041a356c69b91f31ad2420c4598d5f1d86233c85d8d60843f17cc0e48de105fa0be415a821f054a355210fc5df0396072429890c3101e20443f887cd10c6087c25a84d70faa365c6a68d0b118234ec00183b3078a08846c147d583920e841d98607077e35442c588c1221e127c6a04607876607246888d03076e23046848d010443127c887421f8bbe430c35488b3101e08cc2c981cb03921e0c3be877f0e921d446ce821f043609041248677044220cc6888d151a2616d435786068443177c0e482211a2241d468942218b26177c73882210581087e3bf87490ea2177c86186a91166204443187cd101e08cc3f88593039607246aa821f0d5a093c3ea88331a2213c41dd86071a12200c68685b500a64844689483383920efc160858b04d617023eac1c90c1a3444160808b044309ac01681a2843f1dfc3a4821f076640ac2b4822118c631941bcc6891b9508861d987510efe2e643498db90c1a41d492d82c2843f1dfc3a487510efa20cc10f8d151b720efc00182c31966510465a421f8efe088c10f822106f21f5465a48338faa317a401cdad077e343a3eacdbd077e346a3e9cd051aba0ee46ad47cf8f9e343c6ca83b91b0d1f3e3e78d09077a360a3e7c3b50786342a37ac4cb1bc51b262f986aa8d171e0c3c0818106d6176c2d8458f8bc617946ae458b9b2e36241dc8d108afb15f426145898bae3e322c3c649215d13c62dc83b720a913be142912487b7179430542c584ee0272151c3330a7a497a150c4e90a72499210ec68b0f45073618a864b215d063619185512325044e15e8cd081ef00f42e28190807f03cc01f8112810b0c7c7d193130d49002e02b87630ed21d441d986290016021407b81cd038a3bf477b8f051dfe3b942e184832872010488183db100a201c25a888d06ea13bc1bd856f080e118a07bc7690016021407b81c11dfe0f0c6f8414f89e21f3c6ff40f783823bda04dc801220502163a887690ec6015c00583b3010a3cf40e981cb09e237ec7748f2b0066422c73182a51db502163a887690ec6015c005808507660f0c1da809b2116074c6ff409b81ee072c04d40f78ea21da43b18057001602141da83c31e9e3d7ca228e1081371d443b4876300ae002c04283b50906026c0c68edd04ea02fa04dc7510ed21d8c02b800b010a120c1e1809b04ea02fc0e98de481370ecc2f790631bd902161d98f351ed2074c2788e091e8e00d48458ee1054a398c006c1cb1ddd002e3b4800b001a) (ReplayFast.packedGroup 6 0x139c2bc889f1f0a227418b913f1f0616bc2d385a10b3216ac8a292e90052007c4c5899909030d2c158816e813b027406e897e87d711fc41e40dd81ba0fa62c1857f1b563ec206ec967106603741f48151002e009406984810b86200c1f545c38b023d52240c3e90902200c6db8fb08903005c0a8802512ce20cc06980dd07d7295c49383eb016a116472543eb924e333c53e439f86da0dac22c862b07d903764b380dd0a0223021b0c36b06e2405c46788d281bb25fc04ec54b06b20fac4b683e912ce0d841b5889d113e228c80387f51f0a2354463935d24aa3e4c9128107015613c436c85c30c86214c42d8c43087a241422a8a7d124e4a3432280ad0aca2774240809d0dc64b7c508409d8b8602743d5810d0d0a03741cf8450890329f448283610db61eac342860087d70fa41f5889f081b1fd47c29255082248921f5c54b06b10fa61f487f112ce0c5c2a58029003e005c1b58025090210341f5889f06b2297449583fb249a236605a912c881b120420687f1062e152c53c8a570aca15dc44f87f5249a249a240c40d0fe2259c2a58371090223647c988f30ff621d49ae8107268a0d6453c48d9881a120436c897311a71554379448192ce10341f4850512e5103665687f112ce152c87a840d08aa285c2b28577113e1fd47c2935d24aa3e4c912810701561b643218953130a242c94692df1289103623c87f10a9605440a587850eee158446985650aee227444f87f51f0a4d7492a8f93244a120441e840d12d9234e1f487f112ce0dac1b88c8f142e43d453c88d30de50fae28288d887d31fc42a5897f07d249543fa8cb487d31fc44bf83e901560fac1b5854b0aca15dc44f8f8518be48921f5c0b5125e1fc44bf854b06b202ec05a80ab0a96227c3fa8f8526ba3e4c9128851020e1b64321891725be246a1f4c36b1b263ec41b587f112fe259c0a88a8109b20fac1f485791bf63cdc44f87f51f0a49547c9922514d61d548858f0894d7007c1b58025125e29ac07484551d222a8c87686af1e752a063f8897f0a961e142cc85ab06d63cd46598a6b0aaa1c645408f3d090e0d647fa935c94d724bc0a8801706d600940698a6b016a38f2659c36b0fe225fc2a58cb311b232d644f835899670dac79a84e912e51fc665685810fe132b61b58f309923041c9ae483388a620ca647c50712fd31d62b2857498cb0ccc1a948338a9e20ca50bc92b00ee285a631d255244a02ac62fc643087a25b260cc97309d2262a46cc7f51f0a4a9c9ae48d58fea3e149ae848b1f2523061b583710a9a2304469c4ab119f1b6408390e291830dac1b8943a90af1dfc7d8483586d60dc43fa8f8526ba3e4c08386d9096120ce1b7836b23e210ec321880f81564c52401c483090a438a3f8c36b1b263ec23eac36d06d60ef479447d38be61aec84247cf8b26167433c477580b21dd2304c5bb0c111dd6019808a8b7f0c54325853d0f1513c62df84f08e9b12ac8b384ac8d171d54731467d89723552306c6491b8517f66bf87591b791756280858489e300ec278458f84ee2de22c6cff70ae5129e3c0877f0bf60ab43a344978d1a1a4c670421f8f021dfc2fc821e83771e0c3c0836d0bf9000e0dd81c700050dde3c0877f0eda0dda244c7810efe4db21bbc5f909921d12162c5b9078a421a110c7810efe1d143a384b5053e00c2001c003039636f202ecc8f195a324415d8cc080633f2481540038faa12240018031058a017401a85b9175901761df85e31ab60174110860c80bb0efc02e85e30efe22cc3548ec30352430c1d0821b053e12d48398d8d088e05a469742c5806212240018181058a356c02d8376844341d435682211b150dde6c187810efe129c26a85f9211616cc3a783b3053e06aa162c031000616e41e282c51ff222d430583b10b1d0b160018d7f00620ddc1e285b9210e11e424b87cd1172182c1ed858d1ad21d341628d36892f00c41bb83c5092e1a2c6b490771a6d125e2dc8035078a3b2c203908708f2000c3c1877d0302013c07c812f0256066c0c9867d092e36640ae85d51a49125e3c185330a5a125a3a6c0f9009e1e0c299852d030235741b68ecd033604ba1bbc5d90f0614cc2968181092e0f142dc80350f021df46ae83db116a22e47fc87cd210e1f4c23c88031b2900c62448d7f00061e043be877f03021d443aa8dcd0bb21c647908479052244a41bb8031094e0f1484388530d5213343a48745053e177c2fc93651ab91a2e02d858a894f1e0c299852d1b06125e1b68ecc86ef16e46c94031877e017400184890ea235fc3aa8dcd0f021df479082910bb21c6423c83771a6e356c018908d210d0dde1df805d22521d642f1875102661dd43bf8d931a8a33fc26683770e9112266bf87cf0faa1fc424484970eb21d546d844979afe1f3c3ea87f10912125c1df880f0d1600bc25385b50b6e37043a69090894f00bc5d64489892e129c244468b90661a2c3be85b50b6e349c6e0820d086e4832419cd7f0bfe1f3c3ea87f1092e203c1df805d0d16177c3bf81ab07b60a7c4598ec3074212d43b98748901f1a2c407802f1a4208342e091f30be6359c2238d2d1abe10b4024480f90662eb410785b723e635a224bc3bf00ba125c6b08d370eb200c485e88330e9b1f3411088b90d5a183224bc3bf00ba1a2c2ef877f092e1d443ac8d3f0062022c3e386a91d86)) (q (ReplayFast.packedGroup 6 0x216e151899090af15bc04e902090a7190c8cd47d5813a257a3c3c30918c9158604e895f130a1e744cc4025804a03621f4c3451fd5027601288b713320fa43ea8171013a20c41218786813b15841f489bb013a20c455247d582ea25fc2b3856107d226144b69275113a3e0c8be824312951e1e0ba897f27f6234c2d789a28d47159c8be45af867208722c0c4e923d1158612883e982ea25fc0b88945127e475448543d18dca4ff21b7d1d907a2468a1b5c85109c61eea1b0cf431eba111c75140dd86721a4c06f9140804b0094014c97f07d20372012c36106d5005e0148017004a0ca42af933b09463e74097878686c30dbc125836086d7257c2c0836b0d0215844b645a78abe1c1c2d0c12f02cd16061b085af1331158629d93d686f30cdc3d1436f86c216bc2d385a10d550dae1b0836f06d60de42b086bb275d158635f836086f30d8452e858086db37ec48d8dfe86c31f5446a86a326c61dfc1b684d90d0215844bf8361146e245c429845f1eb50d862bc889f1f0a215c42d855b06f2280c04e836090b7215c29b885a8ac34d8c2b0836c90b715e444f87f51246216c488927d12d9216e4cf830910b60562488c9bb1222154a491c9a713a249f451947d5a6c61a8c3ea885692370edc70547d58b4e16643ea8678922326ec32689ae90a7214c55289e70c9a29ba46ac5a70b42091c35246a38b4e168412086a48d0b0cc41aa45618afe215a2a9d41f0af10de62a989c286db03741b6817706da03744bf83790ac24d8c00f8857137a03744bf85990b56156c2aa89b10e324fd42748f688ac303744bf85a70b4202742b089350d4a475412189e68ac303744bf868526c50de62d385a10d4615841b68029002e235448889b106f224aa40bc313102d244646a80dd0d0a25fa46ac36d0b0115861b680dd08f24d8c46a856110ad23569b180dd12fe0db4342893e91a72ab404e89c886db169c2d086a301ba1dfc1b68a3708bd0db61b6836b11aa0fbc0e983ec8fab156c33b46f38ab21bca342c5af02a215bc00b80251216215c2ad80d312da02d460f401f8052007c1a588570a6e1a14158816f02e2036c485893f11da09344a2468592be1a14396856f02ee16bc3ea877f0ade28dc22f89670b420dac31692ca8d0b246c3b480d910ae14dc39684d918ea227c7c288a30fbe4d3c2b785590a12248c099877f146e245c463889d11021a042d7836d06d62444358868511a6117c1f8807f01e207241208eed10a607cc4f348d39f5a234a491c77f146e245c1a585af0ade0db41b5816f01b6117c1f8807f01de24464918935122246ba52bc30b235d246e2d7898492230c241858305122224d499d891a94a3117c7aa44098812439a501c09d1375268e4d1809d1405293e1df8df88b5f29442d7498b8ae625ce43488a28b5f16bc52d929d14b625cc2ae885692e7293c4b948d391a62a1a4b9c85714b615642b28a570aee227c7c2898b1322495c4b947958f2a0d4a52ec8311909296ea088a5784a6257a528c029003e009434e834b05623aa2527c53d0a7629ba526c0df22ad28de2ae8fb0942f12840b34a118cce466a362c6c508c127de19386690f21278e193915090ff33c443f8490909f0afc373830b10a23f6c47a82e1109d277613480a292a70ccc4a944a38cd2466a1b8c36b06e2128a4ebc32902cd26a690381d692a70c146518cba925f0c2c8b9492b86d60dc4493c5570955245e3be855f1f6124167db815691a727dc51b94151ce510d6168843490b725b405d89448c1b3fd42bc4581927e154e04e8990890b0ccc92f43cd8d7e03621cfc89f1f0a460206ec8d5073e037448b883501b90de6452812881bb0de41e685530faa24d406e8910879b005c1bc8553004a1f5430683cd0b0a153c06985a70b3219d42a6802906d616044e18a6f150e02d471b8e45090a04ac7104581a08203744d743cd8efe0f322a9c55310ad0de62d385a10d461f541bc860d0b02294446986890aa6368c7d845818faa16041bc836d06d6074c1f7460d8faa216a1bcc5a70b421a8c2cc83790cea114c5268a510d12372c1e64379879a169c2d086a30c1a114c526837914a118362d385a10d46183442dcaa501ba05cc4dd460d86f22ab43068a748b030dac1b688d507da216c48283cd0efa160442b817502e6269c4dd89c926e2270a482c36b06da23541f68905122f1df41e6490586d60db446a83ed08a60fcc0128151245202745378935016a34a41e648d58faa259a469ca4f013a26a2460cfc724ad216e1b6836b08b20fb2429c85314ce193c4f148538c92192c4eb48358aa216123eac0170766007c04a87d490074bd447947f18e0e0dac1b893908fab0dac1b6814e8d0b296c546864915290f361b783710d090d862df899e813b02741b083e9079a1fc41b68db7076a36721e6c36d06de0dac1b883cd0d0b160429a440d9156440a1b0c361081a1f5404e868506da0dac79483c103a63d023eac09d0d0a0dac1da83bb03a63cba342c68506da0dac3ea440d90060d84206897e90670f149ad440d86d615e444f87f51f0a1034631480386c232b23eacdf9076a37f2342c3c30fa9180612e831f22fd0d861b0897e89cf4fcc93e436189ce0d8404e83b308b50d864b9855506c220d426c889f0af1170e0be817f0f51139e04e83b302a2139c230824b02ed139e4a5809d12fe) (ReplayFast.packedGroup 6 0x10447f047458e9643643a247f1809a4b4c1ca85d70f2d1f2e31b80a10809005e00b8c868f8f005c9d546ff802e4ec237dc01725b51bce00b93b28dd3005c98b46c9802e4e5234bc01725f91a2e00b92088cfb005c9854677802e1bea309c0172319182e00b93828c13005c3744607802e4b920d3c017034d17f600b8f988bf7005c5fd45f7802e429a2f1c01721c110ce00b84328b77005c99a45b1802e42d22d5c017115913ce00b918a894f005c34b4497802e4a0a244c01723f1106e00b91ec86ef005c30942d7802e4802162c01723d50b0e00b901a855b005c8194221802e402210fc0170dfd070e00b841a8263005c09841bb802e16c2015c017005506e61b29448836340bc2ce84048357127c872409d893e399a03dc53d0ace497c2ba82d72769019e023838e80b30ae46684033892e181a018c031036236f2018c0671b9601646ce809d1b6e0eec03d877f0356129c6b582210b2600cc3a4829f055e19f4018403380b236740338dcb013a36dc1dd80031aae178c03d84b52056073c0dc80331a3506ae1dd85e30006355c2dd87510ece182c6e688b51166396c76188272176111c6a28d551a6a03e41578071101605246b584b50386486468d406780b2367404e8db70776178c03d87810efe14c40338d6b0bee3dd415681c30ece1d3c68d8dcd096a486483788c880cf019c0018d570776178c2dd85f304421d441ed81ab11660a7c76186f2813b027403d876d094e35ac02c8d9d0bc6000c6ab8033077e08842c985f31b9636ac0dc90f9243106e60018d570f061df442f88631cb622e4116860903da1ab435786771b8506c60e8807a828f011c74d409d9a36073c03d405980f60adc02c8dbd00ae216c04e807b0f021df41638a971b9a2ee47e18bb6813b01ec02c8dbd06ee36dc2fc87eb0f061e04037902d1a3617341e18d9280b317e402c90631a3501668458d5500f60ddc6db80031aae00cc02c83c701161f1c354809d0ea2129c2448d6b053e386a04ec07b06ee36dc8458d550006355c01983c700b2022c3e688b90b760f6c8138d6a80f7000c6ab81471b7a01ec04e85ab1a3606c4813924b1b3906c60a380030b56075a0a3c01700f635fc0018d570f061e0417982fd0bde216c3118763001616c46e6829504ea282204ec75110b61d446bf80030f020bcc3be877f05fa36f42fe87551b6e37343a391770b26215a03dc147036236747ca807b013a17f42648db6813b16ac68d807b1b7a051c0c181b11b3a06ec0018d571afe00cc14f868b1b9a175c6c983c51f2a12d43be877f211635543ba84c90e6a1f2c6db8ce519c608cc44682c3013a13ca03dc147030606c46ce81bb00f635fc0018d570b56346c01985cb0b9a37346c99103100e0dd483581b91b6d06c60a381b1038236f20d8c397028e35fc0018d570b56346c01987810efe14c41df85bb036235543ba924b0f921d4472d8f750fe2063a0d8c2b3028f0a7c6bf80031aae16ac68d803305f21dfc17e8d6b056a422c6ce9051101a204472d87cd2206424c6e68db70fe213340c790610b7636f203dcd7f0006355c2d58d1b00660be43bf82fd00f60a7c0d88d6b056a051c03c8d9d20a220344088e5b0f9a440c8498dcd1b6e41843f88a3d1b7906c60d8807b8b56087c03d8d9d1a36000c6ab87830f021dfc2fd902d0e8e188c3a8924b1b79087e00b8055003a35fc3c185330a5a35ac1628d9d00f2087c2448ecd1aaa36dc31187730bae0a946de90a51b250b166b58d7f0f061dfc2f582c51022449c87b821b1aaa01c469a82230d92372a162cd6b0bd635fc0018d570b56346c01987810efe1f341ba90931b6e0b146e691030ffe1aa489390f71aaa01c42668d350e9e088c2f98dca858b1df43bf876522ee41ec42d84791b260b146de485b8f021dfc9aa4857a09a128414947f18006355c3be826b04ea09cc6e68d450eca37ba379c5f30f021dfc7e6874f096a0e841dd800b1b7916ae2d581d31b7a1bcc3f88db7078242b46c947f18de6074c6de81bf1ad616ac6bf80031aae42746a28e850ffe1aa484b8d551d36011c6c983b71cc23672379c1d31b7a06fc6b585ab1afe000c6ab82f305fa006c007806f00d636746aa83b7077622bc6c98db7101a41ec72d82951d0a351424f812e8b5716ac37981d31b791bce6bf80031aae16ec2f286f31b6e1d6430588b51166396c3548e85212e35148698d548de717940018d570b7635fc3c082f30efa1dfc17e86f31a8a0a4c74287ff1cb61aa445a909721060f6c6aa8dcd0ea2133482687d58b261d12379c2f9008a427474d806902dd16ae0df8d6a8b3311b427a84a88ac3059c25584ad009a175c212839086e30bec178829280534eec5d14025860a503200fc3090225005e0148857127e1f5400b802509b20dc43798c19122e15849e5801f27c626622b0c30b060a287200bc02509b20dc43798c19003e26643ea83210ac2157c00b87970c8646444c245618faa009460c801f13324f2ca134371804a13642b08599183204941b845998db21f5400f87090e1e26444cc93cb0ace404499e45618db216642d587f1122e158439047f18b3216ac48b871a8ac31f5401284d9003e1fc44cc8991013b14f49dc4025813a257c2b08025133115861998561128a5054626401786524c8c00b45618f32215c42d8579113a3e0c49f84a30ac1))) (q (q (ReplayFast.packedGroup 6 0x334445788f6937b26f44aac987057a25524dec183030228cc17693590e8226f453a49e98b36005401385ad030204ac9844973931a258c11f893b0b36005401385ad14f9259e4c68963047e24ec2cd8015004e16b453e898d0f0e259c49d496382b61e1c4b9831f127626344a084e712d249ac5374787847e24ec4b1815b059226344aa832f056e0c2447b86d90f0d258e11f893b0b36005401385ad13d21c6c0948f8d12c626324f4c93b056e26342a589071022250418f8a1b12de26523c3c72d02b60b243c349bd865e0ccc0a28a2a8f8f1b644de47878a960adc184859b002a009c52d926b0f8e0e540958a5d13d20ccc3c388f714a6122c2438f3494a7294c27389d893d329c427389e894b70adc2a58955132a0cbc52d8a1a94fb1c6c0948f8d12c529e62b691868f8f16a42d1859b0b5a15342cc89c908b21f1a53ac54b06120d544578cb894d715147bb49d38d8608624cfc0b3016a274a4b3c31f146508fe4cf893b131a152c11f896f130e259c15f894f063e25045358a6f93024a344834a6b8d3a251c7bc890692cf26344cf893b047e25bc2a58a6b12ce0c7c4a08811120d29ae7cf8f9294b70c7c52d4a679f3e224a4b1c9631166438a52ec187030242a252dc9412846260251ec76d0eca0a624cfc23f147a1cbc00e8027133e05241754a3d847e0d2c2d6834d02b61dfc2cd85a3030e1bec06c801d004e0ac49824a3788ce215a11fc98d132a2a640ad823f056e24ec0c0854b27724f24457c6d9108e22bc14c49fd8f3a45144fe4a33830e060449bc295119e0a4a11fca9902b624ec2d181830b5a061c3a782c912e60bb415a823f1556152c0ad8973063e27a44088936847f056c4b9831f127606045068a910ad627940c0893b02b628341998973063e0bb40c18015030a008c51980d11c5649a40b488451c263e0c3d08681044608fc5004a33816624c2506c3330612152c5064a1b8666286a50ec32f18424a4a50dc309030e06042a588f725621e1a506c8f722aa1e1a504c30b25521e22501c5430dca137c47049ed9fe2500a4f3c5651cf1275e29e933c93a3156c65349c989ea16124e1c53d0ae926f60838f8c937714f44d8c84d10ea0d624d7c0b302a526ae29e8cb892df1dfc1a58fc0916722cc4b749a99ef632ea4ccc55f13ad169e00a80270b4d25de4b18aa914361bac541496392c628343728a1892c71b9c3788a7e92470cf418e8fc09167253c088893a875f453c524415b920e26a44a7815b1356266415b8015004e054409483af12de153418585a3003a06041ab88470fea3e14459925526be3c044bb80ab12d2248c4b1902f07323baa0adc15b131926ae4cc835f12b5269e15c8356933305d40ad898d129e0c444cc895b135226044d38f7f1329269e18881810e5e269c4aa884700b1269e7c287f50622269a4ccc95b120e26644d4c173127526664a7818113522654397869d13320cbc19889ec93530c449e488470fea3e144d3cc251ed52666188872f13321fd4423834f057225524ccd35f19e225a44cc926a9347168c00e8459205d267e00e80230d3a039a4c2c54d0a0616121d7c15b129e263487a893a82b7056c2838015003a02544cf85a309fa0ebc281859b0726009c0978583129e258c4d181111276141c00a801d012a15442d1818303020ca48e18167130a1dc44d449a39bba3ae41dc8eb6933f056c4ccc50312dd056e0b9815a930b00540119169264603520adc15b127525fe4cd80b71355056e4838027002a04a44a7859b0dee056c15b8985133e0e544bf80b512d125fe4a78027002a04a415b8985029615443be85ad02ea25fc4b7895502221514678872f0e6a34747118e1d0fe6265423b897708f614d42b5917a91cb114c2c2415b8dee0c3c2cd8015133e26641ca896f12d2150408880b51c46056c70e81750fea120c4ad884711ca0b841a749998aa2166c00a8707133212bc1c884590b09267e37b85510b46005400e88310b0a114c04a902f133e257c2cd80150726060c0c0896312de044470b8e191c46373c70f8ec709ba3b5a4cfc81d0e0e10ac25746f7802a008c06888310ded26662d4859b1f3a2074193867893231c1c63d49858aa220743838503095e1dcc90a858492ff253c15c895a92e70054013818703020a54149870f025525b63be83291f81259e4c3894f0dce26324afc93b129702cc4a049458caa3fac17682f71ff614ac320493f85724e2249ac0b7016a2fe2495c0ef239a15da069c019001e034a491c54d06fa402c280852f0955246e2b4891787321142488c4e10af103ae1fd87df10d21efc0758415089601fc1b9839707e5242e8e680ee91ab158c17948d38042006c37f48c98e7a1cdc0dd48bba2e2004c74d48b9816631e48ed41fd861645bc1aa41238652157c09181fc916b136c2338573219e12423c3c309120a1e1a459c7f51f0a4672457c107287d22b6256921b0951104e4b98412911b15442c2881d0e0e3e342cc915b00a248ca43fc7f51f0a4d747d5878890c715440988fea90b71b9c15f88e090af1514088887e842f081c10b8300904f08ac49445b99f8216aa2c5c03b21890f6e2dc805b0b1622ec1ed4811a5e24722390c32726f64a8c7fd865d037504c62f98ffb0c6a04c2179c5390ae90a3e17e877d05e6000c1498720842b012c10a828f1961202e2dc85e10d5e) (ReplayFast.packedGroup 6 0x39c2d180df01b21afc7514913920e15bc3d2c01500460544068817706b60d747e0894b1a51009e3d2802701aa246449d8a008f4b009c06a87a5122624ec4f247a581aa4cb41988355108a20840ed93490f4a009c06a932d13951e964988aab0f4a03623c3ccfb1089009e06a878713fe27e44ef892900ee0d348ee8a9d069625bc013832a93ff05cc11f47878f0e05cc54d49cb93fe24ee29e80d5265a15949f18e6d065a0cc44e591d5004e24ea4ffc53d1232058e198816293d726ec1aa418590ea16a2013c0d5265a00540c2801d004605cc502877f0d2e039c0b7802712f614f42d48565113e39b47c2833113ae27ac37389fe942b1b9c65c4027803a009c1584a05940a2a74506c9bb1ce516a629e83588b4729242d485a3003a008c4f786ab01ce037c8c249fd89b639e24f9c31f21b11e5e1a386f68eeb156c3cb46e9833e1ba22dbc5b70eaa4e6a04dc09b0ee927c676283a093d303cc87749d9a67e4d12005c00b0ee52736229937493930ca49ed49bd8b9617243c749a98852107424985348293004c007814893470c547cf878a854f0c1415345c592de4ca2147c781051d085e0018216810f1714043499f8a9a27224c8c6b71fb9261e2ab899091a7004c46945998a9a16624bfc55b280909e62e3944681ef09e407b47cb884e1f2a4bbc65f255525ce0018d5684df0c4c13741a582f60692112c84d04490a9e15c82a68163222c058496d86624b724b4d3a52731259e182939c92c70af48da495f869629824aac315250116ee16485ba929f0c9c9954947863a249609888b6924711c425548e18662144c28b844f225e21dc16d929e8f2b1e542ba4187830a061c3bf833f06011bde3be8fa081ab035448345ad86920c022cdc6d9127d060615c8259231d058e2b28e6c82770ae493940d58efa03541938fc106b60cb406a8327030a06041a38343027616b42cd82190c86058a361c56722a5058e0b18947132a159c8a989808cf30c24a21459b868e16b49c3859a8b5b03541938185030219a410c859ba3361bda09dc13b144e058c54e8077142a28ec18282b9069e21147c1859a875f0adc1ab4183860a39b20b1c0d5064e25ba06ac0150046060c068896d06b603540b183af264609522cdd14513f10ebe00a8023030603441a3896c830704ec4708183068e166a0c1c8e1030604ec12a83af2645169e06f93d28b3725b40bb418391c2060a1d7c32902ed060e1d785a9030606042cd896d065226641a185ad03ae470c14685a705a916b6918919a8b3704ec0bb43af827601fc4b4897b027614ec2cd80f10fbe212c45183af12da0cb41ad834b128231349e78a488b3702dc4a043af91c205da1afc30f249904ee0b9813a82b70c144d4413b91c204ec37b89a506be056c725435f816602d44e78831145d056e09d88e1134a0d7c51f815b0aa216a42d1859b075e18bc2298a2f07f602d42a485ad1ff6190c33c8419048221b44f787e326d116b62a480b506060c9c92689cf0ff2193476443af8276056c4708a43134a0d7c51f86f70aa20ebc7fd8327139e02cc729864d145e114c4918a2c875f160c09d815b11c2290c4d286f706be16b419383ae8b5b28fc2d485a30b36007433c89cf08a610ac0598a2d205e18147208e4d076a38ea1d7c13b11c226941af877d1f820cb41d78831068e09521d7c6430b52166c33c8a2f048227bc4b783ae86bf094c09d89a50dee0d7c2d68a2f22d2273c93e87f90fbe24949b4824913dd0d7e8b4813b0aa2061c0c08323114a3fec9918643124a1b0c149835f139e269451788f78a92392493e46c3802a009c095413b8dee04ec8b488f70d8638cc4929323064616b2492c99f12fd16b60ad85510b3616b4333845724d610f4915878e8d8704ec37b815b0aa2166c2d686c30b0624943339323087a1e3c191922a924b23dc1ab88470fea25a4990893a8d87005409d88f7039e09241ab8845200e15442cd926b0b0a268c22c86c30d7e0e447fd87a7029e2654525937d13e123de0ad8955027645a40ad86f70efa06144a78323185522ce1998331140904ee37b815b0efa257c4b1813b06060c9c1918355129e21144258e331f06231c4a08925016645844db413b869a00540c2801d030e25bc180813b12760d1c1a1816d116623dc4aa932f08a602524b1c77d030a061c15b8357108a3e0c4b1896f06020d1c4fe899492c70adc1ab88451f06257c1a6815b064e0c8c4b189950ada1e7a4afc6f7069a056c3be832d06663f041938323129e0d5c42588c7132a258c492494f804e0054094818112be253c7148e2504e628624b1c2d501b20abc982494f857e253a492c1811c663b9c4a080b303e626dc95089c49247181472848f791ee0c241aa88451f0627f45538ea1140923de51f8ea113dd0ebe2a480b524060ebc51f48b3868e0d0c459415b831a056a470c77d124522ce1848355108a211c7c187f5264227cc5318a1f234e29c2457c53d03f91e1e11f8a9a8ddf1bbc3718590847f0054013823f0f0e13d409588af116613f427a89770b3616b438c8ec0915f24ec4c6854b047e1e1c27a84fd13d20adc2cd85ad0e32009c00a812b14ba136445789870dca2382457c54b13b220444924787847e24ec3c38963131a259c4b98181137a28344578741132922be0c088af139a139c5338a1f24d628a2457c309065e)) (q (ReplayFast.packedGroup 6 0x115c4c48503121226b44c787770a0605cc27e836906ce25c44bc893d0a86052c4438997066615ac87a8f77101e20f44a8894312ae21142dd8e731291221e27e89790a0625c426c841706ca0d9c397869d20ba397c4ab876d12923be406f8887054a3c2a4d6c17306d2199c0c690d7133b1b644b8895110ae24f249cc93324d623644b548ad8e0e22b2499c98302e624cc4ab8989144e1cbc4cb493386ca0d9c1978a27132e24f44c4872d061225e406c85690d02112494f8876925b0ea48188593001e0e42490c97909ca262248fc5f905dd24564c489e5131d243e2ca840491b3242446c89f49077284c8238a8e901f1de41b483670ad620ec93d45278692218a20bca2908b2105c500892d08a6299446c81731371105e514845908a628041a6836306ce149c490880f1272105c499830b0a8e286a20bc3630aa2253c0b98915121e02ec3268549082e21b43fe93cc901f15b448f45279452114c5008a270a4e27044d6880f02e6271a407c5511452114c1b1836502e6253c4ce80d7016e203a4d6c173135927062a88a0114521164229836306ca054446c8a3b129e275406b80b3101f390c1e48e3c8a4f28045138a2908b2114c1b48367138229b4539877706161dfc0b989ad0296152c94689d5101e1cb43978a59144215a4197929f0a4d203e5198a1f141627ac739801f101d27ae2a5814b0eee0da41b38845108e20f43fa8f850ad24d747c98a59020e1b647c689ea943f3eec15f8f9e9383280446c89c10616151c50f4a278666289a4e0c17313810e161c291f4945328bc41a8a2894770c2446c8a731efe2992514ca29131d28ce46c8a68945f28a450084d90a0e13ec28089f5131228bc515c333145625e2517c369131e265c4b8834b10c60c8c4a88a2d8dd6215a515c36906ca15ac86e9188945328a4280850709b228044b889e5131128a648489f51452280446c896a9453153c2c24a27a2c221cc4fc4a1f86c60d9c50dc64922d646ba4fac1731279203e510885d13e9183e1be860f0db24bdca1b8643101e39d250cc2bd1f69281636c878b0c864bda500c17512b927fe3728ed493f315b41b283670d1211224f7c32910c523661b183672642152446c492d88b224b248fc36506ce247c496879d0d124522472c54f11c927ae185938513d61b9452a864914f527ae55091af14d127a6324922493cb0d8c1b486e50a863b5492b48798a8621e24efc6e50a8612324e7c34510c521e61b1836906ce1ddc372913910f1238618c902885b7037c198856511c239b41ac82db234a22722b9c565108a21348038875089e145c2b949cb8bee05ba4e2c93b16b926fe0a88fe8830b0614479409fa57a049412e8321058e411414980031856027c4db8613213d26de12e82c7208a313c01549b3858e45e24d2c9a11e6e0ee47a449a1878a0efc79540fd883a03f4733499b9276145c06e4995925226367fa835e93030d9c1b4881492f7432c0a9496f862e42ba307c55521c63e4c08388f3261e183a4adc65b03752556313845507ed252e15e82bb16e5251e5c082b9174d250629e914323b124ee19c89318d261e8a494c53b279d249605b81db257e255248ec30727c524660ed8f80802b0c742ad801492273f2c8b0490d96ea2cb40888bae8ba3174431b81ba802b00544924907802a251a464c015119104c600a81308e4300543904863802a218a00bc015002d1bce00a86f2916700549ec46c9802a1b22458c015259d1a2e00a868a8cfb005433e4677802a19da309c0150c25182e00a860a8c1300543044607802a181a0d3c015034d17f600a85fc8bf700542fd45f7802a17da219c015086516ee00a85ba8b6300542d845ab802a16aa279c01509e5129e00a84a6892f005424b4489802a122220dc01508350dde00a837685af005416b42c5802a0b12161c0150585209e00a88b0843f005410f41c3802a070a0ddc015037500ae00a802a8f4b121c01ec03d13d1168e18293e2885f14f4768435d817610bc93e40d59e623d641e28e04804f37640f98e0c802b00541ae899501aa27fc01393c9109a21d42d4897a804713f49354015802a008c125895a86bb005434e80238046009e06a898c8047008c013856f002a241c1ae8a3f048605c43d289b686bb008c1ae8027002a090412389cf1492159c0e6435d804e008c00a896f06ba28fc12089cf030f15940e640278046009c4dd93c91329009e0c38015068e008c3bf802701b21a044a0898106160d6e29e864b1da108fe4d88356830f5044011c827002a090406a802302e608fc4d289cf147e24749468a468047091c00ac015049a0354011835b030e209c2d1898d11660c2c4f545d5861614f49f145a380460d6c52485d5147e27bc10ec3390a7a08720c3c0d5030d0d6e1ad85a28bab005406a824d148d168e00a85a312de0c940bb45a3849a00521adc0d502ea061e4ff895a804f0c947e04023849e005200ec54d08b2175200ac015003a008c013818706b624744e789ef147605cc4d280d10166039c06f8e1486b70054011835b06ba05c40ba8fc101a226cc49485a313bd061e013890d1226061c4d0817113dd243606a8015004624c452389e506b60d740b88fc101a226fc2d1c0b31a51061e0138913030e24740b8890c830f244c2d1835d02e2061c4e2899b0ace073412989b68b47009c00e802304aa) (q (ReplayFast.packedGroup 6 0x190c26d9259141d20ee4cb88a10ea226b45498a13107649642ad864305462962450c8d9135a15940ad8777135a14fc0a5836906ce228487348d98e5a23644d68979131e158c40e89810c860a8a4c0c36501ba3e743978017114a0c0c5108a3100b2282a46cc72d02b61ddc4d6853f02960da41b389790ac620f47f9436582b626b429f814b06d20d9c4228981108e1fd40ad89ad13823dc408388d9109a21d44ea898709b20d924e0c0dd12b9236642688750e5a23624c0c98f0eee24262b2883c91b326b40ad88a106cb498c4bc40dd81ba263c0ad89ad0a7e052c3bb85651302270206ec9db101e265c4ed88d902b626b429f814b01ba0da41b2836721ce24246da8d9b079614443968508932f15944d648d9938e265c40788d893b7271c4cb48ef8bae0e3246cc9c7135a236447749d58e0e056c4d6853f1f3a2074176830302ae041c25785d31fd618d42d54943928626b24e3c15b135a14fc1b483670ace47dc4e0c89f0aed268e1848c228b1b26b42b1858c933b155c10f878e8b1b056c4d6853f06d20d942c68e3092fb404c1d8807505d5195692c86610caa16aa4b8c7310e4e06ea4b5c1e70c2525963e7908492af155c3c789518cda196c2d849458d2a25124a4c331240524f605581071331056e0ad89ac8beb12240b744379f6606020adc93d02b610dc2b3877912e214e40b8895d066639b42bb82dd0be910de4cb84370936263a450c8a112e117d64c0889e8827031c065802a86c7172c2e489c882b7056c21b91c5131d0a8e1b183670a76104c93a415b886e263c4c482a3086e252420a85f512a205c44ae833302b6467a4a4c9891287138c4bc45f58ab2263c4cb898909da138c4b28979120e10544ae85f5132e1564483895d0efa11b429a8357108a2134803887512860e14200893912d5250e17580db12850e162ac814309120b0c1c249398a760d62499c2eb22b601d405285f701cd23be4b884e9131123664cb89710e5a228626d897890fb192c4d14879861639b221bc17112ba0c2c29e877706d20d9c2b28359113a20f41728e6c87070e948ad42a3927a0e0c4d6843702e20a8c4ae45418ab211b443e4437914225e449e8171131e0e0c4d6893d086e25742a084150af222a43e18951026e24ca2a0c579020e227c43d897106c60da429c848e886f0e0c4d68879086e29042bc889d200e27e221bc93d1332157c3be89ad0706236421b846d0a6a130e3e5919a886f4e3c19989990abe1df42b3877906c60da41b385410aea439c44f88a910f61f0c21b89c90db21234443443786c60d9421b84271b0a130c6c048d987060ccc4d688790ace1de41b4836711de0e0c4d6893d082a261c46c853b144e299243cc93d070626b443c895d142224e420a88d90a7629a40128a0a91b30e0c4d6856711b217d44c449398666159c3bc836906ce23be49c90e705ba39e22a0c5390a8121e62b391c5142224e43f889088a8315049c789db060e0ccca0a8354882b11b42ac88ef0e2a33ac09292bd1f4a12c21c1c0dd12fa25244c488790a7225c443c853b12d61054236893d10f214dc4a488a10706263c194877d12fe265c29a892187fe232243cc93d02e221e44ae48ef8abe11b438a812510fb13dc2564879882a265c4ab856511b117d615f8950882b22844bc438392f2265c4d68921133a14f41c1818510a10e0e2fa81710eee14f43bf836906ce281c51a846d024a4af4055856506b2439c20a889f05ba28c47c28383263917d62fa887d11de44fc16e856510f126760b88a44924326244d6892112af0af43a08956924315944904949927a22844a48997133a1cb40b88a38933b26743968a92935b03744be499d935a26724dcc68105b526b629e830b0eee0da41b3857911521f0c1aa82e50aca439a4cec0dd0e5a2a2a4c5c475027e046c83249838efa11b43838e6909f2316a4a4c32901ba0d8c1b491c31f3a1b6424d8a9f151214e4246887b113e03742bc8a9e92870d941b3844b8aca112a2a0c0dd127229dc2a08a5e927314e429d8a549143228449e4933a38a2622450c0dd12fa228429e898f096a126c4cb8a2b02e22572450c0dd12fa0d941b48e311fde22849cf48d986d20d9c2ba88d9113a0b7c16e883c924314f418588d8922b14f44f6885092130d8c1b483671b22363c87348d986d20d9c3ca82e505ce439a20ac36306ce14ec20a4887989a276a407c557120d1fc6194855f0fe2266402890df072a174c4e44415931610523e3c36906ca38c47fb88d48beb0d8c1b489de81bb05d406e895c882f007c4ab42f99f0a1fd49ae87c71f25037620b896511b2037426c896b05f249ac4c142f9901e03744998751124211b42a688d912d6136420b8363144e18144cb80310a6a0ffc236854d0b0a232420e84a90b963cda06ec80f0ea2037417c89830c0a221a17cc0dd1306037440787510c0a24e206ec9150a9a0be42fa899712120d9c06e8249129117d606c86bf0b090be648a88d912d613d42c1841706ca250c2498f430dea0ea481885f50be201d4363816f05f2108a4a1c3631e6124560b9880f11b20da44b5854f128624549918667064626743c749158ea224524a1c80f0ea2260c302888712730d8c1b28f631e8e3a1c79a48878b06221a48ac91512e124ce2758970910f0d8c1b28f431e623a1c7ac480f91b225ac49c84d91266) (ReplayFast.packedGroup 6 0x8a62a884570b0a45a43338a110f1e4c8c17887a7266628c434c83670d9a087c0dd88270a1a26f421c843d07e2100404980d08263282c098822903f528ae60e8cf7194a0b846774229958203dc8b48bbf169a2f7c48c824916c904c656080f7141607ec8b48a3b0452035c34e8a2b01ee282c2a880d906ce1a6434a86bf026220d41918a31147e1aec3c7899d0d9a209c28681bb137a0fc40e78e2e946310cc3b2866121ad28ae6618c37180e31a4136c54904d9286e32d849683f707ec5ec42e1857e499c89187f505c2445a0fdcba1147607ec5998309145511de1be850107dd07ee07b8a0b14362e840fd8a3b08ee493c1918a3f01b217cc3408551129e0d5c12a884b0d3e231c46dc8db1339286e07b8a0b03f628ec23b924f064615444a78ba115822ccc51f83570d07211c3fa8b4d24ce2f2a23bc0d90be615444a78bf71402005c43687250b5642141ff91fb0dde11dc847882c83f72f645d08ac1147607ec5ef8333143507ee5df80f714161e6451d8ba1158207ec3418527237a0c8c193868114620d5c51fcbdb057e2dea518c84710961fd44639321117e2fd20fdcbd901ee282c5d08a3b03f606345188a2b9efe2f7a0fdcbbf141603dc5608ba114761544515872f031a28c40fd8b3316f62e3c09d8b4c83f70b8c1978c05185e4c8413f81fa8d072e8407b8a0b0aa22b0412a894f0d06480c60e4a3b82e6282e5058bd694734a8c2d54a0b82ee03dc51c8a11141528e651f8a39174228ec19988a90f8631345a64a3f82ee282c25180f6947724a45df4a3982ee03dc24d8bde946b2064182833103b64c9c9c04a33819200aa518c309060a2ffa436c0d917ee21b2517d2a30f9f21b406c4609800e1eb22f1ca2b06920ca43be933b0c12470c8cd86f90e0a1f3c2f1872f248e09a49ee89988c130ca4395860894571cac3904a298666289629f8f7694172f645058ba1144a2f7c6988b4c944b28940bb486d8e4a069a0adc47102b5207e17593770c251066183853b016e193451592750a3a106443687c3103e28a2515c307113e22a440c87c3145307ec1718c4c83f702dc32681fa82031b4c0808476944f14fc29d8c10941709045054a25893603da511c66f0cba06ea507c2c7032609745078c2a94430c144434a1b9666480c5df4a13858e064c12e90d9141f0dc462792b903c6046c0154a0b97ae2f645608ba1138e2d924ebc56501be25d63469156917f1934358488f8c864c6236bc5350dae11da3d9c41f26a51a0e19989d68ca31ecc44741df8f66077a2f2c53d0aee3fc445345258a4a4482105c1ff04160c02114c229016e02d45fa4229988202cc60840f797ba263c50580f717be4f240eec8451f0629e207bcac101ee1a745ec8241169a4a3450740f795822d9473988470fea03dc5a69293141d03de1a58e73108e3e143fa884510420cc45098bbf03da05cc599854b24aa4d749128f930156190c2de80df0bca2f6422b843d01b21a0434c822903b2077432888bf0f7203dc3418bdb142a2dec18f87448d07115c500883b221e3bb22f2c0df1ce6211c7c28f930db2489432187f526ba041c92a80ad0156212c46387df108a208419889750d061a3411386b301de179402d92df16f6043406e4a1394262f7c199817324062cca509ca1316ca05cc34e8b33199e2f62509c949141f05cc59942658f020992277c325019e4e3c18084ef0431260694980df244124de28089808ddf24dc1c940dd81ba1bba3d6c0dd0f591b7e06e86de821b037408641a581ba0692447c0dd111d216606e88588b2303742c847ab81ba1eaa3d9c0dd0f6523e618585470c9223e40fe86811fd9282e4c781751741281e9f89098940b0fe421f4a018a9e114c283858493f34d2c95992d493eb3dcc92a49eda07603c24f5c3ed0bf24b2a4f2c5c91fb1277e2c18e0893b7160c79a498f931e2f5a4aac37d0a0a25524c7c98f15822f7429e8ba113b62f645068b65048a2d3448e869d17bd276e4e38b650aca07341208b4c93af0cc464041b78fd20c8412e82c922f206dc469867d13ab17dc9bb49c78d1a0b6a4d6c33103b649e4934498f931e2f5a439d37d10e645124c7c9ad17ba2b041258bd9138e263a1adc31506b5271e9468243169926b64d68bdc93870fe405593429383310c9a1837d0a1e4faa3a2d1130e8926b65b28ac102e22ccc4d68bd9251a09345a649ad84a2169c5a64997a62627849b78268931f05c459949898622161a4c3c2d10ee52606502878892fb09748ac49798d26451a4aec64306b924f636c864304fa24f48df4943864e218a49bc01308ed2366930864d017649f4171827f2439228618f819304ba24da443c3331efa45f241dc50324d51f1e1998307268d163689f8ff12345105e1988e6c86d317cc3be9085245e021492c825d26d50d9634993d686a71a249eb42a3908a2274474835313861d5c4eb415b823a4d1206ec3650546250c4ed8741135a0a8c06e815b0a7e15942bb88a90f86105c4ae43678bf225f2151c2a313110d9606e895d132e0d92151c2a313b50d960ad8309135a14fc0a5836906ce439c1738e7885471cb446c80dd135a1cbc1b282a3146a163451c4365935a288c2c68a248547228446c89ad02b60c241b28cd1057220ec2c68a85065e221c4d6883b0b1a265c46c82a3106229522c6c4db0f8d0a8e4d682a30b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99e02e8267095a12841e4826708da156493884f7006214d4208815d018a10142d285950e363ea2208c46d0ade15641e484f7006214d422d927104ce128402e832502a2392c0b3811d093e3cc4345814505961c8436780a51e860b0c20280690c6e38147ad83b90822336a345c4d90af222a43e184cd0e423fa4261d3ff17e232a45c244a18792099c02e84f909590f26133805d095a099c250846d0ab20f240ae882309550f2613384a1134a456c26185f924e21564236832502ce047439086cf05961d1c60085970b4a12a435590fd07220f244e586c70d15272e12790b6934b49c405447b58e421cd45224721868e272a250c05d04ce1284256c56514751286133805d08da156493887350e621284054915b0986093c93885590ade117c345815d095612b487e867723f63d747ad8f590d5e2fb2345c56f08be0c940b382192356000c180816d0392285a261c2f703c21b3c0b740a9864a02a2250c46d0c1642da133c4a10e42099a250c68b0abe1df4192846d0a6a470c25084c302cd1b4620285a504d24c4a345c55f00ba15bc19289e32336117c32e87210da21a2c5258f548d17456c2fc868a8da3157c4f1919b238604fc32e877d028a05ac36887b486db157c3be83250dee0864134865d08e63e220d8c1b10a6904167848df707723c3a03dc9a506d90176082938f106201ec02e8a3f14db090442a4a5385420862523d38f019e0c9407d83010542000c10c48558bc64dbc42a4a3f8ace05bc196834714ce4972150c671029f197c4b8405d80f60414418938f028a04fc0b4812f1cce13349c7804f008a178c067856714da19fc16a932f147e090453382a1029e01741f9862b0aee22a43e18a2a854340340eb903f049e10f432182a0947f4c345238f6904ea3bba150ca67066628ac457884d147e294c43a82a094db033c2ae856f09aa134c39387310cde06ec3388623087a0fcc534c24f08c1299e29e853914a501ee0828831271e033c938811d04ca176426c84f914ce0cb4199833902de17dc6358c6d18ae1b9c03d4a678ace50243cf4a658ce2093c8e345d98aba11b433780cf24e24e3c08e826510620c948ad85f90b3a29948268c010ce2176416585f7269929962fc846d23be50c4018902f2256126420e8075142f381475180e91c9519be8fd89768b3b11b433b89710a670e1ca184265828605a424482ad2039087e7de877d271e15742369271094214d420083ff09120b0c10f83a722b50416082853b0a7a2f1c53381050a7614f45e38265064a19bc53282cb04ca1564236877d0a6a0c948e18c010b3a17e4202915b018a285a082c26524e20c9408280a9827e050c0b5816909120ab406280a90a662782533c13f028a09949388143055a05ac192816909120314054853306021b448e1466f9cd20da6337865d12e10416082816f065a50ca082c16d04ca11b42b38a65020a1b3c8ad8a5509b20da42ba9397113e31b47c2885109f231aa367c55908da0c9403a80e7014a14d43c080030062410c27b83a309e642da082d2710ab211b419281e101ca038c2fb82c32476059c08282fd04c614d436787cb0b3a1d1c27c915b095615841e48245284e3d6c5ce8ba50c922ea2532c2650ab211b43be8535014a101432e919a84cb0994531c5390a762ef2530c143027e0ab45134a5f81921222513c13f064a122409780c502ce14ac054426584ca289c1ac88a90f86227c7c2824514562dcc5cf9181175128ae19993c906aa0c141a98caa944f28ac5134a5d99da2e1a52aca5509ad1b3e07186cf0bed099613287218abe1cc43904a5b8192296602289989483079410c485590aa04ba132ca4104ca0904513c99b144d0996520826513890ad613182b49483099c515ca411455295626c848484cf470c888855f0efa099c487c0210d9f11d47c44267a386157c8cd866f0cba1c7c36784050f960044097899884cb07841a3877d0abe470c13286f70da2099c01084750e3e243c29a4a53933631fa519c0c51465099619281e1068209948e1919b0cde1c7a525cbf109d22f5251dcce917e62e1451d8bd4944f33a46368c57144e319a524c5a50b3a1d1a2c0cce917a62e5c2c08bee948f32549e08c8c948b4ffc6748bf310f3159443c427196de2f545cc827117e528ae5158b82948722a43e1899b27922db2520cce90b4528fe4cd8c8a94770e7c2bb4a2b86164f8a513d1811fe24f3a505cb13162e2c54578894115f10dbe58e836f15f92686579836f15d51d862b289d710de468a1b4cc9310e6315a098c13104a2023a098c08f048607ec3b080f70ade0da44a785570262142c41886838ade29421b4c0f7011e0da441881fb0486289c34143698e5e023c19f80f7063a1df451780d90e4a28e41b4863d132d1d86599853f0d072f7c5b285af17b1178e00d800f025d129e20f845e8453157c2f141fb82e2023a098d39317ad023e07b8a0b03f604c404782290aa2115c2c291690cce28443c7932306460c0c5608ba1147e129c00e8b330ec20ccc341834e8ec328ac62344a7947e136436c850d093a10f49f8903121322f7c199834f10921ef45ed8bb11c0a26843b0408f88ae15442c291690cce28443c7932305da1df45fb941b0a0e1be43b8876f0d8e129c51d93f1042a426404781d702de08841ff84a4947710fc21e83ff221e3e443d3c22103ad) (ReplayFast.packedGroup 6 0x33c2ae856f0062144426b852f14d200fa08cc00500ba033c08c814f93161fa4132816f05ee0c944d28193029e08620f1c7091f7906863f4938f019e157419280750cfa0ab42008a3f043219ac338865f03760e8c0c8c03102cf118401f411980ba262c00287e902da033c1328721064a059c08c82a12085059e9c7832503420a149898970826b04d41409247263504d619293130df60f243868c30823301744c580050fd21c9c067826500cb1c84039806900320b4412781d70d4e188c30b897725b100fe21d9251087d001613880650232185402e898b000a03243908135007e0314015815d041a470c380832502ce0e9c511919a82cf05bc17a82930e020b2c9b381cf00f904d608c806500ba262c00280c5019200ac30a816d00ea01a403984d70a6211cc09a91c30e26059410687470bde075c141907882cb09743a186fa826b185408c805d1316001406280c9005601d426b853101b6019439080ab04e204d41928201185504d62c08a4b23a10466032856f00ba262c00280c5019200ac30a815d04e20c9428883a5023205bc17a820d052602440de807c8233001406d84d9013702ac8e8406584e2017430a800502ca262c064806519d21c840a8873505821ed2032c36927d1001612080048077242c2bc400584e2001401d8999064a059c29685290c2a01740a884b500ca026c3f28119032615bc22f832502ce14b44cc89d305f60a6c50791768233266475e856f1dbe03cc72584d90af22274288826b02a207b408c81931dd9046601b8da91b4e0ecc67481911e62171c13c8805100e40141ba81191d9611fc205890881370b2c3cf406589ae0e5c01f80db00ea182c07381e3185500fe165803e807709c42b780050076144430a805d13160584192813502da0a34032845f0c6e0bfc04d42918dca1242032c4d90af22274803856f01b614441d9898b02421c8413581ed096a3b7c72581931dda00e414886211e8601940c88f310b8e09e43ff88071d860dd41d08ecb0bce0d862b2915683230e540c885930b2a1aac7ae42918d4e3d746d48da719d20ecc01c81911e62171c13c880706ea3b2c2c584f108163d6c8368f5f08fa24220c8c3b3072a0f8c1e583e50b663d647a18e05032217847629218851b05b40b0877d0fe2470c2d082890e021c4c37d828d13c6117a146c06900ea18641f841358ade185402e898b02421c840028271064a0b2c0b782f7026a208c2c0845f148a274c6668cd719b231bc14886e501be3ab209ac56f0c2a05bc17b8271000a00ec288805d131604843908325238640d438082190cd2288c22f86a707460d8201dc05d13160014138803b02da04d4231828c8c6f28fc4e9462182420c9403a83a3055a444c51f84f30431118e2b7824f08bd0a366748f55261a509c5254233a61a292c1a9893b18fa13a464441358efa470c2d08289206a1c04389828d00d201cc37d85ef03ad00ee30a805d13160484390800504e20b2c01d803f8b0218da01dc61502de0bdc02e898b02421c8413883250fe2470c81a8701043219a4511856f08be00ec231803314a23cc40e983c11eb100ee1d1861907d9001630a827100ba0c9425a933b007608cc27f8621048200fc06d81510ade116c75e80051dbd00ce3538032807f0c948e58968800b03cc2b7845b04d63cc401f87e70fde001409a829f00ca182a310c4ff02de0bd42b7845b1d46392c0748e05039e45fa119c3250076059c294805d04e2185499d873509ae08cc06d83970482182e67482c1148a33141ac83fb10de112a160c621286508ce674898b02a205bc17a832d13960c940cf92b90ece0a6a01dc2710ade017430a875102c2182c26c84ff00621ebc33a816d08b615e445187df0076026e0f281e3080a131429a403b9c963cc401d8edf01b609ac19281ed147e0c041458c2b1dda491c78d82791ebe03bc402807f013608cc16080d5038233b233ac60b09b2017430a827126760b2c4c581210e4205443458ce9138a290c2bc460b8c2a01743938a3b02da19d403a84d70e6214c430582fb10661bea305c05d0c2a4cec51d816d131604843908325147e182c10c467580ba262c0908a3b02da1854390933b064a0ab451f90430c17182c2b7845f0d4e0b4433a800b263600ce0198f5c8ceb0c943868289262619d251fc00326a128ee02e81210c2a05bc4c58271065a4cec6748151139750cc3dac7b51fd1269617a883385a24be2411c581148a31bc06f8ea28d731ae44198a4f1e5118de5228a4b0c6e31ba3cfc68b0b0333a44e285d50b01188619986208c2b0174256898b028605ac2d0814504e2054412086150d1729147f4463781be3a9a30acce906b222747c185670c2a1e7c310c33918b9185667494268bb33e0c9f345a1933204848e182ad05121bda256c0c514bd09c62b7805d131611b42ac9271013e4aec41292bd018a1224015826709ee00c41388534870714f429d8bc684e32924202426788da0e0c9f7405d82a20174256826710623fa49c7824110aa0b2c13844c397320ae45c244ad84ce4e3c067855d00ba11b4938821f023a19bc2ec8265013a136427c84f70e4200c429a8401058615e444f88a91f0a1f0c256856f09861d0c39d8a65205912b664d8cd723723362138c2711709128629484750b41118e2b78463142d1046733804507e50f2630a86210375)) (q (ReplayFast.packedGroup 6 0x13e403440738d56403416a93ad09923b847538eff1e3e3d9c11182a515c5019602a803300760b2c002806500e64e3c2f18731205d01ce002803b059600cc02a806509aa0e8c067855d064a05bc17b82a10432133c393866f032e06ea032ca0b00c2132416a867f1ed23c7c7f1894715f501862748ac680ab00cc01d938f019e001494a87e9023609940b782f7065a407433e83a5278a015492f8aca80674e3c067808901aa4e3c032803b05960184393912500e600c4002832500aa4f14565807d01f205ac8698e67060207840194089807601840328073271e001426c84f90bc6015484e8acb00fa06ac1208033849e00ca03ec16f065a497a039d38f019e13fc06a938f059613fc3939125019e0c9403e80f904ca05ac039407d89fe033c19280e709ae0e04150931880cb018401d80cf029d018601d82cb019e101c002815103da019416a813500fa4eb40448e4f1e3e3a9c7a380990182130c03087d10fb2502c070408980624e3c06783250ade022428884b30032003c24a849f0bea0bdc19680c3049e15bc10791c6818715bc10c86430cd6129c457942d15e901f69c780cf00fa030c06ad271023a09948ad40c380fa00ec00282cb00ca04d49c78107019e0c9402a8acb1416159c06180f904ca399c02283ef08aa4f5c1b789a1109e2c62061ca5501ce11cc23a9355082101f601d80050596019409a84d909ee0154565833322c6499445487c30d2601f41228a2a80fb2b8409b8ae680cb00ec9c780cf064a4a543f4811b04ca05bc17b901d00fa19f202ac53d0a722c5201dc83100760154061873100c9030e01d8055271e13e4536406582da4e3c034885500ca07840278a47025d01a62ae846d0cde1672032d38f019e0c9406a405580aa00ec03a81690fd601d49c7832500ca49c408e91df0e42413436686711e42410a032ca6d271d01560328031271e05a401d832502da01540278069018604bc07d90fa80d30c94067803b0ade4e3c0b48055009e039c03280310aba0014034808881cf456c25084d680d34eb403485e308da456c337849f0af222744548f830f8604640b2807b0b9e039a0b2c2d5020a04d49f384c2826b2c1c5828b0315ee2504576411995fe2bbc58681371615039e3a1873b205900ce2b784611e86381479883b9006501569c781690076033c19280550186035642a81e114a5030e27c915a80ab0194018856f271e05a401d80550112456c53640898a221254038c401058501969c78169007601940384073a6260f24208407182d201c2032c01b001e0192038c03b271e01c4032824126dd01c6008824101cd015601d938f000a07b4039824f00d201c402a800f003604bc044849f22b502262b784611e86381479883b9011101ce038800f00364e3c032c12f09ee456a01dc56f02da0194418803a80cb4e3c08d87e9064a030a01dd38f02da0c940ff938f023615bc3f481690e4205b4067855d064a00ec039803100ca19f482184010cd6059a032c16900761c9c9c7811b0fd20192039c727271e13fc26b87350e6214c409a403ba71e046c2b787e902d21c840b69295019e15740028325007619f415690430802444c321866b0ce2197c0dd81910e3207b425a83b30c3201cc102822d02ca073c29a84c501aa4c3452593ff115e45b458d40d59dc23bfc7b18f690b6e3c7a039c1b324a500ee0b4816d00d201cc94a803f07664e3c067832503da12d401d911304320814338865f0c3240b201dc019271e046c4db929500aa00fc0678005007502267768e0501123cc201dc3b304d607b425a803b09ae45dc23993010e8e0adc2ef8293261a292c1ab805d9ef64f9a01dc4d922ee4c0415b8579113a22a47c187c306ae2c1c8ec8af6800b0c9402e898b000a033c9c792950fd209943908119007605bc17b901d0cfa06840c5806f074e0e940c9856f0a22101c0f682190cd619c48ba82330c5e11847778f3501aa3f920d0c6731f7a40d410c418b800a4e3c02e80cf0076262c3f4826502de0bdc80e867d02324a54192807d832605bc17b82190ce2197c0c5807d039e400c9f2418b836a06f481686cd27c900ee02e80050fd215bc4c5832502da00ec061c07503420ab4889403b8ade01744c580050fd205b406d8119019e09943909295271e1574203826b064a05440f684b5040619f42d082ad012e10048898a3f208619ac338865f0376177c119803b0766064201dc03b23a200bc06187d10fae3b0c403921903163baa102c1d7045a0a2a101c00510620174002816d271e0c9410181ff83fe28fa101c11900e6015402e898b000a1fa40b680db019e0994390929504d60c940f684b5007e0ecc102859f0b4a11cc13091130d56135c26c86cd052a080c0e8827107ba3d0c77e85eb050909c61d9828300764744017827110be0a0481585e71e050816002805d252a1fa4067898b04ca046402a806900e600fc1d9801902da036c390938f04d607b425a89b7051a1d1c7e685df0bde081414982339496299c11942939e8e3bbc72783a100723b140c5428d8766015413581ed096a13643a38fcd0bbe17bc0eb822d0516080c14183dd050b00ec8e88eed1e8600bc4f8818a85070ecc01d91d1005e09c442f921905033d247a58f2b10163d32138cff91cb6062c77884f11dd108b64b98d291ad636746de803920563b14116403fa71e) (ReplayFast.packedGroup 6 0xf1c1e08df882cb2f5449f8b3c82ab0a5c8558e7c829f14a494c41358e1a186c3b94105865e0cc457140fb823e4d12073c7170a6503561978b5a819313a45de40c58dca32e204dc0db0136456a05ec53f0296159492680b507f6055416f83eb1cf502a64238684814b44ec274880281370e5c2254099a3be233c9ab408983c21e5a034cfe300d1021e334881c80fb2f245c2835f167901ce7ac86af1eb501a60398b12800b00149a7403fa46e2afa019c77f03c216b2002c56f000a00cc03e800500661cb401f874106960354251877f08da156429a9271029e01a404380cf271e127c1e6843c810f091407d403f8ade0014019803f00fb4a5495e808900f900fe236855924e2039a019c24f000a00cc01f8089010d025e9688ab881131dfc06c84c52381021e002808705d60d2c19280990abe26640448096813315bc002808705d60264019803f08be1dfc3a080d9098a027429a81610136262c16a80651e35026e39e834b064a026c120922f210a165480192de81371cdc3bf809b04d24c4c46440978316215201fc56f08be026401f80611ea9021e12784cd014a050c0a284ad027e00141a5803f013201843bf832502a207b405481210cfa0ab404b828b060228fc1448e4f1e3e3bbc7b48039017a3a5404340a985aa019478f40a5807e0264030856f271e117c2668f548137164c2cb859504d23a3a01fc03f01331cb4002403f800a00fc1a58099043e1dfc2af846d0a6a105493884a3064a15bc22f809b09b21d0403282d5014a0314256815d23821f2c2fa893322b612ac2b08eb126de0f3c87e821b1be63c547898ba517262dfc22182a6814b1dfc2af846d0a6a10549388999023a02a4499409b800a00fc2518099043e15bc22f834b24e2026c10f877f0abe11b429a841524e20c944cc80a50596019416a8e2f1e223a2427b80e9251637ca052c34b014a10143a091ab262502661208099261a001401f80c90322041417582cb095a298416a8e5f1332296c02781d706c62322082c0db10aa266405580ed0fbe1d044258104813300141a5803f019206442af877f02ca243c09a81e101320bac1658a27095a00444cc804f06d90266072818b0131064632e91111391062e1a581e10dee1d048d541358af222a43e18005007e03240b284a3026a0d5c0b6c74100c90596067938f0482215417582cb14c2019416a8a5b099a37d2064c005007e05944c5834b0abe0c940b684d9261a062c16d86810e6e1cf451186f31392079498982870c8208642978403019212b451984d700ea17d20c5cb6b09d22d8a0b2c98b02ca0324256872082db00140b680c90696026e06285f501b6026a0b6c005007e05961a5855f064a02244cc4135973e2e745ae8ba50ec22e9a04ec63b26f1022639b873d14461bcc02a931280cb04d4032403f807e0224002809d09b201a63bf846d0ab214d4938814f02d2456c499873d00ea40bc0ad8068813b0c94002803f069602243bf846d0ab214d493880e7013a053c05284050e821654989904d235615047d4414f81520baa07dc32526de0294368409d800a03541a5803f01121dfc23685590a6a49c4067938f08024b0408e82c3091217d49458933013a01d43a0857911521f0c07d8105826a0d5a07dc2d501f601960328b8681f704145cd40e78efe00cc06c91fb0152243c36482ea81130014938856f252a4af405580c5069617d403e80db09b2474201fc0e701124c340b28089261a00fc674823e81cf0224986803f19d203ec002824501c20d6445487c301ce0d5a01fc089261a03ec122938f019e00143a0803f02ca0b5442a82eb265e01140544119a45e3faa07dc0050112053c9868741006603ec5f7830b19d204642b28167865e39b20a7c089000a00cc674823f261904d6032816681cf053c5f78e7316d50226044813502ca039a0b3cb95057e2dc20b2c00500ca093c08cc0330e8203ec08c40c18dce1b945bc40338e7a1cdc3a0834b0efe00cc0f080c0826b039c00280e1011204d4122814f16d60cc45f7853d0616279a0a7c2bd172e2e3418585650b1904d615b800501c20d2c3bf856f01b21cdc39e808505f6030422f80fb1eaa1334175823d19da046665b8cbd11f232fa07dc2bd172e2e4c47c8b8a81cf4f8404440e1864a284a01fc00501b21a543a087370d3203544c5834b0efe033c3f484ef04ca0ab435e86bf05d64b3403a88b3007d030601d84ee8113001404480c100ca1d045c340c1800a0224060867f0e820b5479340c18182325c66a86f11991030682b8c990dca3252044c089000a15bc0608741049e0adc22f80d91eaa1334175823d14b90306044824f0181035632c866511910306002834b0efe15bc22f80d91eaa3c6c39e84c5010a47049598241210902264c58005019e1fa41328721049e00ce1a5877f01b21d0439b873d245e00ec0f284ee800b001456580050066022406084a3018614ec55e40c386a62b12060c00515710266519899881130014565800515720ccc2b391bb159101f62ac898b25764af42568267146501ce58e86f115e501a603a816924e2156436780e30e420b0c4c591f520961502030c061157d01964a5894680ab0bec9434033906200ca01dc6710cbe06ea019c03b271e033c2ae8005059600cc02a806508da49c408e866f04ca1c840b782f7203a0b0c1d383a500e6))) (q (q (ReplayFast.packedGroup 6 0x4d6222dc31f1855112e44582ea882309741638c44880704cc39043e3863e1dfc92c92a30cba16e2162c9f7128a03642f982c486c33e143fa934085d317cc3a2428384ba0d0c18f931305050b064b58c2a8547097416390450c2649b2141c2c925f2125a064c6bb2335001600280c9173a0a0c15185170a7e14e41c18b2f177a1cb420a8bc516ee0afc9f0835709b22114803882f0e822e2c44a813301350a8e00280c9173a06845a4830705061594736832f0e822e2a141c005179206845a480c9173a0c1c199805d80ba0d52138c30b0666159c2ec82a2846714f4a11409b81360baa075c307060a30b2064c00501921cb40758bc88193100c0028bc304662f240d08b4901920a0c0c38bc6819300140d08b49157a08cc5e48bc508062f0c5978271019108ce00280eb8ace068455e8b4923a603aa0b3cb49157a474c5974005800a059c11982e90aca49d445487c30e820d8420c82c118990d861f18ab685d3059c2b7800508be068429d856524ea227c43382e902e22e942088ab885d3159493a889f0fea49f406b8aaf016e392a119c167000a14ec119891d159610645f6423382ce00140d0856524ea227c45187f5118e0ba40b88bab04662e92174d27d167a10ec119c689117d059e2b7800508be068429d8b5106b222744548f83200e1f0c0b38b570e822d0c1198171168a0d5c15e872d16a508ce55880d7164602d472541678d1230e41b082e9168502f655c867b17510016002869d089614ec05e8233060e159448e8167173108ce22d80bd834202f42018ab91756159449480b723aa08cc44f8b2b10ce214c8f740bd968a05c405e444b8a760b2c3a080db0896116c2b2927511461f7c48e92ad1595116e0d0853b284e2d5a225c2cb01b61d040d0840315722eac5a28929016e473a05ec56524ea227c43387f5113a2ac45918b57132a4d7c05e8b4116aa22945a54021860e4984171802088872d4c93e8b3888772d4493e8b36882319349574403849600121f5c2c313310f8e1978c4c86b71a341ad43dda83a15c21edc53b10ea210c8d443a189da15c21b7c56723ce1e6a010d27d017631e2002c021000a2d82141c55f120d02e605c8c1484e314fc29b8c15120e305a064d1c9251a1fd45e3889f101e03242bc41a3900616fa002c1a10042001455e8b490b4e03ae0b88b2e8173484c6074021804202e407581a3016e2db429d8270834703ac05c8021000a068c57440eb8172068459f40b9800a05c40028021017203ac14191b717d6205c59d428381d606845aa817105050a265a984e916950a0e5918ccf16a103ae0758ac90347139c0b88aae81d7068455840b9804202e40d0828881730dbc01080b9000a1cb414181a309b206840b8856f01ae0e84725845b0c4e03ac8db85a7184d03ae29d8c550aca037c075436f804202e4396899b034706841d18b2103462b7a141c00501721cb40d0856f02e2035ca0583a11c9e392c27f845a817300140b881a10042001425a828301be02e456d8b1d09ce2b4205ccac901722aba141c2830aca49d445b889d0d020f6a141c36f05050f6e8038360879f1a245b44381870210121e5c6490c9a2d521e4c6490c9a30ca1d2cb5f09da2daa010c005004214ec0b881a1074a2b2c59e83a7a3aa2d5a1d2c5670aee227c3fa8281074714ec49d43a1926a2b4c05d8ade870318fc1804021800a1cb4407856f0702144422d8f55216200821c0c3b300430014483855f116e1a04407872d0a7600842b28577113a227c80387f506c206841c08060804300143a08e5f120e157c45b880f0ade447c010438181be0a02010c33f096a3bf47aa84cd099200841758edf1e861f942f5812b1cfe03cc75e436f867225e21a9c56306a50cb6297832c84531a741144055863e01521b6c4db11a90cee19d88e086d30df44e64191860a0642098c1a102610d961e79066844b0c1c11243538a7222d2196c52b0ac10bfe281888c85eb0c4c45c42c1865e2e4a156c53d05590a864a282a0855b0c2c3ca42a186460b143c8866111910a6e19182c50f250a5e3249384852714ec1b2428d8c9222ba145c29b0c864a22138c5e5114e193c28e88f084672e745d485e5168903d61988b3d179249cc5ab4005800a2d84002827101ea0cc41c18879178d0016002827104660a2659f81a316d908ce00280f504e214ec2b2857711521f0c1194287964a2db44f48b6885072b2c59e85a716ad09c613880f5000a0a0c5b08bc90f8e266c56a4283850614ec002827101ea2dbc48e8b3e8507001413880f50a7615941b2857711461f7c141428586623132141cacb18c22d5a140cb3f24fa2c92138c49b269d099e19187130f2103d65ce80f5175215942f28005168903d61338b5d173a14ec24d827081731ddc0a583fb0aca14ec0528577113a227c41e87f51f0a49549ae88511f2602e407a81170db61fb4235427192762eaa133cb5d1656068455c85a71689099618388ea84c3126c0bb423d860e2ac2119c3311ce631345aa41a38aca1792025c1a3009e012c4cc422d80862962111c3c507b5087e049838107e103ae07587f8840b1dfc29a420388da249a0ffc473084506f62cb8fd4836b4c64a1841b388da01140d98094808b011c02284aa836701ac037915a83572c9492a8b6c80430084009936f0be90686126800483230c441878c0a8317) (ReplayFast.packedGroup 6 0x1afc191919916b2190c4ce8b63041e0b845b5419f8662036434086990d2a05cc35f80eb03b6067c396808f041e0774564420f946220d20cfc19f041e2b241368b3a84af1f74630420f8aa20a6a0cfc331033e318406f844b0fb507761fd80df0ad244ba0cfcaaf158e2ad415f927282770af43f041378f8e2f22046c08d0177094c01c408d811a092401c408d811a2e8c5e08b6701762f94185813b1722067c5f381370f0e269a0cfcb91026e1cb45eb856901b21a0419882b915862934435834e82771cbc5f38873158504de5be8077158502ee0468ba3178200e40ee8b91033e0cc409d8be70ef204dc0ed830706620ae412c80bb04ca2cd4423919b23862064415893c8277126c32a8b3502762df20eec1dd094605da0eec72f17ce2d3c48c8ac28177152405d826f24e5067e5a793390946021c4fb8b7d166a166c5e6413796fa4cec92c895d166902360468ba317c600e4561807716fa1a745f381dd026d02365d18be317822b0c03b8b7d057e0c145b38331069e211c7c2808d26fe2f92046cba317c62f04561807716fa0c145b38331057e0d3c42387f506be2cd4422849b250900e612b8175033e00e40468bc3174a2d4410782a9031a1cbc5bf8b93065e0ae40b99273166d0aa65a88bc30aa22fa41548b6906620f7c59b835d24e6190c15f8ffb06462dfa1efcbe905522da45a88bc30652466c4e7864317260af41328847103246fc05b8ac485532d441838bc30a4e46f419183290d3e1a845bf8b37087650d42a487f910d22b148cc82e10c8626745e7420f811a2e945f6833316a22f0c0b99261166d03ae59189491561023612a808d173a2d143268ab9016e05cc47b8b2a811b083c0c6808d16922ddc0758abd05522cbc05983df17921cbc5c5832f0572259c1a7840b8266212c7dc82ea87bf0234107836105532d2411483de811b05cc107808d16462ac49018333065e0aa4201c72f16850236107817301ae0a9c3268e531c96160c1b082a90a4e46f4396878d08ba428c04683672636073c1f943d585722ca2107c173041e0f545a483df9a622f221eac2a906c33dfc698830916450aa65ab88d91679083e29391bd06460ca4340869f0d42083c5e28b2f16ee0afc1ab884710961fd44638cf111b62ef2107d1bd0d3e149c1948323041e154415380d71c96160c72782a91c660b5443287411c4e023c1b384b91c850aa603287590b6226f4728420f96a6110c59c864d0ff2152405d9306807309040cf803916d22f0c107849b17da21cc562420f974a2da459b8949158900e60cf803902e62e74597830905523dfc5e4414d9e5e3d441e18e028073067c1b08039064e15447fd86430f2607b41208213041e266486f814d07aa100a0a6c58302990ece346868916dd05360a6840286e32cac0dfcb9f02222dca01cc19f06c209041b881bf00720f541b84039864e15447fd820f042607b41f0845d07660f7c353868d1caa3bcc7078f6d007248d400041bf86e206fc1eac6a70d1a3d720dfc371064e15447fd820f0426190c0f68583029b1a9c22e83b30d1a371c6e48f3b1ece395477986b10816053491c840f118e11ec3ff8807107e3b0c3e680011c1e06fc1ea8f031e9a12dc815440396ba46445b7437196ba2dbc1998b5d1566480c5924361833e0aa62a8894e840f081c1b8419f84ae05d40cf42a7854e02dc05a8b22854f2abc05d8ab0833f11fc3bf819f178e2fac5d48be505521cbc5f78ac906c22d541e58021054d0d861b08b6d12920a9a1b0c17310ba2cec5c19321057e4bc2154cba9172e0cbc5e38ac924060a9e0b98b3a833f067c12bc22b1585067e20d819f08fd069637382bf1369067e2488bc3157a067c1538b611ce6211c12b872f178a05cc597836103490a9e248819f17862af412b872f178a1dfc0b9885d165e069650f8b76833f12445e18abd04ae2f0c55e819f16c20c2c5c5832f06aa211c7c287f502e62cbc2a5815702b248947c98107015602bc05686430c8e191436c92df16ee0a9c08486e30349067e0cf825796924a340b98b2e833f0d2c1858b8b065e0d544238f850fea2114417877f03c205cc597854b02ae056491280ab0c8612545e282bd142a2ddc18f934b222a086412b819f08060aa224ac107065e1dfc06c869f0b5627e45bb825905724902019c325006512463bf8491158a239c5a8849517261cbc5f484a102e6217459b8b7f256a4c82250cb691292127e0b98b36892b0cbc0b99203166d124618591af11e623d43fd87c31ce612441208ab3264205cc5924491861646bc47987fb09222ac493e8173155d124618591af11e61fec99088e72071106e5d18b9d174a124420d40bd817a2e72248c151113111fe23f849102e62f9a248c47f092205cc5f2449188fe05442488899174512469b8847f02e62f8223fc47f17922cf45f68bf3199e2b2a23fc47f09222f1c5d48b3b0666480c5644491a6e2106c5ce447f97862e9459b833324062b1220dcab9199e2caa0f5c1eb0e95099e39c85b10836099a23ec39b073a19421b0c25d03260c7c1b0447386461c544d9421799d61c5431c8295042e3e3a013c0271bd90b26164897c88972084829433d81b217cc18e877d067a1cbc1f18a39145e42140f2931328524dcc4f041eb81b21a5434e834b0efe1b3436a89f7060207ac964844a88d7184c3904463858e)) (q (ReplayFast.packedGroup 6 0x19540f5426d96460d6c59b426187ba1ac211ec307190504ee3468cfc804304ec5ac802102762aca010c13b0042098411e813116d6138c0d0834d0ade09e41628177052e20c4285914d08be2d8463b889d1b42367c1368b6284f308f4a0891c30e2a20c463b942716dd08f65b5823d0936504211ec23d164a2cfc5b78963123a2d6c29c841116c508f611e8b3e84c304ec0108b6b28222db4185853d0aca39b42c6832f16c6027c5ad423d94522dba09dc13b156a04ec11e826104f2126c14642d986521df446b897f12410a364cd8b8484f30b6c4cd868101b2300a11ec13b047a22a43e18e73170508f609d85a9170504ee13c813b00420d3411e81a1011e158ca088831157a14ec1fd8939082e227416f82dd026e0a5c55f423d869a0cc4a08828d05b2023c2b1823d0a722afc67592bd0c8602ac4b68ab085b3105416c8539157d0b66198856504790a360308415217d08f611e8e7884f30a340d081ed027600842b79411049e20c422f82970a164e4c3f885791e5a22a443a81930f863bb434281790b8e09e416c87ff05b6271c34786910f562f3c5f486dd08d21b2a259c56f114a142c9c98f54852f33ac10992bc851b008409d941106620d341468021027650442598297096e132429c89c7179d132625b813b0042504425982970662271c5a88bcf060e13a44f344b782760084a0884b3052e07ac25b853913362f5225bc4b713362d5a25bc9b105090a5e1a68ceb082a027c95e8643052e023a259c4b3096e0a14426887506b214e44e3899b19e607ac67a44b7938e266c62881eb18a512ce191871519d64af46248643015625b44e38c50851b00140478563051a12cc5318005069a023c2718563280639e444e83071f0646245ab81eb04a912ce675809f257a190c14bc0ab12da501c5a1428d96a62f14183853b1cd904ee010813b28220a5c0d080f70ac60cc45638ac9034242fc146429795ba2b1c56483310a7a0d342b783551356031442686d910ea500c047800505ea2afa146c271055a2b2c15e80e1156d04ee0109411027604c41988e6f138e093c5f5413b866215bc146898f1cde158c198813b16aa0a5c5e9413b813e4af40558bef172e037c09d428d941a0a3217ac46d25764af49ab803126390a364cd8331051a2d5417a8bd2852f0c1c14b42f5860e159414bc5391cd90a36002834d0ade11b495d92bd26ae00c446b931d07fe1c0c38b81bb0e7a2fca130c53f0612058a0f1c1db05e903563dd82968043008406a828d16b22acc130813103c60a0c2b18b6116b649d4197889d24063e0c592927b09362dba130c34d0ade2cfc1308307094f3dfc5b7428d81aa008414684a7156a078c55e853b0b5e2b2c1a583e2894f271c010428d81aa00841a6856f04c2271c5658ab10ace0c1c44340d580420d342b780d515662ad456483310a7a39cca11828d109a2ac455e887502620db494b8abe81ab00844e38b6d0baa2dbc2538b3f02621cbc06a8e6e894f0d342ea8b6f0a7a508c0e6832f0ac62d6c3a0808e89231c3c0928434804312440108b7f16d22fac1988ac509422f0c29d9203166e126ca138bec8043129c2598ab526764ce42509259155e2ac455e8643004112ce2598b5906620d3425b800516ee023c29d92030ac639b4593830709462d0225bc83114222d045128b2689670d34256c56f267605da253cac916da129c4cd8bf2894f26e406c44a18ab6411a248c4910e5e28342ea8b6e892b49bc45444918922125406c868116b60b6c55b449589222d6c55b899b173112462d4832f061639aa13dc30b137633420f8c259061a211c0f8882b04f507c63bb8845108e20e47c281f088ff152ca11447b8c8639da225c18b1c01110e19583008317062c0a6441b9c064e9c1dd8dfc881f01441c840f981f240521efc5f30375099e0a4871c8253003c094426581b6184c17541eb84ca0c8c06c82670d3207aa1afc667128a267434c85ef0d8d0d768f28315904e10f2154c31323610a6e4a8829a8543190c0fb429ba3c2255c38885b0852310f421f838905031004015426f8fea4fe40a985191469012e194855f2342012a136c3fb026d099e39e82a084cb251439f8266830306043fb913083030444375818082ff119c26f8a2c82fb05f40bf883884af0c5c18a8b22841f0c4418b8b2683bb119c148419f866623048c441378ad2328207acfeb214217cc917874b098a47ea05dc32310c500e605d803881d71bc442b407d862e21fa01cc039049e01f205bc1731679023606f89f480fb00e4124808d007201f45a48b9d16c202dc09b407d816e01f45ae8b3f16de0ccc0b99261164901f605b807d17562ae448c8b4480fb067c0b980eb02e60a9c05b81db041e077405b855101ea063448c825700f903d648c8b3d17e203d41ae82bf0c863ff45c2420f83b60cc45648aaf159615442a4835d24e61de4321826f1ff60c8c55a41dd9f022fca05bc0b7173a2d245b08abd0662076c0ee80d902e61a044c08b2e83bb2e745a48abd178e15444a280d90b8a1a0435f832301be26b41078b77057e2f1205bc0b703ba2d7459f88e71565077605b81dd168a46dc55c41dd816e067e0b980eb0c9e0d748db8aae816f02dc5a28b5d1572067c1368b2a833f126c5d440b7833e2db459f8ab30aa2251418380b709360a0459287f90a9221a406c85c50d32) (q (ReplayFast.packedGroup 6 0x7ac07280e106764af41d1841281c309ac00081eb045e039407182dd096a0d1c2b7850b272636dc07087e90d2d03860f582dd096a15bc28593931b6e09ac000822f068e05dc18c8243060203842ad88370f6612ca0f5c2dd096a0d6c1ed81eb013e4af41358001048202c4175874883d70d6c1ed82dd0ade22941c1856304d600040bb824303d50f6e1ad82dd096a0f462b7850b27261a0a1adc2dd096a09ac00083470ade0d6c06c82310d421d14190831902ed0d6e135800105ba0cec25a937705461d2219dc26b00020c6e2b7824702ed0b7e30c86250375085e5f78be90b0e2f120d1c1a316750556191821702a90a263fa91db22b22d52113c46d0aaa08141ff83dc81c30a242bc889f1f0a089c56480e1157e095c89f42dd86360b7a144c0610512475416e431b84d6091c00042df84d600042b7808f000a0a340bb42dda7422ce2162c46d18950a361a3898b0fd217dc9bb85f4850f4af409292d68507500c93a8bc481c32fbc0708ac684672f4c5e78233169509e65d28b45039a2ea20d5d101037502d629e853917a502961b9882c80430c8c991400180022d64010831b000202940d58279000a2acc5b78b6916c202d45b68ccf201d02d65b2856315664cec92c9213164a190c16280b507b60a34480828305b909e6052831909422db45598b6f16d214f42b38171164a4a342bb8b3f113a227c0988f8305920b720d5c00106360084052817103562acc5b48b2516c2333c13c8b6c83570084000831b014a1cb42b78015131e158c5b48b6d039a4062052c0a515662dbc5b4856702e22c9429f91d30aee2cfc44e81311f061a2444d40a58ade2dac052800516c22d9416f853b0ac615c444f8f8502e20a1c22f84b2814b2da45b58ab30ade00540b88b6d164a02949468b63167e068409882df0ac645344b791ff113e190c36c87f503560d6c9ae431b800200840b8825b84a2096a146cab3164a475c59f425b95662c948ea8b3e804300040108b5c8173167c657408b8a7e158c2bb88a3118e1a1c27187df113a401c43a80df0d1a25d49b484cf0d661ac42278917015a02bc003808b0c1216d429183fd0f9222f442c86530db6096c365400181722ad41e880b900420cec0988b73164e09445bf828d170214fc2b185771146231c34384e30fbe2274803894d01be1a3448b84cf26d2275c12f86b3005e001c00080ad16ee148c1fe86030f5a1f24418885917061b6c12d877a851b02e4010828d07a22dcc128831b0e5e1c941a5877f258a07944cb43d181722ad401080b906762d048ea8b2686b7041c05589c0867705c45b9428d81720a3455a432d913e0db2136d255244a02ac4474227844e2d542088b3a844f03840d180a5043b2d2c9468bce83472c8c0d18b3681c32fa45a9928d167102e610e80e1044e068405c831904a20cb212fc0df089d089e113800501720c641a580d90be61d1431e8253245d089e00a817101721dfc06c825304be48bc31d936b11ae089c5638ac9155e029455f4227844e0cec13680a50b4e2d2a19dcb530b4e2ce2167c9c3089d097e917863d067502e612680b8826b02345f540b98ade1cb406c87d324b2263c2b18171026a02e412981eb88be07aa113cb550b4e2cea111c43b178507ae06b8e4b0aee50d4153889f165e2d247d38bc6826b15bc39680d906961f4c92c83670e5e0b3c0b883190efe094c917863d0c760c0412f81350e1e4d0c14e93f1209e120209ac25f01b21a043a89353026a036c0f58ac515920d6c55841eb983615bc4c785630aee24ac44e88a310421f7c463822701da00bc0f584db276e2d2c1ad8bce83d707ac2a986b30b6a2eb41118f4308523caa0f5cb3723ae2d4209acc1b0ade263c06c868105d604cc445814922e2034409a81eb06da2afa0f5c89d113e22047c28fad159e2c4456b8893162904d62b1856f0aee285c44e8461085218b41f984d901be27ea070c21d004203842b78177064204d40f581a1065b0d2c06c922f0be607943a242f581b617d20f5c255026b15bc0bb8135049e2ae40b0857911461f7c1969223257904d63bf856f02ee07ac4c78135000a04c417a832d83d64ef42b2832c85eb1dfc17a88d70e2e2482196c575113e3e145d48b9f168a0f445d3416189c62e9a09ac00506421364986812526ae0cb446b40e1843a0084168813504f215bc0bb816109aa03842488e5f0aca4ef425a856f005215d445187df03260c8455c84cf26d201fc05581d701b217bc2f68a410d49135609a827917522d141ad8ba482c304d40988254826b15bc39781771cbe0c84219870d0c3616542c9872f0e5a0b44404819b0bf604d4469829502c2075c284917126a64bb4948937905d51056271925e843b1054010821c899f037c4858c74874705a484f421d9fd2133c10e817109aa0e8c59744d58ace156ca0b9047166e2ce436186a30c862404675887523462cc2267c21d16562eac99d8567114a4c345cf853923ce451210ec21d1756266c55c421d9fd205c459d8aaf043a2cdc12891dd16450e862b283a089930a0c25bd27b170d11a60cd85dc882b008420a8acb06721a4c29f87a2882b266c2d38b57049a2eaa208c60d23b50fee26d8bd487c70af450143dd870e232216fc4e316c90b7693d8b5a858b2d8c26d8b64852f4c0c5ad427986460d2c38483e30f220364927896483d7) (ReplayFast.packedGroup 6 0xcf45978b3716662cc4591856309b6092a07dc24d101e005424d8c0f116e1a0404f82530ade00145978b3716722ccc598850b2726158c23386eb01f636cc6da84090aa5027e135824d063a094c19f809f0e5e0cf40d1409f849a0054407815104a6027c002828d0262088a04fc26b02a204b4187853f0ade12d49c9850b013e3afc44f8111007e1fd49268bbc84bf1a349b4825f0d6202ac1fc8643263214d2126c24d02e2094c1ad82cf16d22c9459f928d15650b3e000835b06de00b4107825307062c8c87a8b4b1562333c5a4856f0aca16a406f868d085e22744fa8643200e0b3a1c1c00106b6061c1b7c02d041e094c5a88b37158a052c0ed877704a61a6c8ed86e70fe62fa489a836b8e5e2e4a1adc00116aa2db459d8ac90296076c18693d323a6476c06d851f0ac61fcc1758bdd226a05145cb415b805a2ad2038c62708aa25541be850502b60fb403784131cea01c495b4353a27a2782109d343238e1414a1b41a381b21dfc962863d13c24dbc0d1419781ee2ea418887770b2e2d745c380df066a09640cb8b9d0cc60cec5a284ef03b2084a19dc0df03b6084e2928520832f037c29e85630c3616542c98597124a29345a287bf09e6228c63a84e12776065c1098b9a86430c142b18b9716da0cbc15c80df069e259c422857309721f1218dca3717a903ae23380ea8633148c22442fb97e624545f842f38baa2e0a170cb9f05bb08cc5d442b1978634c45a442a996c22da44c48b6c854f0c1420b42a196ca2db448a8b6a852b2d7415089a70e5e2d6a0f4c89d1f0607a48a28bab167a0a545f941e991521f0c44f819116ba2c945b781e916d90a8e5b28b5d16de254c5b5422396ca2ccc5ec8bcb04462d3206acb6316ca2da45b684db0ac60352150c5650541079e5b781e716d50a860028b6d16d60dac5b2429586620a46187889f21d222a207dc4db01f504962a5812481ab151c06a425f8aca097a147c555052107762a181dc851b00145df42878ad646520c5c4d90315082e001820a8507298c01c427f870600e207ec42901f909d618482e0818b150c06242738d12244a130c27504e60d4a125c64d04c108d611a8cc6845f159c1174059886e016211accd304670e7c1b6422f86661e52114c6d904ea0a844e4411b9996046c61a4223a26609fc154421d8ab61d945fb8a1b0f1d084e33b92a483f317f406c41eb931a15da0f4cc2518c9079e27181b78d120dba0d1d0a113b9029632180ab0149059e3668fe682ab09749364125862e1fd47c28ce702ad048622284bc8237061c66341178926108a070c6fd01c103ee29c836d08ce4342058cbbf17ba229c5a6409f8ac60a0a031c47101f5012621084270d8d00b6016804904d60004031809f0262158c12282430ade02c415b81770ab24af4055821327d20e0c2bb889f1152219c3e18357173a2e945d48649233102c6016806300921c3c143833a813f09ac00080490486018c2b792968093048408b811b000a03dc2b181670236045c1c1800501ee158c2bb88a90f8622747c1802d00c61c3c0b892bd013e09e405883af00920bac146891d0345046e01680630e1e09ac000833b0642049404f88250fd20b440fc811b05320bec0e481cb1cba08d47e9411780c600b41918f9c817b155c4c14063822e1594016826b0002018c34e824b048a08cc1468383036e247405e406384d60004120806281c31c341444063822e018c2b280e1269e079c190838304f215dc0aa889f11520c2c2ea8f850f860d543c5832f051a436414741e7822e00142b2806301c24d3c047802d04d600043be83230e1230ac4e482290c8607ac29c84db043a0bca070c56f08be159401680e102e2059e1c18577113e219c3fa816704460a9c1e591ee81c34cec06b8167054e392a031c26b00021594124826b000208bc0f481e703c2045c002802d068e0b44123808f01c20e0c2bb889f11523e1403187c3054609e40aa830b0f160d54197828f97160f245c94155978e2fac564841916a9038617882fb0e1205547c7829480c709ac00081e105e20bec03180e0851b0a345ab415585f627240aa816e851b2f242f28bf28513069c06c423384d6000412584ac836f2d545a285d516ad06be7aa8edf09723d0a08bc117024309ac12480008237234c4ea86fe822f00b408b826b00021c9406c81a70c461c34396856f05a2091c0cd88090ee605dc090811b0a121c840d782b0822f09ac000802d022e0c6c12e8347064206dc8408606822f00b4168826b00020904135800106761fa414488d30bee00b42508247051a07ec1198117026615e41358001048e08cc2b1889d110212fc7d6851504f212145ea4289805a1c34250826b0002091c19d828d03f608cc3f483470512038c072822f0cfa0a3c34b42898dfa0a343b28ea70e9e4cc42fc8f67088e3d1a119c56f00520fec26d8333046508de5d4935d165508d61a38231046e444c0eb819b034d087644e88a91f061f0c0cc81a3189a24741978b9883d72f3c5cf919117a9068e5a1927b16ad066625b8baa822f0d1c0b740f3833233e2070c0e1155e456456440e18512068a031c4b509b64edc598821d157d00b6135800104920b7425a826b0002086c2b781eb047208d4070845f1eba3bf42f481691dbe018c1e88479213e17dc01681271d7a03cc08b87e70d5206a2070c26b0002))))) (q (q (q (ReplayFast.packedGroup 6 0x3f404381e882a312d40458001002a048c5b78b5d054647142ea8b6c8247022c0918b62825f022c000803316d24e2c5ae4033811600ca091c00101162d74182801516de0ccc08dc5390ace27f2086cb3f23a62c92063c08b00022c940638b6281fb2cfc5928a2916b90266559808b8116266c04c808b0672504c49840b5967633c45e940998116266c04c853d1276022a04cc1710116026407e80b50cd6466c564410592a62b1a05ac08b094602d207ecab10f8e2ae205acb0505262c3a04cc08b0ace000455c8a211589022e00a80fd167a2b2c0458131074d022e00a80fd167a2b2c2b1808b23a62d5a045c015021a2eac1288563002a022c08280fd167a043404c87511756000487a8bd5062214f42b78577113e1fd47c28c2526ba1e2408386d9251e0b4c2308f1a8133005400090f517aa14f43c2826b05f602d45f88bdf11e6026443a83a11775043600a8001011603f459e853d06620a441ac408b81fa00540828bf3167a14fc0458bab066220c45ab8f771595022e00a80fd167a022c5ab91d51595022e0f680fd020a00545f9941717da04349098bf1167a264c565808b0261043600a80fd020a2cf45f9800117aa04440868bab066219e2086c55b002a20c48d98b570c86078c565410581fa041400040c7818e33c2082c105002a2cf45e48acb0aca07aa082c0150a7e14ec60b40fd800203f418880fb0a7a058a07ec01517e603f456580fb138e28445f640fd802a000400281fb0ac62f2429d82a7137d03ee0a880151fd102d600a8bf3170a46e45f840b180022d844ca8b2480f71fd418794010b860432038c015159500ce5b78015802a00cc34e8000802b00b40d18015006603ec038832503c20d243bf80d90472278200ac1a3002a01c405a824110da01ec07e80b1011e0b64019801516f214e40b6823e816300cc4368b81006621b40258329002a45349ef889d114622a45a082b700ca1f7c3e18951024606b4626877516f21ce417282e70e3e14e409b83630bae0fe40eb882d045a02c207ec033156902d60198b7f00f600cc05a80d596822ad420c8b76816b0904038407b802a00cc5b9407180660002027c53b16ed00ce0d180150066013c396808f01fa126c219869d0e5e03643408185046614f42b1861b06ce065c082812f00e2198c1c3870b033a4a2c03d82db16bd013e019801501aa03f405a80330ac6013c737832f06d5013e02780fd016a14f41828033039a39b41978402816b00cc00a80d50236013c07e803309362fac05a8b5508322f1c2ae834b060a09ac3bf856303ea2db40fc872f172e096419782b9134e39b49f088450a32146c26c84e110722ee40ec837d251e12a4081815f060107d608d80fd0936271c5f540b58066005406a8033093602d407e83050ac639b4197872f172d0356396808e809f00cc24d834b01fa09ac0988563009e035434e80d908661cbc34085970c3619940c2853d025e4e3c3859125041504be34e8305002a15dc45487c30d0a0a52082c105156e0ae44d382ad109a4f0c43a807112722af206ac04f0262158c019849b01fa0c142b781f50a7a0354067812e81ab04c429e8563060a03520fac11b093603f45f589c7034309045b640d5882e0904154404f826203f406a8233009e1a7406c8681032f2afc16d8b62809f04c42b180d50466065c01980fd0a7a0c141358417009e2d8a0cbcbbd13122f3a06ac1310066126c07e80d50d3a03643978681030b0c8456440d584d60684019849b01fa04c42b180d5060a02d420b804f16d903561828ce9178e105c12080d48237126c56440fd80661cb400a80fd02361a745d2411b8066126c00a834b0efe046c06c84330e5e1a040cb8ab8823700545d280fd802a126c047856301fa046c0e68b4481fb0054019849b011e158c0fa86ad01fa15bc067811b0a7a0c44097c577215e227c3218f8526861e241ff86d904260e1c2d5411b802a2ea207ec015011e00cc24d834b0efe15bc0c2802901fa08d434e80d908661cbc340819681fb00cc24d80150ac6061413586ad03ea03f408d804f86961dfc192938f019e078481b812f009e0864338865f0b5503f600a86ad01fa046e16e811a81fb00542b181f50aba4ef42ba88a3118e1f7c44e900704d61dfc9c780cf020e07dc1888233215e319c32180df04be1a3422780fd140907de00a93bd0ac615d445188c70fbe227c43d889d200e1dfc6658c6d08ce123c1b9825e83eb2e744c48ba8830b2c141198b008247048c40f80b101c603941f540c78fea0cb2052c539060a158c26d836d08ce39b49f0889f05c60b941738261103221ec114881503ee07d424683f9014902c605580c704ca03b2019c0330345026e05580cb018e0bd407640338936026c0d180b1062214f41358015034204c42b1891504662e9c5e88033042e09142bb8495054100ce9388015174e4e3c08e841716d600cc07f87208163026c5f7801517520afc9ef81308137026c0588b53030a2dac0c3824917d1061600a8ba713760a12058c09b030a46e204dc01517522fbc15f81a306ae2114423884d200e3e1443a809b000a09fca0180b081371dfc8a6857906b207ec26c84ed0a2e02d404d8bb911ae10041c241a3802a4d3a07dc02d16822e0c0c38b7e813f098c2354015848e000407d824d101e005424d8c0f116e1a0404f82530e5a) (ReplayFast.packedGroup 6 0xe3a114c1731659020609c85d7104e02041ff839083271b6408381928447152c18483551972211c36c87f5192210d203ac07521a9085e01c8217142203f210bc039282e4082109c9a70816259a053c0a70601082e1a9830083ef052c18281f683f3184c15a802a83ef02cc13741f58ab600e20f8c5970fa907be2f490c880e701cc7ae41eb81e63e2a0f4c66d12b5079e18489050d090796163860083c713f441a41df863e32e40fe86d9051507766f586d9020e0a646f48de7090e163a0ecc41b274e0f1c1de8f40839b3fac39587d300aa02120dbc3d92045068e5d48b730de22e7a0cec2ed26490666374820a830f063427e855108da061a08cc2f703c2079408c40f58b6203d20c2c1852311064e3bf8193271a116a0cbd0ff0317422c17540c38a0e114c41a400b8072030c0b98b230316211c7c29225018628040c588470c86002c5a3418b865e3992005c0c3069a023c500817316461fd47c2935d24aa3e4c1b3810701561b640c582b700160a642818583278d062e1cc82d11e1d030e061818d16a9030e01480c2830f22b417f418591120a1a0c1c04b017905c601480bc82db3e1c912416381e21f740a94161829a04348ee800082bf04bc06a80bd057e00a4091415b83be20e20a8c3e7008e0e4a000c001169d05360008b66826300045e6412f80022e8a091c00116f904760008bd6823700045c8410d80022f9a082c00117c103f60008b3481f700045f240d580022f8a063c0011765030e0008ad8817b000456140a5862626ba04dce05039e3c6a035c07900d60fc204cc0e30c25021e2b487a111fa23fc7f787bf063212ea03bc7eb09ad01c63c08783037500e6000803880c317bc391405da2c2240c3e1926880b3112c0c593d50299012e000822a80670cbc1888351125e146c0f8402d89be3b4c0ee4029800201da012c6a71d4100567c191608003021c000934e800b4d5c81291de8003012c00280250052000401680150572016413d8bea802b17545cb4001804a00142b38033005204c401285670002005402e853d0aee22741218f83033101760028171175100a6002802500520174016c02d05e501760148005004a01642ea8bea80b30c147bf8024805300942b38005005200ce0b88278805300041218029271e04c40008341000a0184938811d0bee4ddc309816e805300140128567005a09fc2bb889f1f0a01c42d18b8316fe295c5bb4005800a2844014800104820094016803300520094199830500b9013ea128844800b0094014800503f6013c02c802d0002026412291c5050624742d18b40813300045e2853b123a09145a9404f866600b44a9804f082901660128029005a016404c85a30a760ac204cc0d516fd00a6014804b84920002014c001013200040388241065200940168029068e012c0b88b73170e2d1419b830d013607ec05e8b9f0a721a243d1409b805a2dcc5c38259066e1df43bc8015033223ec480943310ea146c29c89110af21ea45cf8b9b09b20764383837d01f9012e014800100e20904012802d02e2012c2b38b73170e2d1403282d5061a466c6be8ee71e36210421881ef1c6500a604380710136029429c80290e6a07ea052c32901862e7a014c09b065200940148e690c865082014c4b50ade00a40db8024813700942b3919b0c86026c0fd82cb01b61a24a1086b10a2e4594461409b804a0584344855280e300040388099848e2e92038c02502e22e74038892880b309040004025800200540588015004a2fcc02c8131030e2d5a02cc015004a2fcc0008563039a022a012c0150002009404c824116ae03ec0168b85061a0d1c05281fb018e2e644d3884b0fbe026c4cc810700b21b648e140c7814a07ec00a80fb000202640168b85059603940718735002a2fc415f93e114964fb41619356814b0054000809904822d5c07d802d170a0c34194877d068e158ca0c80a517e22f5438380c71732130c19789a704b24f840c1884509b2138428c851b177620e41be81d901fb1edca1840c781320ca400a800104822d5c07d802d170a50645f880a517aa030e734865b12fe125a04cc015137e00540008099016309245f64099802a2f2401280010832022e1208b56810f091c0004071913a3e0c7e24061805a0b845b9403396fe34c45a040258002091c0128ac90a7a00545658ab9066600040198ab1284609245624033957200545658025159214f400082450185009600a8acb157200940988ac1156200145088060804b009455c8033238a2afa030cd31158900ce00a8acb02b60ccc182811a804b009400a8acb158e2b241388171157100960ad817100c201c4019813115822ae45638ab1000a34c45628377275a0092030c07115722afc5638061060a0afc29c822e806701c40828ab88003022c019800102e200545b78567013204c408640018002022c00a803316de026409880fc8003022c019800116d200545b78b5d06662d940028131167e313448e85d5109a14e45b6887516c647141bb83a50af10006000808b16ba0c1400a84a68067022c019808704b6021c01985630116000400a856f0d4e2dbc59280c715662da41e7853f061e0434058837903ce15dc5ad8831059a227c5b687f51f0a30943c494011e2e1b64083928f08c1021e0b88033896a022c000801502a2048c0978033164a2acc151853f06b2)) (q (ReplayFast.packedGroup 6 0x2841414285a5c23f620b3c16723790a0e210840482f305e42f4805f0c66203440986df21e50a06455805e84ff115401c427b801e0e4a13cc30912f509be22c826e84e34bbc86d843e84df13ec41a402d805a44fa135c1f91ea109962298e7484c71b341ef40878d12021a130c9ff24ad097e1748fea84b7011c1c782518a9a1d32040c08122b5093678e8f07042a3c32005c3c30015092e1e2800a848f0f0400540838106002a121c4eb001508fe272800a846b13740054233877e002a117c3bd001508a61dd800a84430ee40054217876e002a10ac3b50015080e1e3800a83f31814005401589ea00520f7c34303f10176199805c82771a4c09d4187a38a061a0c2c3330309017e02f81ee832f0f4c0cb410189a604020a8c5cd02a102ee05d8170831b06340b8407d8a9601f2038c071116107fe2e6840e8253006c09440818a9a11b47c685f9095640bc00780808387023c0e180f683b3114428e844c839b01ec02541c7a5f639ca0d2c3810a69045648d800a80b301641fb800a8007000c08a910f083a235a0c0c399001505f6445814901a105de0ff82d682bb0fd40ec800a80f301e486a41598066046a0a1c3f10d72002a065c0cb0826184c0ae9058821f085c0c140c7a516075a01bc5550a960c5c3fa8f8500fa0564912852f08f50056236899f2492080a005c00b173605d4063400b802a2eec0e68bb900162edc0d28331030207340bb8c0d06aa211c7c287f5165a031c449925526ba3e4c91280c50156041c321821505f206040a181a5066207340bb8c0d06aa212c463800b176e211c7c28b2d11263e4c3fa925501564d7408392250c86031c01c86d9006e21140a5877702fa1ab408781c6842b1b6464e92df1879071e32285bd0db61a1c06c85910d021ee43598eaf0ea61d5477781c71e3d043e1a5854f0efe14346218387135210fc1ff80f48017031c0c08143034a0cc40e681770d5a002c28180390a9e30341aa834d09fa023c4238f850fea2cb455d8961177208d45d7925526ba3e4c9128b4701b2043c08586e10916452c962909b214202b4376864508fa3cac377866e83b70d3412a41cd8302050c356834d046609520c0c0c702e606040d2c14316bd060655d821503022cb418480d90d021a140d281db03990696198884510424a6a0c0c33103022cb41108bb71612069466f854b1ce63ddc65c81fd03ce211c61f86d90c86041c3fa925503ef02ac96f4181965a085401c8221176e031c1a688310302023c1148331045e2c2461f81f7108e49a415f834b01762dfa117c039018e0854110926b08ae0d7c2864229842a00e41108bb70286031c639845700420d7c62c817f18e1060601c80c7042a20c45968221176e050c3a08b8904522b946398c2908ae00841af80b318b20604638422984422edc10a874117120af40a18f97165a0c241a788470fea08a458481f7807220c461f87f503ee499c5bf88a519b908a60638215165a0c2401c822108ae008433389d106be251448691e5266e0c52110c177042a2ed459681430e5e3e5c06c868100f6050c55d8b5f1772037c98881cd849e2d1a0a1c0151776031c34e822102861cbc0e68b89065e05cc11a8b2c8287031c5db82290d3a2ed4117822115764a345dc413f8efe13d446b813f02860b14140422f818e1a74110834902e602ec7f586810be61a7c7cd8357108e212c3fa88c7176a2aec59683070166054c46d890c834b337c0d28c9e844309045a34215802a2eea0e6c86d007104462c183671e8d005655d8015168e031c0888333189a211c3fa92930451005600a811182222ee200ac0c70452093c10a8b8904422edc0e680150666088c5bf422186160af489b4215849e073400a8b7f03c70b1c45041cd82222ee406381cd285e08a20e6c0c7002a0ccc0b98b2d034a2ed401c883b176d0446063817300720054063811122d22ed2088c0c7039a078c22b899f0221078e00a8bb4839b2cb400a8333018e073422b81e2839b2cb400a8333039a199c0f141cd965a031c0e6821500f614349354215802a0ccc0f141cd965a005419981cd0492078e5848c3f14d633720e6c0c703c62edc3cc81cd004227448f291110d5624340968f9b0d8e074475941cd802a31cc3e38c3e802b0ccc0bb801483570e242444015965a268c00a884482ef05cc063411180f62edc01c8bb10042254c5ba40c98a52161203dc07b2336032401c941702221b1c22b81768223184430d80c913a24c8c37c82f103550326064821681bb03f409181110261032635f85510b0a032435b876f21ad032606489d10071032628185070d7e063438286f90ee2154435d9169019217047c88139071a013421f863b0f4d03262a886bb1ff603248b480390af610f4110821527e242640eb407b8cce00e2005c03924d6153c1178c0d0e5e2e2419a821b165a052c39680d9258a03dc34086310c7a47ec00581cd06aa2114423900712c22aec5ba8bb90572084c06f856908a20e6c1ce87770a9626d4056807b01b9073610d92c50c761cac1a583350efe02149a9870f086a041c0e680ab2586054a005c34d0e5e0d2c396926b17120cd43bf8b2d0206002c11acbb508fe2ee2081c103088508be0e18835045e086c119803908ae0952119c831007108be41a8b5f0d3a21b422e422d863e0d2c06c85f302321d12115c3910b12) (q (ReplayFast.packedGroup 6 0x2fcc0138b570b760c7c5b782c90151009e012818d17e604340b98b3d0a96005406d88ed159500960038015159601345d5810d17e200945f9802716ae02245c28173058e2cf42a5869b1ef2204436c86e516de05545ea829d013102265f8804d004a2fcc0868bab143e02da013cbf1009a00945f98007175604340b98b3d143e078c5c24025802a00945b780e3000e00e40138b57011207843398327013e03340ca8218804f00540128b6f01c601345d58acb000e04340b98b3d01b602cc47687e10a8a0afc0aa8bd5170a184c0938472804b01345d58acb004a04340b98b3d0612005406d868510961f7c46380ed01662d5c8b4816517d900960268bab004a2b2c086803902e62cf400a80db10622d5c0b48255016605543f04025821a05cc59e8039004209bc93589d1003a2e145ef84d90db20c6a003c0250162043405b8acb002a00940268bab01ca038c10d8b99065e036c4c9814b0612009c5f9877708fe152c4fa835516ae07f405580af015a2114423884b0c8a1fd43ef935d01de041c003808b170a0964084815a81170d1c0cc81de804f01345d5830917320cbc013834f09860af40c68bf0804f2b2c00a80db0072212c3ef80ed016620c45ab40259732005406d8acb009a2eac5b78025004e2fb40458b3d01362d5c09088451096401c3ef88c702a603ba0b2c1f91edd054e5b7801501b60ecc7b7823303b104860268bab007239cc4188bf28137052c05988ed01da14643e08224811705cc0864027821a02dc0138bf30eee2dbc5cc801501b62b2c0268bab0296093c5ab92930ff60892013c10d0072115c00a8acb009a45a403d8021142205945ab87e505aa2cf4059904f1c5d00960268bab15960cbc0868039004a026c5f882bd004e45a40108a1116ae00745c28b3d04ea2f52013c10d0072114c0268bab17e60c2c1a888471f0a022c2a580b6804b2fb4086803908a60ecc3538f5c802b04845f6801517e6043401c802708a62b2c0b98b3d251a2d5c1208024802b043401c802708a6048400a82b7009a2eac3be80c317e20af415f8b99170a0d0c165832302de009412e81ad058242ac04990611f15009e0868173167a04845f68015159601345d58153170a0afc5f8802717e64a346128b57108e08761208e7316dd054e0868153043a0b2c5ef816f02422fb48458181048a2fcc0138bf1047e3d0c2c18f46848b08740868173167a2b2c0908bed251a078c5ab421d821a05cc59e804d17562b2c0908bed002a2e64261832f057a2fc40c68bf3251a088c5ab415382422fb41a38b6f15960ecc35380df1d55048600a8acb021a01345d5816517e61ddc0b98b3d029604840b78343068e2e645b7824f16ae4a4c3fd80df04490486086803902a6008c09081331bc600e4086815308ae05cc59e801502ca2fcc93584d910762f540118bdf08ce04845658569030212f4749888301be1fd45b79293048a2d5a0a9c121002a043401c8457009a2eac5f882bd17320d0c165816f17be422c0c08f42824300540b28bf3021a00e422b8acb049e2d5c04d8173167a152c9498fcf0115026e283926a811701345d58bf30616043401c8bf124ae24dc5ea4015802a2fb4565808b01be09245b7408b821a00e400a8bed08ae3a8a00ac10d02e62cf4565804d175600e410e834702de04cc04d845306ae211442388810fea0054059808a802b01345d5810d02e62cf4184803924aa4f340a98bf30a2614542a28107004e2f545f8801517be060411f84bc8137043410e834702de01345d580390a9e161409086f506ae3a8c04d8f43109608cc223915c824300e4086854f0b0a136410e834702de04cc0268bab02e62cf40a5850109f62f545ef854508ce15a41ab8ea31b5221144408121026d08760268bab0d5a04340b98b3d06122dbc198834f108a212c80387df004a2dbc56586ad021a00e4229858307661a9c06f81d91d4a08bc077402596de2fb40128aca82ab01345d582b7057e0af45c28155173105960268bab007201ec0108bf1057e2e120b1c1f91eb101360ba810c804f00e4061883102ea2fdc15187cf054e009c281858302c63b3c1c9804d142d058e151802700720d1c0b784fd02e620c40b1821d02f9058e01384fd0546160c01c80c3068e05bc37a8bf720020ffc3b48143092e22ea02ecd311655009e151834702de0ec4151834702de05cc01c8bf7031a009c02e881d0e0e061c257865b092e099a02ec0270072156c2c2818d106205d45fb82a30f9e0a1c06182a7068e05bc0b9877d00ba02ac218842121ae20dc29a84a50db20c0c232814502c6396469881651709058e0968b7316562e7c1b8885702c6002c1178eb4850f2d045a2938b16ad017602e82ad016634c459e405d850e390c02e81d31c760854726405d9c860ac4117828c804f00e42ad8585054620c40ba8bf70f9e0a9c1a3816f018605cc0c6877d0b8210ac216841d21ae207425286d90726051402382a9056201740138e4280bb0ab40598b27167a0f5402e42b193be393c0748ea6804f08bc01342ad965602cc55c42a996822d145918b4b127e2d0a153cab9159634c455842a3807220c40ba807b04a90a860678038852b39146ea82031c8d0a4e6fd82151bfd0a4670582471bf50a366e88dd3042a375a145ce091c1608a46ff4287850e38e410b8e3e850f08a41238e348507) (ReplayFast.packedGroup 6 0x1342b4804f00f6097403e82b7189e0d9c0228bd300aa499a022c4530a9e485c03184770a5e1004147804501a101f607d803900ea2f7400f802317521e6400a8bef15920134229817316762d5405983571022212c2a287df17a603c41be836700fe0fba03dc0fb007201d45ee801f00462ea43cc801517de2b24026845302e62cec5aa80b3172e0cbc15e8f7704f21f842a2810701b62f4c95b817d05d501d600f8b5501f605cc59d8799002a2fbc3bf80390e822e5c564817517520af411d88470fea499c0528bd3020e13d4236813f268a020200fc799002a2fbc03a8741172e00e407d817517520af40b98b3b01b2093c3408027003e212c42488c70f7a01ec47281f90d6501ee26c84fb03f21d7a03ac799002a093c116404f80462ea418485690f3200545f780390c86013c5e9854502fe2e0c02a926702ae2d54083866b004e01d41ab884b118e1ac434681a080eb1e6400a8bef056e0af410389f3172d01563f987f51102211c342811306ae2db45cb82b704ba465c936404f807203ec280926b004e013c01c80fb0a020df422994370d9a17442f789ea809f0df4280864308a60994055836713d611dc2ff807f13da1ad2026c23f01f60604088914b1e85008e0ba80228097113c08a83f906d100de36691fc804f00dc5d281050072012c0038015004e0d2c5f488311fd627bc05d8b510d022cdc5bf8ac501660afc13a8bcf04262e4c14d8b6901be26b2025c105093e15b401b8ba5009e00dc4d18ba4806f05d4082402797d62e943cc801517d21dfc0828173158a2cdc50f8b7f004e2f3c37280c50d360cbc1988b51172621745b440278f3200545f4810502e62cdc50f8b7f158a1dfc18580390a9e009c5c9825d0e82070c01b884711061a141ab8b69056e4d2c0d6904916a204cc0b485690d361b643ab829d097e184c23290b9203d00de2a587f51f0a4a4c9ae933d03262d42013c799002a2fa40828173166e287c5bf854b158a0c2c19782bd19a228247bb81fd27ee211c36c8b510c8602ac3fa935d004b041c96f4023817a094c0254015800e004e00a82410025005e6ff8f431e92160c1018f46802b009c0c18039002620c41a5872d0efe153c3978a0101b205cc34081c30e4a1cac0ba803b00460bac0998027258a426c8fd8465004a04042c18017010a1c3c01b85ff086a0154055801515722b1455981c71591005603a8015009a2cac0468b5c802b2db406f8014809b01340e3832f04462c9203acb37026a2da201bc0170e1e261a00bc037002e2ae455b8967156900de5d48b9712ce2e0a00bc037009a259c00b8b5c809b005c5ad403796b2005e06f8016804f093c00940238026093c39680d90072280439780db002605d40e1868102e6153c41892c523f6119400a80178ad206040ec887110ee401c7f787c30fc620a446184c10976005c59b8b9316d22e94184832f25cd005e00b8ab901de080c3594017861639cc14b401597522e5c59d8b6d065e0c242b4818103b221c443b8fef0f8620a497384c08027004c000803914021cbc396801502924a2c06c802715622d340c0817302d205f474e8e4301d237fa00ac0390026000406c82eb02ea005401192ea802b03642a7872d10da01ec00b92c526de46b48fd40138e5a00e400a8a0101b2004c013c0750315004e01380150e5a00e40e18a010a9e1dfc0098037085a107429a8173009a1c94500872d002e2fdc377404d95922cec05981811c8500de00a80390026115c395872501b2160c0b98175006e18d40f492ff210a26443b982d1009900de00a817502e6009c39280d90e5e00dc3b1862321ae069c5cb8ba915922cec5b680df013500de00a80390026115c0ba817301b2095443687cf00fa0132009c0150e561c9401c8a010a9e16143b48765006e004c0f490d6806f005401c854f0b0a13644c28173004e1c9439681c301b2280401b85ab0dde47ea01bc03917ee2b245e98b3b08ce499c3f9856903024b8a013c0150e5a00e406c8a010a9e1e1401180270f9e41fc31180370b0a05cc4c281750eca004c1c585db25d60bac73e8a3d065603fc4af4037802a036401c80270f9e1e14011854f0efe00dc1c3841d0a6a04040ba9304806f005401b80270f9e188c06c878502ea01f40b9804c80fb0384234404d86961dfc19582390462278201bc34b004e1f3c311872d01b200e4500907f0d3e1e14011872f0a9e1dfc2e992ff0026107c29a817502e6160c3b9823105a2040a009c34b0e4a0364397872d0efe16140b9817502861db494588bb002603cc17582690656028a013c0390f0a008c0ba8254804b153c4c286ef0af5008e1a5872b0e4a0364500872f0a9e1dfc34e845702ea49ac219869505ae05cc72f82710eda1da43b2802303d6066c06340238656082a00ac0bd02e2073409180fb061a1ddc0c1872f01b21a7408d8681029a0cd412c833a800f0094003801501b62b2c086803900462fcc0b98831167a2d5c476854517aa1ca440e873303d1008e08680b7009a2eac565802317da009c5c28025002a036c01c810d0a9e43d49468bd516ae140c0448845108e212c80387f51f0a309401b807d118e114c238826d1d160e242fb81528113013410e8baa8047009c5c28025021a00e4011926b107605cc5ef84d917aa03ac59e4027809a2eac086800702e62cf41848025031a)))) (q (q (ReplayFast.packedGroup 6 0x3cd47048f1f1ed23bbc770803522062004905404d8b9a187c312804d00b6118403e902700f7020403d407d9be23bdc005807c80b7187c3128461009a17342c981c520c6016c03ec5831dfd016e77b82151df501362c9862501120bbc311861f00fa3a5c23085c90b96435c0bd845d080e07442e785cd0b66016c03f81d3009a37dc7078dfb1bda37fc319804122061ffc40386a903720dd4045912680ff074c708405b80fe020c026805b1e7a08847a7405b8b66016c7848ee91e56440c3ff86a9011b028c828405b80b605ec1108f4d1e1e3bac2f4863322061ffc40386a90f560dd40d4808b86f61b8409d40898c46189430f807d1d2e11842e485cb03a2173c2e685b303a600c4045808d1bb63a44005822101123a9a046c5cf0b9a172c046808301d202642e785cd013e3c247748f3b0502440a04fc5cf0b2a002c110809b013e398c051c29f0379027e7758e291dde503c141857c8137160c78f408d9bee383c7088dfb1bda017c020840c8117022c0468e0f1c2238346fd8ded008205e2046c083011a026679e858300163da2046c583011a1d5c0058f08811b3bbc7b381791ec9022e6ed8c131d220884044d05d1d3901f60cb807c810b3b6c0058de480fb187c31281d30b9a01f4040c293045e002c795407d88c201ee2c189df13b601d61108f4680c7018c7968df9045e3ca2031c0630016088479f40639bfa0854700406187ae452a01dc40f093200662c9803b003240ba02ac54310f9013e010835f13a2199c4a2835c809b38347a582211e71012e0538534808b0b1c14c403b8b2a0e1c202403386120c1c591402d9eaa3cc40058e0480530ab45a2401f800200143cc80150072007c0ba81730052114c1be85010c1e2cac59c8b270dce0afc1ab8845108e21248038f850f7a214474c875b0a2e144c35785ff258e1122014c799002a00040ba8173003e1ab401c854f0052023c27a846d0366089c2cc90171fae02e4094902f002d00a63cc8015000a007c000817502e6083c35684b50302452c0168ba7158e2ce45c0854b251a2d4c06c86811da2190c12090a121362dac38d80df03ce3d3c13b8028805b12d48a5823f02223d0a014c039174e2dac475856910d6012a00fc0390002007c0b9854f000a1dfc014853508de00b4019845306fa0da4132860f155e00ec1b383ec807702ac32185ff0bde1ad401d88cb27e21f0493f91e2806700b401480390002007c3cc80150d5a05d40b9854f000a1dfc8a58033002e17fc4f28fd90b2a0e1c38b8441095e02ac08380d9258a0a14340885d04ae1acc46288cd0fea20643e1935d046e2c8c46883548067153c96690992516011c22088970e2e036431a8262802f0a2c00b822f04663d8a016c0390002153c3bf80290a6a007c3cc80150d5a140424985831e6242cc1b38f4313ca085c7ac40298072000400f8799002a1ab40148501005a4a2c0198593070e0ea42c180439e6238141108f428067000401c8799002a1ab40148501005a4a2c00f8fd90b060d9c7028f590466005a016c02907fe14bc2a78389024e12c438b870305120d2c07a40298a5e312c29780e70802007c2a7802d06ce184c014811f1246018c20e928b1fb20572014c36722e200a41ff8421083e10740da8167258900b61ff909f0e424b12014c15d08ee3f6200fc77f09ea235c09f82c5213e24ca000c18304a600e4014817102461e6400a80d5005a1d0408d82bb044e001437380bd025e007c1e6843d008a00cc000402d82e204c40148799002a0354002812304a604bc92b88f50f861d044d3811a805302f43cc801501aa00143bb8039004604740af812f005215a418581230dce007c02680430262142c33f925708ce150c26f802d04c236bc474883d01ba0dcc1fc93ae809b1b9c2b4827f030208fc42d875d0a2a2372021c799002a035400280bd0052048c373811d0086143c0c0823f1ea63cfc05c83a8808700e42aa8005017a008c00f837d0af610e40a792c1007210040028799002a035401180bd0052048c0228367008501160978039019e287c07e40438f32005406a80bd025e00a409186e702be00e4000803302361ce42d8873f0c3a22cc96680430196034200fc799002a0354097802902461b9c0af80390cd6195c33180010b620562002cac9003e2e0c3cc801517de03ec01c8005004e05d4935869d175205cc5b680d9060a0afc19880df0d020d3c4228847200e1fd405a84f50a0204545ee4005803e2e0c07d8799002a2fbc3568045000a07e40268bd30cfe090c375804f0b0605d47ab8ba9057e074478c404f803e2e0c3cc801517de1d047b08f53172e065c03082bb1e8a3ccc126822103aa381a026c799002a2fbc022800503f2007c5c180fb007213d423681730e822cec5cb8227061e096415d8599202e1b64083827d1056237c3ad4005803e2e0c3cc801517de03ec01c817302ea06445d482bf06ae211c3fa882b016a00143a08259172d0116564801f17061e6400a8bef01f600e40118bdd17520c1415f8173009a0d5c59d8453009e211c0bf87f517a6140490b837d0a5e276482d401f9592011403a8bdd01f61e6400a8bef003e2f4c280804c803f007c5aa80fb02e62cec03a80231752499c5ee83130f3200545f7856900a9011603a802317522f7407d81731676007c5aa83130f3200545f780391592) (ReplayFast.packedGroup 6 0x377c00187a503b90146011808e801f01c40058061017e003c03a805100a63aec77580830ec61e947a7400f80c2003c81f40bf80c2003c81f8f46813b070477f406180c201c404193bf08f200c40058751013a1d8c02b8f4f0382072c77d8eeb009a218405f409da0d24efc20e803111ae503a030c07108ba01c403a809d0be200c4054940f00c20f5a005cd551dbe01c401c80b701f63b8c0718edd0be240fc04e83ad281e003c0098de500c2235c770800b277e3b6a071cedf007202dc0848de5045e038a084c0fb03a63b8a07dcedf01c63b7c01c80b7048e08a41018edb1dba0d946f240e5a07a503c00780ed277d038e0518ee081a70314051808a81a307ec07b8129114a431a05cc0390302023ca0b80f6816702dc05481168163004c073406387de018a01bc10d021e00da04ec5f1006901c605c8038809f035408a401180b200440ae404b8106046a004c4471d110006976862b01a2012c13f80cf018e03ec12986c70d321a54340801d0d3a032c05d834b000205bc04e80b101b64dbc3f2874b25c204ac3668071021a0fe40048065012e093c14c8189000a013c06980b316860af45a240d381ba0af459440b38eee052c059854b25261fcc3fc813710362e7c11e8b62809f2d4c59c8b9516d60cd4988400984fe012c78d4001849e05a413f8253003a040406780c701a2012c07d80cb016208141fc80010122050408480d2800300e400e8101019e02c410283f904fe094c34e8009018e0d9c068804b01f6032c000804f01c6087c0f783e501a7034c07287b1158d0396068827f04a6032c06f40d3819609fc06980df942e025a069c0bb003a0472068c0cf018e09fc363801d0efe034c05d93f101ae0d9c875821f05d60344080804081a70a8413f82010422083407280cf018e1b1c34c8695003a1dfc065834b20f2097c36a867f13c206ec875929101a5012e06780c704fe1b1c34c86950efe012c05d8367049e035c0e788b302861b4c844409d868a031c0b780b126de46b404e404b817609fc0e7824f056e033c06380fb04a61b1c34a8681003a1a740658109009602a421f80e307f20dfc2d88005023a037c0898ba681bf044456880df17f90476002811f0242047459883e3165504865c38a031719047608e8abf07c62ae208fcb4514062d2a08ec54b02961ddc9498a1d0fe604dc5cf4113958e2d4c50e8b9482232c8c60489ad17f9042606780c704fe1b1c34c8695021a0d9c4138142809709fc12780cf018e094c36386990d2a007434e877f02120d1416382ab065622448d680b1009504260e780c7003a032c13f80b106ce4b840a18071221a0e52067c0e70071032e009827f016a02a401c408b81163d1c0898f2a8117044404540bd815210fa045c1091e6901ce07580138146032c05e8073281e004c0e9804280e702f4065801300e6452c0a14073819606dc05e80c50027028c04580bd019e1da403980f51d9e164c2ca85d304921b1c00986aa80e71da4067811d1d9e174c0518015004e1e647e88072823b1da4051808b017a03d2045c0cb019e02f4045411b81aa016405b80d50031045e06380b4818b3cc40628f5881eb3d647a182331c09031610b8f42813b1dfc1f4853523f602742d8837f01c5023600a8082809b01340ff40618e4e0ffc31181ba807701842fc914b007640bc00780f480c302a420e8060807700ec3d7408ba0620ea42c9827a80cf3d54702822f1e850066045808d1ec6092c79a401180ce24b4018846d018a14d400c8391081e003c008406787560e34033838f0b26490c0ae4115818a06ca07fc52b0169028606880d7014203fa089c2471e91044610b82151ec504261148f36802303140848011036101060548fbe80030104000410f9ffe0002086d0d7000104261288000820b096c0004103a002000207fd0b3000103f6472800081f7070c00040c98192000207ac22b000103ce4c2800081e3061c00040c381860002077c9430001007600e800081db267c00040eb906a0002073d26b000103968b4800081c7416c00040e1a016000206ec8990001035627a8000819f140c00040cd8a020002065c4fd0001031e27d8000818b153400040bd8a0e000205dc173000102e622b8000816f114c00040b58b0a0002058c57f000102a62a780008133026400040a7861201f2052c11722e9028e2c18000802f005c000409b8136000201ac0350c5d027e2b4847d0975017e16f805e8133022c04689db04963d8a046c20300163cda045c2911c110226863909c810b0cbc50c4083806a3f6203fc34b017500060008183049201fc0b080bc80ff093c0c1407d8ad60ccc7be918680f72cc40118b3b1656067c59c407581023cd403a8e0880bf050c0eb88b32231000608780008097012c0d2405b8f3a1a247e5404d883a014424c93be8083153c4424035806a17343128041038a409c0214041806a074430f86250c46173c77685cd0b96164c2d98f311dfa50b4020818f0ffe1aa402680d92136086c8938f4320c64174016404d8d52164c74b8f5d00be3a8c177808d1e8500d60e981c10c4a1b142e6807b009a074431186250d8a17242e590d70b9e1734a0791050b3200d4042805b00d24f94231807d0016120c6fb8757162501f677b8f090eae0a9457d405b9c22002c79e40358b96074431286c50b9a441402685cf0b06)) (q (ReplayFast.packedGroup 6 0x42c01988fb11fa3e1440a81251fde48947c983fd0c8e1b8404f403389920052014c027008e1e14011808f004a1fcc3fe8f8311ea3e4c00a8b450992068a012c0bb004a00e400a80271efe0c2c184803310622cea012c027004600e401e877f0696000c01280eb006a01fc077802901b603640b7803b02020ec426688650d3e01040268f1b00ca184c2d8806700dd009601c803d00061dfc03483090296008c00f800517a21ddc023854b21ea2d4c5c08025011e01ac1aa81fd108a211c32181370fea0fe498f80ab017901ae198832f16d621745ca4025a1ea2e040238b530a960c243a08b95065e0d540fe8cb9108e190c36c87f5263e4d74055802480c30c7c1a580a9016a018412f84cd0019000e05180b7000500f605d8023007901a605d8b38806b008c1a588311fd617cc01a80551d45000e0008002802f004c84580168003000404140618002046202ac00125d500267bb800880972c7c0044049a4ce0022023d28d001101160568008808702bc004403f81d20022013c001004d00d600080a3016e00d4001c003002d00f65d38b3925e6001a004c0090071003e0518f588013002407e800e805f0004027804a801f00240078003005d003e000800f0f32023201dc00104a9000e8458002805f002400bc03b002d008640e870701e210ac257914b0006434c040400381fa000a007c00f01762abc0008309158a3dfc00340098026003c1a68009004200bc24d807f106204b401f8ac7156a0afc00080d91d664bac43282ea805f003c00480bb1062001c0008361158900a600080cd01aa1df400983670106034c1c48061014a0432010c00101aa2b040668013001e2b1456381810042000426c80291589002600084d9001e2b1400480d5019a2b0400f81810053001c199808680132b240078009156202ec0178029155e2afc8c18085020e079455b402f802601a433f812d007e3b02004c013158e0004562800f002634c418381ed09b20d340038ac9003e2afc02a913f056e025c15f88e9001206b455a88810e824ea456081331f5d00a60098ac68017000c099800a804300043bf80cd03f2020c8a5818101a626a47a0401d819a01d2007c0231571003605980028017060418c84c08013076c000c24901760084129800f01ee0034005824f187600a4004800100fa001a005c0ab001600bc01c400b801604cc004801d000200f455f8ad115a60614566402f81ce002c0b48009000200f40388a1701260f9407084010c261d22006c02f001a093c06b400d80e2002c004862b005e010c035800f001a039c054800b00120074315807100f2404c024859f098e36ac29a400d8016094c0078009049e05f409e80a90086007483e816b004218ac038806f028602843e582091b56003425283010656072402240438016002400e862b000201c49698047049e035c07390711b56131c844402f80e2392a007c00f0011008601080388017002c004801d049e094c1248039004200f40048001000e023c05d807b187601f45a28ab923ba2d72010c009003a18ac000803d13a200848888094801b0bf436b400b8012031c0054009819e4174004802f01a5002600480b900e2503c7a140098176093c0388009140e03b400680f527a2010a004c00920ba033a004c0910492094c01e80710116074c35e81d101da4efc3f282cb01be0022045c091005f00bc0454095807a199c4e88021008e4794355409180e200e421e86c101890036006800309960132045c07101e901d605b860e805711b4015406d923e01b2004c071001101be05b821e80db03548ad406783ea26f2030c49d0099014e0098772807b02c40388013019603cc3148003007a422c045404d80261432023c0710d8d00f60088013075623bc3b9402b808206aa008c01303a20044015803b811600be0a38002805700440e88013002d00468a5802b005e00441b2806f2132040c01c402f8056004c07f402d9752192c5a2402b839e07440098071005a1172008c1d1002600ac008802d815202d401880030132134493b401188ba0042015c01300e2003200dc093012200aa004cf0b00123c5a007c0b30071002e00180fd0071000e00d80a30006002c007912b0115006e005800f018a44ac001400b8006073c0018047012a01b41b2802d0016006c01784b501da054409c803b00163af478d920f1df900ee75d8f0f1df63d3c82f8f48805f006c001802f005a002c776803b00263e4428684791d7a00f47af403b8036000c01680c9020a00de05480b48037000c0238095003600b401b8003008e02541b2802d01a206bc00988e2806f03b405d922c805f0724001402d8072008c001804721e20f842168095003601c40e4872104aa06740b7400f83a6000e00180a30006003c2ff905d01e9003e0018f59001e00c401c80e51e86173400985ef010602e40768177098a42248878f5b006e392c1278eed03e6400c5a98b55169600663728f5e801f000c82e80428007000c006c067005a00347aa8f5904063812006d40f01da02d405483aa8007000c00c800f1ec63824119800d1e8d003e001800f0516080c1178f48801f0064006c0310075000e007839700ea441c00580710006020c3b180570ea23da40068e091c9e00bc73182a50139000e007839700ea01c4018800b045e12e4028808322b61dac3b18e11009a) (q (ReplayFast.packedGroup 4 0x122007d2f3004d0036011800b004e003400780851652011c5a1400f804e2cc40238b4a8013008c59880a7173d000600980010016008c0078009004e001c0fc80150486004402d8b9e8023002c0078027002a08fc02881f9007200c400b804f11ae10940158e03052a01b401f8e9e8013002400581f9004d00260058023001e03ac05d8f51048608fc0288741004e001400f801116622e7c5c6854b02da0af41978009142a24bc32193f716962de436c81f6801f003c0098000801f009c26c800e803b026c78d4017802600ba007c00b03f2003c7b1401584d6002a001c00b0026000c000816280271d44005400d804e2cac5d48b45005a012a005c023004a2e9c012800b007202cc01c8023001a051400b85ff002a009c5c3833704e5004604490c7002203e480a847500ed0046031903d00b1002e01280dd0052008c0478013001601cc01c80b7030200848a58f46801700a40138023004a2ea4011808f008e00e400a8b450d12002c5b9801111f645141208b5c802300740088f85184a3e4c36c805700a5002e00e8569004600cc47e88ff1fde1efc00540298072009406e8023011e004c01280bb00522e7c5d4818d018606fc09682351d7d00a60138023011e0094014925526ba010c02281bf0a96011c3bb814b0ad225645a28b9f08ce) (ReplayFast.packedGroup 3 0x39000202dc00180268003004c005800f000e00140068001006e0334030867f01823d7a003c0130046002c00780bb000200dc063808f019a001c0f8807b2006002405380191751003e418800d8022008c009800f001a00dc03f84d90e72019416a801c8023004c011800f01b217cc1a58001006e031c3a5801100aa05ba006c023001e0d2c006801102de015406c40118e721cfc0008037018e0d9c3bf80cd0152040409e82af0566010429a83ff0036017a006c00f000a02ec0008037019a0032007c0bb000200dc00380cd0046009c00783611689003e011802700ba003c5cf8fc526c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33563 : (runProg 6 (evenMask 217) (s33563,get4 s33563 0) p33563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h39 h40 h64 h72 h76 h79 h80 h84 h88 h103 h111 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1124 88),Z4414,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1906 109),Z5122,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2633,(R Z6856 u40 40),Z2633,Z2633⟩⟩,⟨⟨Z148,Z3716,Z148,Z148⟩,⟨Z1336,Z4664,Z1336,Z1336⟩,⟨Z2146,Z5576,Z2146,Z2146⟩,⟨Z2787,Z7103,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4852 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2279,Z5964,Z2279,Z2279⟩,⟨Z2979,(R (R Z7626 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4106 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R (R Z4988 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u80 Z2476 80),Z6533,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1166,Z4479,Z1166,Z1166⟩,⟨Z1954,Z5184,Z1954,Z1954⟩,⟨Z2668,(R Z6909 u40 40),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1362,Z4711,Z1362,Z1362⟩,⟨Z2178,Z5614,Z2178,Z2178⟩,⟨Z2831,(R Z7148 u40 40),Z2831,Z2831⟩⟩,⟨⟨Z502,(R Z4015 u72 72),Z502,Z502⟩,⟨(R u93 Z1532 93),(R Z4903 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2305 45),Z6052,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2997,(R (R Z7722 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z927,Z4134,Z927,Z927⟩,⟨Z1789,(R (R Z5006 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2513 113),(R Z6603 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4539,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1975,Z5475,Z1975,Z1975⟩,⟨Z2731,Z7003,Z2731,Z2731⟩⟩,⟨⟨Z271,Z3823,Z271,Z271⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R (R Z4745 u12 12) u72 72) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2215 u59 59),Z5714,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u88 Z2879 88),(R (R Z7291 u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4062 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1590 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),Z6212,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u123 Z3044 123),(R Z7770 u40 40),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4183,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1832,(R (R Z5024 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2529 49),Z6680,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),Z4604,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5527,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2771,Z7058,Z2771,Z2771⟩⟩,⟨⟨(R Z321 u15 15),Z3860,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u29 Z1473 29),(R Z4813 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z5785,Z2247,Z2247⟩,⟨Z2952,(R (R Z7382 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4081 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1659,(R (R Z4970 u12 12) u76 76),Z1659,Z1659⟩,⟨Z2381,Z6424,Z2381,Z2381⟩,⟨(R Z3078 u64 64),Z7820,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4352,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,(R (R Z5047 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u49 Z2576 49),Z6766,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1131,Z4430,Z1131,Z1131⟩,⟨Z1930,Z5145,Z1930,Z1930⟩,⟨(R Z2651 u20 20),(R (R Z6868 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z164 u20 20),Z3722,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1343,Z4671,Z1343,Z1343⟩,⟨Z2154,Z5581,Z2154,Z2154⟩,⟨(R u39 Z2795 39),(R Z7120 u40 40),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z465,(R (R (R Z3975 u12 12) u72 72) u76 76),Z465,Z465⟩,⟨(R u29 Z1503 29),(R Z4864 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2290 u76 76),Z5992,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2985,(R (R Z7696 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z883,(R (R Z4111 u12 12) u76 76),Z883,Z883⟩,⟨Z1756,(R (R Z4992 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z6548,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1172 u24 24),Z4498,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1961,Z5421,Z1961,Z1961⟩,⟨(R u84 Z2672 84),(R (R Z6958 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z244 u77 77),Z3764,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1383 u59 59),Z4722,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2183,Z5646,Z2183,Z2183⟩,⟨(R Z2838 u103 103),(R (R Z7166 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4030 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1536 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2314 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u123 Z3029 123),(R Z7733 u40 40),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨(R Z959 u20 20),Z4152,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1812 u103 103),(R (R Z5010 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),(R (R (R Z6627 u40 40) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4550,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5499,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2748,(R Z7011 u40 40),Z2748,Z2748⟩⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨Z1443,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1443,Z1443⟩,⟨(R u123 Z2223 123),Z5735,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u49 Z2901 49),Z7323,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4067 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1594 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2338 45),Z6252,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u123 Z3048 123),(R (R Z7786 u64 64) u128 128),(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4188,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1845,(R (R Z5028 u12 12) u76 76),Z1845,Z1845⟩,⟨(R u113 Z2549 113),(R (R Z6699 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,Z4611,Z1304,Z1304⟩,⟨(R u45 Z2089 45),Z5536,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2775,Z7062,Z2775,Z2775⟩⟩,⟨⟨Z354,Z3873,Z354,Z354⟩,⟨(R u29 Z1477 29),(R Z4824 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2254,Z5800,Z2254,Z2254⟩,⟨Z2961,(R (R Z7530 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4086 u12 12) u76 76),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4975 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6440,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u123 Z3086 123),(R (R Z7831 u64 64) u128 128),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R u93 Z1083 93),Z4366,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1861,(R (R Z5051 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u49 Z2588 49),Z6799,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1135 88),Z4444,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1943,Z5159,Z1943,Z1943⟩,⟨Z2659,(R (R Z6882 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u84 Z177 84),Z3735,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1353,Z4686,Z1353,Z1353⟩,⟨Z2159,Z5598,Z2159,Z2159⟩,⟨(R u39 Z2806 39),(R (R Z7136 u64 64) u128 128),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z478,(R Z3980 u72 72),Z478,Z478⟩,⟨(R u29 Z1507 29),(R Z4885 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2294 u76 76),Z6008,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2989,(R Z7705 u40 40),Z2989,Z2989⟩⟩,⟨⟨Z908,(R (R Z4116 u12 12) u76 76),Z908,Z908⟩,⟨Z1761,(R (R Z4997 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u49 Z2505 49),(R (R Z6567 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1178 88),Z4519,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1966,Z5449,Z1966,Z1966⟩,⟨Z2681,Z6985,Z2681,Z2681⟩⟩,⟨⟨Z259,Z3774,Z259,Z259⟩,⟨(R u123 Z1402 123),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2187,Z5669,Z2187,Z2187⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7240 u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4042 u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2323 109),Z6136,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u123 Z3033 123),(R (R (R Z7747 u40 40) u64 64) u128 128),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨(R u84 Z970 84),Z4164,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1817 u103 103),(R (R Z5015 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),Z6644,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1242 88),Z4588,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5503,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2757,(R (R Z7026 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R Z294 u72 72),Z3840,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u84 Z1454 84),(R Z4765 u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2230,Z5746,Z2230,Z2230⟩,⟨(R u113 Z2928 113),Z7327,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,(R (R Z4071 u12 12) u76 76),Z671,Z671⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4962 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2358 109),Z6272,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3052,(R Z7797 u40 40),Z3052,Z3052⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z4328,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1849,(R (R Z5039 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z6721,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3683,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1315,Z4618,Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z5544,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2779,Z7086,Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3877,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1486 93),(R Z4831 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2266 u12 12),Z5843,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2965,(R (R Z7560 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R (R Z4095 u12 12) u76 76),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4979 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6504 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3094⟩,⟨⟨Z1102,Z4382,Z1102,Z1102⟩,⟨Z1867,(R (R Z5055 u12 12) u76 76),Z1867,Z1867⟩,⟨(R u113 Z2604 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,Z4458,Z1146,Z1146⟩,⟨(R Z1948 u40 40),Z5173,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u84 Z2664 84),Z6904,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,Z4696,Z1357,Z1357⟩,⟨Z2171,Z5606,Z2171,Z2171⟩,⟨Z2818,Z7140,Z2818,Z2818⟩⟩,⟨⟨Z484,(R Z3994 u72 72),Z484,Z484⟩,⟨(R u93 Z1527 93),(R Z4898 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2300 45),(R (R Z6027 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2993,(R Z7709 u40 40),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4120 u12 12) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u39 Z1770 39),(R (R Z5001 u12 12) u76 76),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2509 113),Z6584,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1184 88),Z4531,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1971,Z5459,Z1971,Z1971⟩,⟨(R u113 Z2714 113),Z6994,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z265,Z3799,Z265,Z265⟩,⟨Z1414,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1414,Z1414⟩,⟨Z2198,Z5698,Z2198,Z2198⟩,⟨Z2869,(R Z7257 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R Z536 u12 12),(R Z4047 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1568 29),(R (R Z4918 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2330 45),Z6192,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u123 Z3038 123),(R (R Z7762 u64 64) u128 128),(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨Z988,Z4175,Z988,Z988⟩,⟨Z1822,(R (R Z5019 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6660,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),Z4599,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2073,Z5511,Z2073,Z2073⟩,⟨Z2764,Z7044,Z2764,Z2764⟩⟩,⟨⟨(R Z299 u72 72),Z3849,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1469 29),(R Z4808 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2242,Z5752,Z2242,Z2242⟩,⟨Z2946,(R (R Z7352 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4077 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4966 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2362 109),Z6408,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3072,(R (R (R Z7807 u40 40) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z1042,Z4342,Z1042,Z1042⟩,⟨Z1853,(R (R Z5043 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,Z4656,Z1327,Z1327⟩,⟨Z2136,Z5554,Z2136,Z2136⟩,⟨Z2783,(R Z7099 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),(R Z4842 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2271,Z5863,Z2271,Z2271⟩,⟨Z2973,(R Z7597 u40 40),Z2973,Z2973⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4099 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R (R Z4984 u12 12) u76 76),Z1736,Z1736⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6520,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z1118 u24 24),Z4402,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1871,Z5101,Z1871,Z1871⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z6840 u40 40),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1125 88),Z4416,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1917 109),Z5126,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2639,(R Z6857 u40 40),Z2639,Z2639⟩⟩,⟨⟨Z154,Z3718,Z154,Z154⟩,⟨Z1337,Z4666,Z1337,Z1337⟩,⟨Z2150,Z5577,Z2150,Z2150⟩,⟨Z2791,Z7104,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R Z4856 u72 72),Z1500,Z1500⟩,⟨Z2280,Z5968,Z2280,Z2280⟩,⟨Z2982,(R (R Z7629 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4107 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,(R (R Z4989 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u80 Z2479 80),Z6536,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,Z4487,Z1167,Z1167⟩,⟨Z1956,Z5185,Z1956,Z1956⟩,⟨(R u84 Z2669 84),Z6910,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1365,Z4712,Z1365,Z1365⟩,⟨Z2179,Z5620,Z2179,Z2179⟩,⟨(R Z2834 u103 103),(R (R (R Z7151 u40 40) u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z503,(R Z4016 u72 72),Z503,Z503⟩,⟨(R u93 Z1533 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),Z6060,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2998,(R (R Z7726 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z934,Z4136,Z934,Z934⟩,⟨Z1799,(R (R Z5007 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2514 113),(R Z6616 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1229 88),Z4542,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1976,Z5476,Z1976,Z1976⟩,⟨Z2734,(R (R Z7008 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z272,Z3826,Z272,Z272⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R (R Z4746 u12 12) u72 72) u76 76),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2217,Z5719,Z2217,Z2217⟩,⟨(R u88 Z2882 88),Z7307,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4063 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z4954 u12 12) u76 76),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2335 45),Z6220,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u123 Z3045 123),(R (R (R Z7775 u40 40) u64 64) u128 128),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R u84 Z1023 84),Z4184,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1833,(R (R Z5025 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),Z4606,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2082 u72 72),Z5528,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2772,Z7059,Z2772,Z2772⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1474 29),(R Z4814 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2248,Z5786,Z2248,Z2248⟩,⟨Z2953,(R (R Z7387 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4082 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4972 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),Z6428,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u123 Z3080 123),(R (R Z7822 u64 64) u128 128),(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩,⟨⟨(R u93 Z1076 93),Z4356,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,(R (R Z5048 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6770,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1132 88),Z4435,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1931,Z5146,Z1931,Z1931⟩,⟨(R Z2652 u20 20),(R (R Z6873 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3726,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1345,Z4675,Z1345,Z1345⟩,⟨Z2156,Z5584,Z2156,Z2156⟩,⟨Z2796,Z7121,Z2796,Z2796⟩⟩,⟨⟨Z466,(R (R (R Z3976 u12 12) u72 72) u76 76),Z466,Z466⟩,⟨(R u29 Z1504 29),(R Z4865 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2291 u76 76),Z5996,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2986,(R Z7697 u40 40),Z2986,Z2986⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4112 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1757,(R (R Z4993 u12 12) u76 76),Z1757,Z1757⟩,⟨(R u49 Z2494 49),Z6552,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1173 u24 24),Z4510,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1962,Z5426,Z1962,Z1962⟩,⟨(R u84 Z2673 84),Z6960,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨(R u123 Z1390 123),Z4730,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2184,Z5648,Z2184,Z2184⟩,⟨(R Z2839 u103 103),(R (R Z7169 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4032 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1552,(R (R Z4910 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u109 Z2315 109),Z6104,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u123 Z3030 123),(R (R Z7740 u64 64) u128 128),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R Z960 u20 20),Z4154,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1813 u103 103),(R (R Z5011 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),(R (R (R Z6628 u40 40) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1236 88),Z4554,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R u39 Z1999 39) u40 40),Z5500,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2749,(R (R (R Z7015 u40 40) u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z291,Z3831,Z291,Z291⟩,⟨(R u84 Z1444 84),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2224,Z5736,Z2224,Z2224⟩,⟨(R Z2916 u59 59),(R Z7324 u40 40),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4068 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z4959 u12 12) u76 76),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2339 45),Z6256,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u123 Z3049 123),(R (R Z7790 u64 64) u128 128),(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4314,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1846,(R (R Z5036 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u113 Z2550 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,Z4612,Z1307,Z1307⟩,⟨Z2107,Z5539,Z2107,Z2107⟩,⟨Z2776,Z7064,Z2776,Z2776⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3874,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 Z1483 29),(R Z4826 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2256,Z5807,Z2256,Z2256⟩,⟨Z2962,(R (R Z7538 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4087 u12 12) u76 76),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4976 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2394 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u123 Z3087 123),(R (R Z7836 u64 64) u128 128),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z1091,Z4370,Z1091,Z1091⟩,⟨Z1862,(R (R Z5052 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6803,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1137 88),Z4447,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1945 u40 40),Z5160,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2660,Z6890,Z2660,Z2660⟩⟩,⟨⟨(R u84 Z183 84),Z3737,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1354,Z4687,Z1354,Z1354⟩,⟨Z2164,Z5599,Z2164,Z2164⟩,⟨(R u39 Z2807 39),(R Z7137 u40 40),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z480 u12 12),(R Z3990 u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1508 29),(R Z4886 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2297 45),Z6012,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,(R Z7706 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4117 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1762,(R (R Z4998 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2506 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1179 88),Z4520,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1967,Z5452,Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨(R u123 Z1406 123),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2188,Z5670,Z2188,Z2188⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7247 u64 64) u128 128),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z512,(R Z4043 u72 72),Z512,Z512⟩,⟨(R u29 Z1557 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2325 109),(R Z6140 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u123 Z3034 123),Z7751,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R u84 Z971 84),Z4170,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,(R (R Z5016 u12 12) u76 76),Z1818,Z1818⟩,⟨Z2522,(R (R Z6649 u64 64) u128 128),Z2522,Z2522⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4594,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2067,Z5507,Z2067,Z2067⟩,⟨Z2759,(R (R Z7030 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R Z295 u72 72),Z3843,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1457 84),(R Z4767 u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u123 Z2231 123),Z5748,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7328,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4072 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4963 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2359 109),Z6284,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3066,(R Z7800 u40 40),Z3066,Z3066⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4334,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1850,(R (R Z5040 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z6722,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,Z4619,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z5547,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,Z7096,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),Z3878,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),(R Z4835 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2267 u12 12),Z5847,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2969,(R (R Z7563 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R (R Z4096 u12 12) u76 76),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1712,(R (R Z4980 u12 12) u76 76),Z1712,Z1712⟩,⟨(R (R Z2457 u16 16) u40 40),Z6508,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1114,Z4386,Z1114,Z1114⟩,⟨Z1868,(R (R Z5056 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z6831 u40 40),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z4462,Z1148,Z1148⟩,⟨(R Z1950 u40 40),Z5176,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2665,Z6906,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1358,Z4702,Z1358,Z1358⟩,⟨Z2175,Z5607,Z2175,Z2175⟩,⟨Z2820,Z7141,Z2820,Z2820⟩⟩,⟨⟨Z491,(R Z4000 u72 72),Z491,Z491⟩,⟨(R u93 Z1528 93),(R Z4899 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2301 45),(R (R Z6028 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,(R (R (R Z7711 u40 40) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z924 84),Z4130,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u39 Z1782 39),(R (R Z5002 u12 12) u76 76),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2510 113),(R (R Z6599 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,Z4534,Z1190,Z1190⟩,⟨Z1972,Z5462,Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6995,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z267,Z3800,Z267,Z267⟩,⟨Z1417,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1417,Z1417⟩,⟨(R Z2210 u59 59),Z5701,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u88 Z2870 88),(R (R Z7264 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R Z4050 u12 12) u76 76),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u93 Z1580 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),Z6200,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u123 Z3041 123),(R (R Z7765 u64 64) u128 128),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4176,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1826,(R (R Z5020 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z6664,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1273 29),Z4600,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5516,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2768,Z7054,Z2768,Z2768⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R u29 Z1470 29),(R Z4810 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,Z5760,Z2243,Z2243⟩,⟨Z2947,(R (R Z7361 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z696,(R (R Z4078 u12 12) u76 76),Z696,Z696⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z4967 u12 12) u76 76),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u109 Z2363 109),Z6412,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3074 u59 59) u64 64),(R (R (R Z7811 u40 40) u64 64) u128 128),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4343,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R (R Z5044 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u113 Z2558 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,Z4659,Z1329,Z1329⟩,⟨Z2138,Z5567,Z2138,Z2138⟩,⟨Z2784,Z7100,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),(R Z4846 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2273,Z5864,Z2273,Z2273⟩,⟨Z2975,(R (R Z7604 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4102 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R (R Z4985 u12 12) u76 76),Z1737,Z1737⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6524,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z1119 u24 24),Z4404,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5110,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u123 (R u113 Z2616 113) 123),(R (R Z6847 u64 64) u128 128),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1127,Z4418,Z1127,Z1127⟩,⟨(R Z1920 u103 103),Z5132,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2645,(R (R (R Z6862 u40 40) u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3719,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1341,Z4667,Z1341,Z1341⟩,⟨Z2151,Z5579,Z2151,Z2151⟩,⟨(R u39 Z2793 39),(R (R Z7106 u64 64) u128 128),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R Z455 u77 77),Z3946,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1501 29),(R Z4857 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2282,Z5980,Z2282,Z2282⟩,⟨Z2983,(R (R Z7631 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4108 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,(R (R Z4990 u12 12) u76 76),Z1753,Z1753⟩,⟨(R (R Z2482 u111 111) u128 128),Z6541,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1169 u24 24),Z4491,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1957,Z5186,Z1957,Z1957⟩,⟨(R u84 Z2670 84),(R (R Z6916 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1368,Z4716,Z1368,Z1368⟩,⟨Z2180,Z5642,Z2180,Z2180⟩,⟨(R Z2836 u103 103),Z7154,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z504,(R Z4022 u72 72),Z504,Z504⟩,⟨(R u93 Z1534 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2310 45),Z6068,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u123 Z3026 123),(R (R Z7729 u64 64) u128 128),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z953,Z4146,Z953,Z953⟩,⟨Z1800,(R (R Z5008 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u113 Z2515 113),(R Z6620 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1231 88),Z4543,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u39 Z1990 39),Z5489,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2736,(R Z7009 u40 40),Z2736,Z2736⟩⟩,⟨⟨Z281,Z3827,Z281,Z281⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R (R Z4747 u12 12) u72 72) u76 76),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u123 Z2218 123),Z5724,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u88 Z2885 88),Z7321,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4064 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1592 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2336 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u123 Z3046 123),Z7779,(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩,⟨⟨(R u84 Z1025 84),Z4186,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1834,(R (R Z5026 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z6692,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),Z4607,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z5531,Z2083,Z2083⟩,⟨Z2773,(R Z7060 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1475 29),(R Z4816 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2250,Z5787,Z2250,Z2250⟩,⟨Z2958,(R (R Z7500 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4083 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4973 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6432,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u123 Z3081 123),(R (R Z7826 u64 64) u128 128),(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨(R u93 Z1077 93),Z4362,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R (R Z5049 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1133 88),Z4442,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1934,Z5155,Z1934,Z1934⟩,⟨(R Z2653 u20 20),(R (R Z6877 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3729,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1349,Z4680,Z1349,Z1349⟩,⟨Z2157,Z5587,Z2157,Z2157⟩,⟨(R u39 Z2797 39),(R (R Z7127 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z476,(R Z3978 u72 72),Z476,Z476⟩,⟨(R u29 Z1505 29),(R Z4867 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2292 u76 76),(R Z6000 u40 40),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2987,Z7702,Z2987,Z2987⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4114 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1759,(R (R Z4995 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2496 49),Z6556,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3202⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨(R u88 Z1175 88),Z4514,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1963,Z5434,Z1963,Z1963⟩,⟨(R u84 Z2674 84),(R (R Z6970 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z249,Z3767,Z249,Z249⟩,⟨(R u123 Z1395 123),Z4732,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2185,Z5653,Z2185,Z2185⟩,⟨Z2840,(R (R Z7171 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z508 u76 76),(R Z4035 u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1553,(R (R Z4911 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2316 109),Z6120,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u123 Z3031 123),(R Z7741 u40 40),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R u84 Z967 84),Z4155,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1814 u103 103),(R (R Z5012 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),Z6632,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4576,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R (R u39 Z2000 39) u40 40),Z5501,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2750,Z7016,Z2750,Z2750⟩⟩,⟨⟨Z292,Z3832,Z292,Z292⟩,⟨Z1446,(R Z4757 u72 72),Z1446,Z1446⟩,⟨(R u123 Z2225 123),Z5737,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7325,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4069 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1606,(R (R Z4960 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2356 109),Z6260,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u123 Z3050 123),(R (R Z7793 u64 64) u128 128),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨(R u84 Z1031 84),Z4322,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1847,(R (R Z5037 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1309,Z4615,Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z5540,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2777,(R (R Z7067 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3875,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1484 93),(R Z4827 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2259,Z5808,Z2259,Z2259⟩,⟨Z2963,(R (R (R Z7545 u40 40) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4088 u12 12) u76 76),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4977 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6496,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u123 Z3088 123),(R (R Z7839 u64 64) u128 128),(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z1095,Z4374,Z1095,Z1095⟩,⟨Z1865,(R (R Z5053 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u113 Z2602 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1138,Z4450,Z1138,Z1138⟩,⟨(R Z1946 u40 40),Z5163,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2662,(R (R Z6900 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3738,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1355,Z4688,Z1355,Z1355⟩,⟨Z2166,Z5601,Z2166,Z2166⟩,⟨Z2815,Z7138,Z2815,Z2815⟩⟩,⟨⟨(R Z481 u12 12),(R Z3991 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1509 29),(R Z4887 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),Z6016,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,(R Z7707 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4118 u12 12) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1763,(R (R Z4999 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z6576,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3582,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1180 88),Z4527,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1968,Z5457,Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z6992,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z262,Z3794,Z262,Z262⟩,⟨Z1407,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1407,Z1407⟩,⟨Z2189,Z5671,Z2189,Z2189⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z7248,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4044 u72 72),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1564 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z6168 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u123 Z3035 123),(R (R Z7753 u64 64) u128 128),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R u84 Z972 84),Z4172,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1820,(R (R Z5017 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2523 49),(R (R Z6651 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3326⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4595,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2068,Z5508,Z2068,Z2068⟩,⟨Z2762,(R (R Z7033 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R Z296 u72 72),Z3847,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1462 u76 76),(R Z4804 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u123 Z2235 123),Z5750,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z7329,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4074 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4964 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2360 109),(R (R Z6292 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3067,(R (R (R Z7802 u40 40) u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z1035 84),Z4335,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1851,(R (R Z5041 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u113 Z2555 113),(R Z6723 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,Z4620,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z5550,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,Z7097,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1489 93),(R Z4836 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2269,Z5851,Z2269,Z2269⟩,⟨Z2970,(R (R Z7587 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R (R Z4097 u12 12) u76 76),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1734,(R (R Z4981 u12 12) u76 76),Z1734,Z1734⟩,⟨(R (R Z2458 u16 16) u64 64),Z6512,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3105⟩,⟨⟨(R Z1116 u24 24),Z4387,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1869,Z5096,Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z6832,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,Z4464,Z1160,Z1160⟩,⟨Z1951,Z5182,Z1951,Z1951⟩,⟨Z2666,Z6907,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1359,Z4706,Z1359,Z1359⟩,⟨Z2176,Z5610,Z2176,Z2176⟩,⟨Z2822,(R (R Z7144 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z492,(R Z4006 u72 72),Z492,Z492⟩,⟨(R u93 Z1530 93),(R Z4901 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2303 45),Z6035,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2995,Z7715,Z2995,Z2995⟩⟩,⟨⟨(R u84 Z925 84),Z4131,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u39 Z1783 39),(R (R Z5003 u12 12) u76 76),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2511 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,Z4536,Z1193,Z1193⟩,⟨Z1973,Z5466,Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z268,Z3811,Z268,Z268⟩,⟨Z1420,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1420,Z1420⟩,⟨Z2211,Z5702,Z2211,Z2211⟩,⟨(R u88 Z2873 88),(R (R (R Z7271 u40 40) u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4051 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z4920 u12 12) u76 76),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2332 45),(R Z6204 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u123 Z3042 123),(R (R Z7767 u64 64) u128 128),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4180,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1827,(R (R Z5022 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u49 Z2527 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z4602,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5521,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2769,Z7055,Z2769,Z2769⟩⟩,⟨⟨(R u39 Z307 39),Z3858,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u29 Z1471 29),(R Z4811 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2244,Z5770,Z2244,Z2244⟩,⟨Z2949,(R (R Z7369 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4079 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z4968 u12 12) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 Z2364 109),Z6416,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3075 u59 59) u64 64),(R (R (R Z7814 u40 40) u64 64) u128 128),(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),Z4344,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1855,(R (R Z5045 u12 12) u76 76),Z1855,Z1855⟩,⟨Z2574,(R Z6756 u40 40),Z2574,Z2574⟩,Z3393⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z1330,Z4660,Z1330,Z1330⟩,⟨Z2144,Z5568,Z2144,Z2144⟩,⟨Z2785,Z7101,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1495 93),(R Z4847 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2274,Z5871,Z2274,Z2274⟩,⟨Z2976,(R (R (R Z7611 u40 40) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4103 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R (R Z4986 u12 12) u76 76),Z1749,Z1749⟩,⟨Z2472,(R (R Z6529 u64 64) u128 128),Z2472,Z2472⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z1121 u24 24),Z4406,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5112,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2617 113),(R Z6848 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1128,Z4427,Z1128,Z1128⟩,⟨Z1924,Z5142,Z1924,Z1924⟩,⟨(R Z2650 u20 20),Z6866,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z163 u12 12),Z3721,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1342,Z4668,Z1342,Z1342⟩,⟨Z2152,Z5580,Z2152,Z2152⟩,⟨Z2794,Z7119,Z2794,Z2794⟩⟩,⟨⟨Z459,(R (R (R Z3974 u12 12) u72 72) u76 76),Z459,Z459⟩,⟨(R u29 Z1502 29),(R Z4858 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2285,Z5988,Z2285,Z2285⟩,⟨Z2984,Z7694,Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4110 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R (R Z4991 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z6544,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1171 u24 24),Z4494,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1960,Z5192,Z1960,Z1960⟩,⟨Z2671,(R (R Z6931 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1382 u59 59),Z4718,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2182,Z5643,Z2182,Z2182⟩,⟨(R Z2837 u103 103),(R (R Z7157 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z505,(R Z4024 u72 72),Z505,Z505⟩,⟨(R u93 Z1535 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2312 45),Z6092,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u123 Z3028 123),(R (R Z7731 u64 64) u128 128),(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z954,Z4148,Z954,Z954⟩,⟨Z1811,(R (R Z5009 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2516 113),(R (R (R Z6625 u40 40) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4546,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u39 Z1996 39),Z5498,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2745,(R Z7010 u40 40),Z2745,Z2745⟩⟩,⟨⟨Z282,Z3829,Z282,Z282⟩,⟨(R u84 Z1441 84),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2219,Z5734,Z2219,Z2219⟩,⟨(R Z2887 u128 128),Z7322,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z558,(R (R Z4066 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z4956 u12 12) u76 76),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2337 45),Z6244,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u123 Z3047 123),(R (R Z7781 u64 64) u128 128),(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4187,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1838,(R (R Z5027 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2532 49),(R (R Z6697 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),Z4608,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z5535,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2774,Z7061,Z2774,Z2774⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3868,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1476 29),(R Z4823 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2253,Z5797,Z2253,Z2253⟩,⟨Z2959,(R (R Z7521 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4084 u12 12) u76 76),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4974 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2385 45),Z6436,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u123 Z3082 123),(R (R Z7829 u64 64) u128 128),(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨(R u93 Z1082 93),Z4364,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R (R Z5050 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u49 Z2587 49),Z6795,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1134 88),Z4443,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1942,Z5158,Z1942,Z1942⟩,⟨(R Z2654 u20 20),(R (R Z6880 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3733,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1351,Z4683,Z1351,Z1351⟩,⟨Z2158,Z5588,Z2158,Z2158⟩,⟨(R u39 Z2803 39),Z7128,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z477,(R Z3979 u72 72),Z477,Z477⟩,⟨(R u29 Z1506 29),(R Z4874 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2293 u76 76),Z6004,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2988,(R (R Z7704 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4115 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1760,(R (R Z4996 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2502 49),(R (R Z6565 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1177 88),Z4518,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1965,Z5448,Z1965,Z1965⟩,⟨Z2675,(R Z6984 u40 40),Z2675,Z2675⟩⟩,⟨⟨Z258,Z3773,Z258,Z258⟩,⟨(R u123 Z1396 123),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2186,Z5658,Z2186,Z2186⟩,⟨Z2841,Z7175,Z2841,Z2841⟩⟩,⟨⟨(R Z509 u76 76),(R Z4040 u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),Z6132,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u123 Z3032 123),(R Z7742 u40 40),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R u84 Z968 84),Z4156,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1815,(R (R Z5014 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2520 113),Z6641,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4584,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5502,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2754,(R (R Z7021 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z293,Z3833,Z293,Z293⟩,⟨Z1452,(R Z4761 u72 72),Z1452,Z1452⟩,⟨(R u123 Z2229 123),Z5743,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u113 Z2927 113),Z7326,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4070 u12 12) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4961 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2357 109),Z6268,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u123 Z3051 123),(R (R Z7795 u64 64) u128 128),(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z4326,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1848,(R (R Z5038 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z6714,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1310,Z4616,Z1310,Z1310⟩,⟨(R u109 Z2115 109),Z5541,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2778,Z7082,Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3876,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1485 93),(R Z4828 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2265 u12 12),Z5842,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2964,(R (R Z7551 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4094 u12 12) u76 76),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4978 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,Z6500,Z2435,Z2435⟩,Z3092⟩,⟨⟨Z1101,Z4378,Z1101,Z1101⟩,⟨Z1866,(R (R Z5054 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6809,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,Z4452,Z1139,Z1139⟩,⟨(R Z1947 u40 40),Z5164,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u84 Z2663 84),Z6903,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨Z1356,Z4694,Z1356,Z1356⟩,⟨Z2170,Z5605,Z2170,Z2170⟩,⟨Z2817,Z7139,Z2817,Z2817⟩⟩,⟨⟨(R Z483 u12 12),(R Z3992 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1510 29),(R Z4888 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2299 45),(R (R Z6025 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,(R Z7708 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4119 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1765,(R (R Z5000 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6580,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1181 88),Z4528,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1969,Z5458,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z6993 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z263,Z3797,Z263,Z263⟩,⟨Z1413,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1413,Z1413⟩,⟨Z2194,Z5677,Z2194,Z2194⟩,⟨Z2867,(R Z7249 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R Z4046 u72 72),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨(R u29 Z1566 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2329,Z6184,Z2329,Z2329⟩,⟨(R u123 Z3037 123),(R (R Z7758 u64 64) u128 128),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z979,Z4174,Z979,Z979⟩,⟨Z1821,(R (R Z5018 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2524 49),(R (R Z6652 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,Z4596,Z1254,Z1254⟩,⟨Z2070,Z5510,Z2070,Z2070⟩,⟨Z2763,(R (R Z7035 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z297 u72 72),Z3848,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1468 29),(R Z4806 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2237 u111 111),Z5751,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u113 Z2939 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4075 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4965 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3068,(R Z7805 u40 40),Z3068,Z3068⟩⟩,⟨⟨(R u84 Z1039 84),Z4336,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1852,(R (R Z5042 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u113 Z2556 113),Z6724,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,Z4655,Z1323,Z1323⟩,⟨Z2133,Z5552,Z2133,Z2133⟩,⟨Z2782,Z7098,Z2782,Z2782⟩⟩,⟨⟨Z429,Z3880,Z429,Z429⟩,⟨(R u93 Z1490 93),(R Z4838 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2270,Z5861,Z2270,Z2270⟩,⟨Z2972,(R (R Z7596 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4098 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1735,(R (R Z4982 u12 12) u76 76),Z1735,Z1735⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6516,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z1117 u24 24),Z4396,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1870,Z5097,Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3534,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,Z4478,Z1161,Z1161⟩,⟨Z1953,Z5183,Z1953,Z1953⟩,⟨(R u84 Z2667 84),Z6908,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,Z4707,Z1360,Z1360⟩,⟨Z2177,Z5613,Z2177,Z2177⟩,⟨Z2828,(R Z7146 u40 40),Z2828,Z2828⟩⟩,⟨⟨Z495,(R Z4007 u72 72),Z495,Z495⟩,⟨(R u93 Z1531 93),(R Z4902 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2304 45),Z6036,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2996,(R (R Z7717 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z926,Z4132,Z926,Z926⟩,⟨(R u39 Z1784 39),(R (R Z5005 u12 12) u76 76),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2512 113),(R Z6601 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,Z4538,Z1200,Z1200⟩,⟨Z1974,Z5469,Z1974,Z1974⟩,⟨(R u113 Z2726 113),Z7002,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z270,Z3817,Z270,Z270⟩,⟨Z1426,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1426,Z1426⟩,⟨(R Z2212 u59 59),Z5705,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u88 Z2876 88),(R (R Z7277 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4052 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1583 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2333 45),Z6208,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u123 Z3043 123),(R Z7769 u40 40),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4182,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1828,(R (R Z5023 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z4603,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5522,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2770,Z7057,Z2770,Z2770⟩⟩,⟨⟨(R u39 Z310 39),Z3859,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1472 29),(R Z4812 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2245,Z5784,Z2245,Z2245⟩,⟨Z2950,(R (R (R Z7376 u40 40) u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4080 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z4969 u12 12) u76 76),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 Z2365 109),(R Z6420 u40 40),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3077 u59 59) u64 64),(R (R (R Z7816 u40 40) u64 64) u128 128),(R (R Z3077 u59 59) u64 64),(R (R Z3077 u59 59) u64 64)⟩⟩,⟨⟨Z1065,Z4350,Z1065,Z1065⟩,⟨Z1856,(R (R Z5046 u12 12) u76 76),Z1856,Z1856⟩,⟨Z2575,(R (R Z6763 u64 64) u128 128),Z2575,Z2575⟩,Z3395⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨Z1335,Z4662,Z1335,Z1335⟩,⟨Z2145,Z5570,Z2145,Z2145⟩,⟨Z2786,Z7102,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1497 93),(R Z4849 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2276,(R (R Z5950 u64 64) u128 128),Z2276,Z2276⟩,⟨Z2978,(R (R Z7617 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4104 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,(R (R Z4987 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u80 Z2474 80),(R (R Z6532 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u88 Z1122 88),Z4410,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1905 109),Z5121,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,(R (R Z6855 u64 64) u128 128),Z2628,Z2628⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33563 ok33563)
