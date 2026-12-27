import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s20264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144052852273938499) (lf 57349) (lf 57349)) (node (lf 925741) (lf 1008923970718318676) (lf 925741) (lf 925741)) (node (lf 8389369941) (lf 7231952430489609371686) (lf 8389369941) (lf 8389369941)) (lf 3408159)) (node (node (lf 9597722763) (lf 8855247890182446678046) (lf 9597722763) (lf 9597722763)) (node (lf 4228243487) (lf 8560027915313891016712) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1044953867785797702) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195235)) (node (node (lf 963857191810515078) (lf 11543412780) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1044949476249731208) (lf 738667309400621068) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104396091621) (lf 1144000075715338268)) (node (node (lf 8486322024707295297670) (lf 1135006070466052148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309215443) (lf 7969822183543728963604) (lf 16309215443) (lf 16309215443)) (lf 69826975031351) (lf 1135014320695902262))) (node (node (node (lf 1597587) (lf 7527082315773431414812) (lf 1597587) (lf 1597587)) (node (lf 65424767508519) (lf 131956428636256) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523604055) (lf 1153055656166457382) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 1171471) (lf 131951999451166) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 1153022668803866632) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 9076770976141740277840) (lf 15906676933) (lf 15906676933)) (lf 3277173)) (node (node (lf 1261056277933621256) (lf 98967723868206) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 100344827885064449117683724) (lf 972854491232124940) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17114734831) (lf 1144001175226966046)) (node (node (lf 57728185999397) (lf 8855401025763917086774) (lf 57728185999397) (lf 57728185999397)) (node (lf 103367511432038939215151174) (lf 7231952421693516349462) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072701) (lf 1080973874818842696))) (node (node (node (lf 11074117765) (lf 9298077833243826683932) (lf 11074117765) (lf 11074117765)) (node (lf 4362543157) (lf 7674476113383164837896) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457348696) (lf 1153040264211398712) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408201)) (node (node (lf 5435924489) (lf 109962437656616) (lf 5435924489) (lf 5435924489)) (node (lf 98531217821732469624815622) (lf 8560226073697495678984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 1153055660864077932) (lf 15638257831) (lf 15638257831)) (lf 3408255)) (node (node (lf 10551960982613777399822) (lf 11677630510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16040730767) (lf 7969669057857863204878) (lf 16040730767) (lf 16040730767)) (lf 13577312605488510992464) (lf 11543273516)) (node (node (lf 1044928033423917192) (lf 8855401031261475225664) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53332287348821) (lf 1153051257046138902) (lf 53332287348821) (lf 53332287348821)) (lf 140204243271902) (lf 123151745450051))) (node (node (node (lf 10134610055) (lf 139648446742556) (lf 10134610055) (lf 10134610055)) (node (lf 1581229) (lf 666607516339306504) (lf 1581229) (lf 1581229)) (node (lf 843843) (lf 8560262135479863541828) (lf 843843) (lf 843843)) (lf 3359063)) (node (node (lf 98966516703378) (lf 98967589650476) (lf 98966516703378) (lf 98966516703378)) (node (lf 57730333745221) (lf 1153056753664835592) (lf 57730333745221) (lf 57730333745221)) (lf 1049465172316979368) (lf 864776894858919964)) (node (node (lf 88253503491431971867082756) (lf 8855301945472603127860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7584096337) (lf 8560226076996030562318) (lf 7584096337) (lf 7584096337)) (lf 16577880275) (lf 1144021519413788718)) (node (node (lf 61026049777679) (lf 131954818023496) (lf 61026049777679) (lf 61026049777679)) (node (lf 778315) (lf 1098968476817080356) (lf 778315) (lf 778315)) (lf 3416479) (lf 1144031961552699459)))) (node (node (node (node (lf 1138821) (lf 7527046286976412385308) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 15033172052) (lf 3691421747) (lf 3691421747)) (node (lf 8389369885) (lf 7674728331454972461094) (lf 8389369885) (lf 8389369885)) (lf 3178789)) (node (node (lf 1946263563) (lf 9371765731446508404766) (lf 1946263563) (lf 1946263563)) (node (lf 175926223028280) (lf 6789149491433807593480) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 140751984590918) (lf 7047258181) (lf 7047258181)) (lf 3211625)) (node (node (lf 1543675913) (lf 117659287601196) (lf 1543675913) (lf 1543675913)) (node (lf 12175328511995280900106) (lf 9002749775282748817420) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 132507057627309) (lf 900806791725080606)) (node (node (lf 22542605918217) (lf 123157382692916) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610181) (lf 972858889278636052) (lf 64327403610181) (lf 64327403610181)) (lf 135805995245751) (lf 963875879145463872))) (node (node (node (lf 4630585349) (lf 9371756723147742019612) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 139654083887216) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 8707746009480191049784) (lf 1843423) (lf 1843423)) (lf 3506497)) (node (node (lf 11745222795) (lf 139648580960286) (lf 11745222795) (lf 11745222795)) (node (lf 97926681115941660810297348) (lf 8560172030501967134728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1153052360450097232) (lf 7449944167) (lf 7449944167)) (lf 3449251)) (node (node (lf 1279038238836817932) (lf 864786791604420654) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713566560397) (lf 8707800028486463782924) (lf 112713566560397) (lf 112713566560397)) (lf 17114718439) (lf 918841537642201128)) (node (node (lf 57728185999369) (lf 138550679928886) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804250415315) (lf 9076680872263355498518) (lf 135804250415315) (lf 135804250415315)) (lf 141304224719085) (lf 1135017070347386952))) (node (node (node (lf 1105927) (lf 10469670940) (lf 1105927) (lf 1105927)) (node (lf 101717107974313) (lf 1152998479547695112) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321433) (lf 1153055657374416952) (lf 15101321433) (lf 15101321433)) (lf 3293515)) (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (node (lf 48933166964805) (lf 1153035862943596552) (lf 48933166964805) (lf 48933166964805)) (lf 1908841) (lf 711654507528044572)) (node (node (lf 15100797085) (lf 117659421818926) (lf 15100797085) (lf 15100797085)) (node (lf 122059750981774) (lf 1153011674090078222) (lf 122059750981774) (lf 122059750981774)) (lf 132507192074449) (lf 1144021519279570988)) (node (node (lf 3020251173) (lf 123158187999296) (lf 3020251173) (lf 3020251173)) (node (lf 53332287332425) (lf 6789149506826970382372) (lf 53332287332425) (lf 53332287332425)) (lf 141304358904033) (lf 1335380))) (node (node (node (lf 4899020807) (lf 6420241643651337650206) (lf 4899020807) (lf 4899020807)) (node (lf 1482909) (lf 8781316786604770230280) (lf 1482909) (lf 1482909)) (node (lf 1892581) (lf 9076843027138708570180) (lf 1892581) (lf 1892581)) (lf 3539287)) (node (node (lf 3691241495) (lf 864785692092792876) (lf 3691241495) (lf 3691241495)) (node (lf 48933703852041) (lf 1152999579327774732) (lf 48933703852041) (lf 48933703852041)) (lf 7449976939) (lf 918841536836894748)) (node (node (lf 8412490009117514285188) (lf 900818887158333492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16174948557) (lf 1153040261392826382) (lf 16174948557) (lf 16174948557)) (lf 68727329169461) (lf 107214463991860)) (node (node (lf 15973343374) (lf 963882476215369804) (lf 15973343374) (lf 15973343374)) (node (lf 1810643) (lf 8707800041680603316260) (lf 1810643) (lf 1810643)) (lf 3547567) (lf 1135030259721961539)))) (node (node (node (node (lf 1138823) (lf 9297933718055750565916) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 16912449620) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353229) (lf 140748629000230) (lf 16980353229) (lf 16980353229)) (lf 3326245)) (node (node (lf 42334217805837) (lf 112160789856286) (lf 42334217805837) (lf 42334217805837)) (node (lf 17248559289) (lf 8560036922513145774088) (lf 17248559289) (lf 17248559289)) (node (lf 7315693605) (lf 140753326932038) (lf 7315693605) (lf 7315693605)) (lf 3244397)) (node (node (lf 5972877321) (lf 131952938975276) (lf 5972877321) (lf 5972877321)) (node (lf 1663115) (lf 7674674273965792755724) (lf 1663115) (lf 1663115)) (lf 8855504637150434525356) (lf 107212987596830)) (node (node (lf 7046766631) (lf 9372026952319524274228) (lf 7046766631) (lf 7046766631)) (node (lf 102762974726248130400632900) (lf 8707800032884510294036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805189939383) (lf 13087801408))) (node (node (node (lf 2483200005) (lf 8265006121918684200988) (lf 2483200005) (lf 2483200005)) (node (lf 101167352037526) (lf 107756837699611) (lf 101167352037526) (lf 101167352037526)) (node (lf 17114587351) (lf 972878680487936056) (lf 17114587351) (lf 17114587351)) (lf 3195205)) (node (node (lf 783713206178758790) (lf 7084333443002902364200) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 125907571875973) (lf 972852292208869384) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986864231) (lf 1153049062452035672) (lf 7986864231) (lf 7986864231)) (lf 3391869)) (node (node (lf 10537312397) (lf 9371810776238875213870) (lf 10537312397) (lf 10537312397)) (node (lf 130305886822541) (lf 8707836057283482812428) (lf 130305886822541) (lf 130305886822541)) (lf 62129856946257) (lf 810742501865848876)) (node (node (lf 101716168335497) (lf 9298059838636526469184) (lf 101716168335497) (lf 101716168335497)) (node (lf 135804116164759) (lf 140747555258390) (lf 135804116164759) (lf 135804116164759)) (lf 14093884496544902529118) (lf 112163272949836))) (node (node (node (lf 2617368583) (lf 8855401011470265925660) (lf 2617368583) (lf 2617368583)) (node (lf 101717040857256) (lf 7674485120582419595272) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101305049) (lf 1107993268392083524) (lf 15101305049) (lf 15101305049)) (lf 3490125)) (node (node (lf 1946329107) (lf 7895990184446622285868) (lf 1946329107) (lf 1946329107)) (node (lf 57729796874311) (lf 9076770936559321677832) (lf 57729796874311) (lf 57729796874311)) (lf 13282128667113555558440) (lf 774708756574732316)) (node (node (lf 15033680028) (lf 9298167915131978907694) (lf 15033680028) (lf 15033680028)) (node (lf 130856783528078) (lf 1153022669206519822) (lf 130856783528078) (lf 130856783528078)) (lf 1085498367919587536) (lf 107214061338670)) (node (node (lf 59926403915789) (lf 138551351017536) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709622509769) (lf 7674674287159932289060) (lf 123709622509769) (lf 123709622509769)) (lf 141304224555201) (lf 138551552344148))) (node (node (node (lf 110512261111943) (lf 774706002963824670) (lf 110512261111943) (lf 110512261111943)) (node (lf 2072733) (lf 7674521149379438624776) (lf 2072733) (lf 2072733)) (node (lf 1925351) (lf 9076870048736472842308) (lf 1925351) (lf 1925351)) (lf 3490139)) (node (node (lf 100615985488019) (lf 9298023798844391161900) (lf 100615985488019) (lf 100615985488019)) (node (lf 119311039013061) (lf 7674512144379207122956) (lf 119311039013061) (lf 119311039013061)) (lf 68727060930637) (lf 963856087936163868)) (node (node (lf 88859811120685952419553314) (lf 918833285667848244) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 123709085556937) (lf 6789077440436839301140) (lf 123709085556937) (lf 123709085556937)) (lf 138554908754148) (lf 12080930868)) (node (node (lf 385065) (lf 117661435084876) (lf 385065) (lf 385065)) (node (lf 1728715) (lf 1153035864822644772) (lf 1728715) (lf 1728715)) (lf 3424537) (lf 1135039060579942512)))) (node (node (node (node (lf 1204363) (lf 95667980976156) (lf 1204363) (lf 1204363)) (node (lf 134702591025301) (lf 9298239994716249522262) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826911) (lf 9076770953051996094502) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 918820095354028164) (lf 1134993975838146590) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 680003) (lf 828737102924939272) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 140753998102598) (lf 15906709733) (lf 15906709733)) (lf 3309935)) (node (node (lf 5973155861) (lf 139649520484396) (lf 5973155861) (lf 5973155861)) (node (lf 59928820162573) (lf 7969876222341210996748) (lf 59928820162573) (lf 59928820162573)) (lf 69826438324271) (lf 10603749406)) (node (node (lf 3825541157) (lf 109963377180726) (lf 3825541157) (lf 3825541157)) (node (lf 65426915254343) (lf 1153049057888632852) (lf 65426915254343) (lf 65426915254343)) (lf 1112522164304265398) (lf 1144021520621748288))) (node (node (node (lf 10000343173) (lf 9371846795140289593372) (lf 10000343173) (lf 10000343173)) (node (lf 135252212498582) (lf 5460866824533992112136) (lf 135252212498582) (lf 135252212498582)) (node (lf 17114587295) (lf 8707800052675719594040) (lf 17114587295) (lf 17114587295)) (lf 3260743)) (node (node (lf 122889) (lf 7896071247040891846696) (lf 122889) (lf 122889)) (node (lf 1026930679425286276) (lf 1098953083654291464) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 1153055659521900632) (lf 7986798631) (lf 7986798631)) (lf 3506557)) (node (node (lf 1302559) (lf 112161863598126) (lf 1302559) (lf 1302559)) (node (lf 8707854109071898132620) (lf 1153052355886694412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722695761) (lf 107213927120940)) (node (node (lf 128104447385737) (lf 9298077853035035983936) (lf 128104447385737) (lf 128104447385737)) (node (lf 1108004270019068054) (lf 1153035863883120662) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304358953199) (lf 1135019269370642508))) (node (node (node (lf 4765048839) (lf 131951865233436) (lf 4765048839) (lf 4765048839)) (node (lf 516123) (lf 5534689829625983565832) (lf 516123) (lf 516123)) (node (lf 17248821465) (lf 8707800059272789360708) (lf 17248821465) (lf 17248821465)) (lf 3162451)) (node (node (lf 46732801187861) (lf 7527082324569524437036) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259986953) (lf 9003074032256896827400) (lf 57729259986953) (lf 57729259986953)) (lf 128108474212521) (lf 878297595318222876)) (node (node (lf 303139) (lf 139649654702126) (lf 303139) (lf 303139)) (node (lf 6510223437) (lf 1044913185855422478) (lf 6510223437) (lf 6510223437)) (lf 1990771) (lf 13087653934)) (node (node (lf 1433647) (lf 1080973869248577608) (lf 1433647) (lf 1433647)) (node (lf 15034163400) (lf 936838887815823396) (lf 15034163400) (lf 15034163400)) (lf 1157564759124213952) (lf 1080981571400237142))) (node (node (node (lf 900812293645844612) (lf 9371720695450234617886) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362592287) (lf 6789140484234552836104) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 1062963868517138502) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 118208171532423) (lf 112161729380396) (lf 118208171532423) (lf 118208171532423)) (node (lf 128107132035209) (lf 6789077436038792790028) (lf 128107132035209) (lf 128107132035209)) (lf 110016382146554406048989228) (lf 10469531676)) (node (node (lf 100617059377319) (lf 9298077846437966217268) (lf 100617059377319) (lf 100617059377319)) (node (lf 1080987069898653896) (lf 7674584206371291693076) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2023543) (lf 1144021519816441908)) (node (node (lf 925743) (lf 9372026965513663807564) (lf 925743) (lf 925743)) (node (lf 6510321741) (lf 1153049058962374692) (lf 6510321741) (lf 6510321741)) (lf 3473693) (lf 16912449603))))) (node (node (node (node (node (lf 548869) (lf 1144052856904466556) (lf 548869) (lf 548869)) (node (lf 532521) (lf 1080981565829988436) (lf 532521) (lf 532521)) (node (lf 6241820701) (lf 8560118003799113007142) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 13624270987) (lf 98966650126366) (lf 13624270987) (lf 13624270987)) (node (lf 8523341871) (lf 8781388844198808289288) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1062968266563715142) (lf 1876069) (lf 1876069)) (lf 3228003)) (node (node (lf 963870386419851410) (lf 1135001672419541036) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1044953874296242312) (lf 7674584201973245181964) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507057823949) (lf 1144021518205829148)) (node (node (lf 1384489) (lf 1144013269855010868) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 1153022669609173012) (lf 14430134419) (lf 14430134419)) (lf 13798700558169410289718) (lf 918841539252813888))) (node (node (node (lf 7158066364012550996100) (lf 8264952078723155656732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424767508503) (lf 138553498501216) (lf 65424767508503) (lf 65424767508503)) (node (lf 6376054815) (lf 882806686732550200) (lf 6376054815) (lf 6376054815)) (lf 3375425)) (node (node (lf 2080497675) (lf 9298239963929923944478) (lf 2080497675) (lf 2080497675)) (node (lf 46734412161093) (lf 882780298453483528) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1153040265822011472) (lf 15906676901) (lf 15906676901)) (lf 3162487)) (node (node (lf 237595) (lf 8264961095818015064110) (lf 237595) (lf 237595)) (node (lf 100344827939109294114947084) (lf 1062926485121712140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203907735727) (lf 1144021518340046878)) (node (node (lf 57727112224777) (lf 117659958689846) (lf 57727112224777) (lf 57727112224777)) (node (lf 103366625961301253300994070) (lf 7674674279463350894614) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1711436586065756252) (lf 13422362691))) (node (node (node (lf 13221601413) (lf 9371864809538799108124) (lf 13221601413) (lf 13221601413)) (node (lf 3825639465) (lf 7969624018563054534664) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457348688) (lf 1153051259327840312) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424585)) (node (node (lf 663565) (lf 1080956277062533160) (lf 663565) (lf 663565)) (node (lf 12027736550504384708614) (lf 8707800026287440527368) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577847527) (lf 3441023)) (node (node (lf 10671546511) (lf 1135002771931168814) (lf 10671546511) (lf 10671546511)) (node (lf 16040681615) (lf 9076473702282449567758) (lf 16040681615) (lf 16040681615)) (lf 132507192107241) (lf 13087637548)) (node (node (lf 1044936279962468488) (lf 117660629778496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5973401685) (lf 1153052356557783062) (lf 5973401685) (lf 5973401685)) (lf 141304359002353) (lf 123158389325908))) (node (node (node (lf 11208351879) (lf 9372080982320913285148) (lf 11208351879) (lf 11208351879)) (node (lf 1581213) (lf 7674512142180183867400) (lf 1581213) (lf 1581213)) (node (lf 876611) (lf 8707836088069808390212) (lf 876611) (lf 876611)) (lf 3408215)) (node (node (lf 98966046916740) (lf 9297969755648862617644) (lf 98966046916740) (lf 98966046916740)) (node (lf 48933166948361) (lf 6789041407241773760524) (lf 48933166948361) (lf 48933166948361)) (lf 1080992019110232232) (lf 878307490923020316)) (node (node (lf 88255274378863047984037892) (lf 105565196386356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396716473473078755400) (lf 1153035863346249742) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 135256306770130) (lf 918841538447507508)) (node (node (lf 131403384938639) (lf 138551887888456) (lf 131403384938639) (lf 131403384938639)) (node (lf 680011) (lf 140748494782500) (lf 680011) (lf 680011)) (lf 3449251) (lf 1144031966183538774)))) (node (node (node (node (lf 1204357) (lf 7895981168451274506268) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 16107044948) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 936839987327451174) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 3020136461) (lf 105563719991326) (lf 3020136461) (lf 3020136461)) (node (lf 1581241) (lf 747672309632122888) (lf 1581241) (lf 1581241)) (node (lf 7047258149) (lf 1108013059601662022) (lf 7047258149) (lf 7047258149)) (lf 3309929)) (node (node (lf 3825393685) (lf 9371909854331165917228) (lf 3825393685) (lf 3825393685)) (node (lf 1679563) (lf 1153011673955860492) (lf 1679563) (lf 1679563)) (lf 139104127393965) (lf 918821190502998046)) (node (node (lf 57727112241189) (lf 9298167918430513791028) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972254741) (lf 1107966880113016852) (lf 48933972254741) (lf 48933972254741)) (lf 140204310323415) (lf 1008911876090257472))) (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669479) (lf 9372081028500401651824) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114603743) (lf 9076680890955053170744) (lf 17114603743) (lf 17114603743)) (lf 3522881)) (node (node (lf 10671480967) (lf 9372080983420424912926) (lf 10671480967) (lf 10671480967)) (node (lf 97926681115943859833552900) (lf 9076680864566774104072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 1153055658985029712) (lf 7986815079) (lf 7986815079)) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 7896071250339426730030) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 130306155323533) (lf 9002947933666353479692) (lf 130306155323533) (lf 130306155323533)) (lf 17114718383) (lf 1008913530189774888)) (node (node (lf 101716168335525) (lf 7527172407557188288576) (lf 101716168335525) (lf 101716168335525)) (node (lf 119311441748119) (lf 1153029266813255702) (lf 119311441748119) (lf 119311441748119)) (lf 17249050861) (lf 1144024264971190339))) (node (node (node (lf 1543577607) (lf 1134992876326518812) (lf 1543577607) (lf 1543577607)) (node (lf 106115288719529) (lf 5460875831733246869512) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321425) (lf 936856480001867844) (lf 15101321425) (lf 15101321425)) (lf 3391821)) (node (node (lf 14161191059) (lf 131952670539816) (lf 14161191059) (lf 14161191059)) (node (lf 57729259987013) (lf 8560262102494514708488) (lf 57729259987013) (lf 57729259987013)) (lf 13282160193960349040712) (lf 878288799225069596)) (node (node (lf 15101075615) (lf 9298122879135705120814) (lf 15101075615) (lf 15101075615)) (node (lf 130855844003982) (lf 1153012773601722382) (lf 130855844003982) (lf 130855844003982)) (lf 141303419347177) (lf 878307492130979886)) (node (node (lf 3020201997) (lf 9298167925027583557696) (lf 3020201997) (lf 3020201997)) (node (lf 6510288981) (lf 747687702794911780) (lf 6510288981) (lf 6510288981)) (lf 141304358904001) (lf 688195))) (node (node (node (lf 335881) (lf 6641602572536254922782) (lf 335881) (lf 335881)) (node (lf 2072757) (lf 1153002877594271752) (lf 2072757) (lf 2072757)) (node (lf 1990885) (lf 1153049061109858372) (lf 1990885) (lf 1990885)) (lf 3359067)) (node (node (lf 5838725143) (lf 7896071249239915102252) (lf 5838725143) (lf 5838725143)) (node (lf 57729796874249) (lf 5534689831825006821388) (lf 57729796874249) (lf 57729796874249)) (lf 7449960523) (lf 89620667334684)) (node (node (lf 8412526037914533249156) (lf 8265042163909842763828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15101206729) (lf 1153049057485979662) (lf 15101206729) (lf 15101206729)) (lf 13724936101522781667380) (lf 1008905279020490804)) (node (node (lf 130853629116558) (lf 1080976068271833164) (lf 130853629116558) (lf 130853629116558)) (node (lf 1810635) (lf 8781587017975575740452) (lf 1810635) (lf 1810635)) (lf 3383707) (lf 16107044931)))) (node (node (node (node (lf 1204359) (lf 9371720694350722990108) (lf 1204359) (lf 1204359)) (node (lf 11363446580124630417428) (lf 17046683732) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832738461) (lf 7969930279830390702118) (lf 14832738461) (lf 14832738461)) (lf 3162407)) (node (node (lf 112710479093893) (lf 9298077834343338311710) (lf 112710479093893) (lf 112710479093893)) (node (lf 565315) (lf 9002758780282980319240) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1108016358136594502) (lf 7852564549) (lf 7852564549)) (lf 3162479)) (node (node (lf 5973155863) (lf 9298239971626505338924) (lf 5973155863) (lf 5973155863)) (node (lf 1679437) (lf 8707691942095406694412) (lf 1679437) (lf 1679437)) (lf 9298226494919463764140) (lf 963857187447791646)) (node (node (lf 31338833174537) (lf 138550545711156) (lf 31338833174537) (lf 31338833174537)) (node (lf 102762089264516544363790356) (lf 9002947938064399990804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1144050111280365782) (lf 1135012667535679552))) (node (node (node (lf 4630683653) (lf 105563585773596) (lf 4630683653) (lf 4630683653)) (node (lf 135252279746726) (lf 118753161953307) (lf 135252279746726) (lf 135252279746726)) (node (lf 14967038111) (lf 1107986671322316856) (lf 14967038111) (lf 14967038111)) (lf 3342661)) (node (node (lf 1006739465) (lf 95668786282536) (lf 1006739465) (lf 1006739465)) (node (lf 1026932878649893058) (lf 1044909887320539144) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927751) (lf 9003074076237361938520) (lf 7449927751) (lf 7449927751)) (lf 3416479)) (node (node (lf 14832345237) (lf 7527172397661583638574) (lf 14832345237) (lf 14832345237)) (node (lf 8707854109071898132676) (lf 9076770938758344933388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211053) (lf 878307491996762156)) (node (node (lf 128105521160359) (lf 7896125303430559924288) (lf 128105521160359) (lf 128105521160359)) (node (lf 1108007568621101266) (lf 7969930271034297679894) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 14093884496544902529086) (lf 1080976073842098252))) (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (node (lf 105565532897448) (lf 7969633025762309292040) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101305041) (lf 140750642266180) (lf 15101305041) (lf 15101305041)) (lf 3178833)) (node (node (lf 3557007381) (lf 95669054717996) (lf 3557007381) (lf 3557007381)) (node (lf 44535120453641) (lf 1153040260990173192) (lf 44535120453641) (lf 44535120453641)) (lf 13282160193960348811304) (lf 774704902311346204)) (node (node (lf 123158188507292) (lf 131953073193006) (lf 123158188507292) (lf 123158188507292)) (node (lf 1712209) (lf 1153029266276384782) (lf 1712209) (lf 1712209)) (lf 1153054011731837136) (lf 963865983540813870)) (node (node (lf 130303739076749) (lf 139650862661696) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159866687688) (lf 8560118002699601379364) (lf 123159866687688) (lf 123159866687688)) (lf 141303419248833) (lf 139646433132611))) (node (node (node (lf 110512261111941) (lf 8855211861385427648542) (lf 110512261111941) (lf 110512261111941)) (node (lf 1135012671294636188) (lf 7969669054559328321544) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1990887) (lf 1153055658179723332) (lf 1990887) (lf 1990887)) (lf 3539291)) (node (node (lf 118208171532435) (lf 9371810775139363586092) (lf 118208171532435) (lf 118208171532435)) (node (lf 128107668906181) (lf 7969660049559096819724) (lf 128107668906181) (lf 128107668906181)) (lf 68727060930605) (lf 1008892084880957468)) (node (node (lf 88859811084653856798556166) (lf 7896125296833490157620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132505178579145) (lf 7674521155976508391444) (lf 132505178579145) (lf 132505178579145)) (lf 138554908754100) (lf 12080144436)) (node (node (lf 7583686697) (lf 9298122895628379537484) (lf 7583686697) (lf 7583686697)) (node (lf 122060556353738) (lf 8707836070477622345764) (lf 122060556353738) (lf 122060556353738)) (lf 3375389) (lf 1144046255204073539)))) (node (node (node (node (lf 1335435) (lf 9297942725255005323292) (lf 1335435) (lf 1335435)) (node (lf 1098979476296204436) (lf 9372026971011221946454) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338135) (lf 1153040263003439142) (lf 6510338135) (lf 6510338135)) (lf 3424565)) (node (node (lf 918828891447050372) (lf 1144001175227105310) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1614019) (lf 7674674271766769500168) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 8560262142076933308496) (lf 16443580645) (lf 16443580645)) (lf 3342703)) (node (node (lf 5973155849) (lf 9372080991117006307372) (lf 5973155849) (lf 5973155849)) (node (lf 59928551661581) (lf 8707745985290935238668) (lf 59928551661581) (lf 59928551661581)) (lf 13503521126143666995246) (lf 13087522846)) (node (node (lf 2751766537) (lf 112162400469046) (lf 2751766537) (lf 2751766537)) (node (lf 48934106488855) (lf 1153051256911921172) (lf 48934106488855) (lf 48934106488855)) (lf 1144050110474928310) (lf 918844280247222339))) (node (node (node (lf 11074084997) (lf 918820091528314908) (lf 11074084997) (lf 11074084997)) (node (lf 1515577) (lf 5534653800828964536328) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 9002947957855609290808) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 5435940873) (lf 105564391079976) (lf 5435940873) (lf 5435940873)) (node (lf 1026932878448541828) (lf 1107960283043250184) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 1153055660595642472) (lf 6912794663) (lf 6912794663)) (lf 3539325)) (node (node (lf 10551816850382935736334) (lf 963865983540953134) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8707854107422429315212) (lf 7674512145478718750734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194665) (lf 1080971124496269356)) (node (node (lf 128105521160329) (lf 1080969471202066496) (lf 128105521160329) (lf 128105521160329)) (node (lf 1108007568621101206) (lf 9076770944255903072278) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 141304358887647) (lf 1144026463994478659))) (node (node (node (lf 9597689991) (lf 9298239962830412316700) (lf 9597689991) (lf 9597689991)) (node (lf 1007679) (lf 6051198663690790535176) (lf 1007679) (lf 1007679)) (node (lf 17248821457) (lf 8781587035567761784900) (lf 17248821457) (lf 17248821457)) (lf 3375445)) (node (node (lf 83418980840616371454885892) (lf 810742496564248620) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 48933703852101) (lf 1153051256106614792) (lf 48933703852101) (lf 48933703852101)) (lf 132506789159081) (lf 810737553593761820)) (node (node (lf 319523) (lf 9372080992216517935150) (lf 319523) (lf 319523)) (node (lf 7583965261) (lf 1107963581578133518) (lf 7583965261) (lf 7583965261)) (lf 7986913395) (lf 1135002771931029550)) (node (node (lf 3154436111) (lf 13422461000) (lf 3154436111) (lf 3154436111)) (node (lf 778333) (lf 972867685371658276) (lf 778333) (lf 778333)) (lf 1157564758318907584) (lf 14362001475))) (node (node (node (lf 900812293645844612) (lf 7084333437505344225310) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8523358271) (lf 738665110377365512) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 1071971067906097222) (lf 1925283) (lf 1925283)) (lf 3490145)) (node (node (lf 118209782210711) (lf 9371864818334892130348) (lf 118209782210711) (lf 118209782210711)) (node (lf 128107668906121) (lf 7969669056758351577100) (lf 128107668906121) (lf 128107668906121)) (lf 139104396091627) (lf 13087506460)) (node (node (lf 127005875314855) (lf 1008905279020630068) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 7231952420594004721684) (lf 1728595) (lf 1728595)) (lf 69826975260759) (lf 12214362166)) (node (node (lf 368681) (lf 138552156323916) (lf 368681) (lf 368681)) (node (lf 8389402717) (lf 1153051257985663012) (lf 8389402717) (lf 8389402717)) (lf 3490077) (lf 16913031292))))) (node (node (node (node (node (lf 548883) (lf 6641584557038233780252) (lf 548883) (lf 548883)) (node (lf 925737) (lf 14362001492) (lf 925737) (lf 925737)) (node (lf 8389369933) (lf 9002839861568947552294) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 111060205011083) (lf 9371756724247253647390) (lf 111060205011083) (lf 111060205011083)) (node (lf 8523341855) (lf 9002749773083725561864) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 1071975465952673862) (lf 7315726437) (lf 7315726437)) (lf 3260771)) (node (node (lf 963870385950048390) (lf 1144008871808499756) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1044953874766045320) (lf 7969732107153134878732) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 132507057823917) (lf 878296495940796446)) (node (node (lf 2751782949) (lf 8265105214304626065460) (lf 2751782949) (lf 2751782949)) (node (lf 16309182611) (lf 9076680871163843870740) (lf 16309182611) (lf 16309182611)) (lf 140204310421719) (lf 105558753960000))) (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (node (lf 65424633159703) (lf 9372081019704308629600) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 7674728341350577111096) (lf 8523603999) (lf 8523603999)) (lf 3408193)) (node (node (lf 3154370575) (lf 9372026940224896368670) (lf 3154370575) (lf 3154370575)) (node (lf 97926681115943860034904130) (lf 7674728314962298044424) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 1153049061915164752) (lf 16443547845) (lf 16443547845)) (lf 3228023)) (node (node (lf 253979) (lf 100067235512366) (lf 253979) (lf 253979)) (node (lf 100344827939109294114897932) (lf 140746884169740) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175194287) (lf 774711505823563816)) (node (node (lf 7046897705) (lf 9298167919530025418806) (lf 7046897705) (lf 7046897705)) (node (lf 103367511432038939215151126) (lf 7969822184643240591382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1711436586065690716) (lf 13423370312))) (node (node (node (lf 13221666949) (lf 1008892084881096732) (lf 13221666949) (lf 13221666949)) (node (lf 4362543145) (lf 8707493781512778776584) (lf 4362543145) (lf 4362543145)) (node (lf 1585320401457315920) (lf 9003083065844430651448) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457353)) (node (node (lf 663561) (lf 11274977320) (lf 663561) (lf 663561)) (node (lf 1646665) (lf 9002947931467330224136) (lf 1646665) (lf 1646665)) (lf 16040911015) (lf 3506559)) (node (node (lf 122056462221454) (lf 1144009971320127534) (lf 122056462221454) (lf 122056462221454)) (node (lf 16040845455) (lf 1153003977508569102) (lf 16040845455) (lf 16040845455)) (lf 141303419363565) (lf 1135001675037114412)) (node (node (lf 1044936279962452104) (lf 9298122889031309770816) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510288983) (lf 1153055655092715542) (lf 6510288983) (lf 6510288983)) (lf 141304359002337) (lf 131948912214083))) (node (node (node (lf 11208417415) (lf 6420223629252828135454) (lf 11208417415) (lf 11208417415)) (node (lf 2072769) (lf 7969660047360073564168) (lf 2072769) (lf 2072769)) (node (lf 942147) (lf 9076770969544670511172) (lf 942147) (lf 942147)) (lf 3424599)) (node (node (lf 98966516703364) (lf 9371756731943835041836) (lf 98966516703364) (lf 98966516703364)) (node (lf 57729259970569) (lf 7674485122781442850828) (lf 57729259970569) (lf 57729259970569)) (lf 1080992018976014504) (lf 900805692213452828)) (node (node (lf 88255274414891845003001860) (lf 9298023803242437673012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027432137) (lf 8560262105793049591822) (lf 14027432137) (lf 14027432137)) (lf 68727329415253) (lf 98966985932852)) (node (node (lf 11745411214) (lf 139651399532616) (lf 11745411214) (lf 11745411214)) (node (lf 104576584825608356753915930) (lf 7969930278730879074340) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3482023) (lf 15033172035)))) (node (node (node (node (lf 1335429) (lf 8855211860285916020764) (lf 1335429) (lf 1335429)) (node (lf 31339638464533) (lf 1135039055815114836) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980386013) (lf 972868784883286054) (lf 16980386013) (lf 16980386013)) (lf 3227941)) (node (node (lf 5167620109) (lf 109961766567966) (lf 5167620109) (lf 5167620109)) (node (lf 17248559289) (lf 7674593206973476683784) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 140753058463814) (lf 7852630117) (lf 7852630117)) (lf 3178861)) (node (node (lf 5972877333) (lf 123156845821996) (lf 5972877333) (lf 5972877333)) (node (lf 15772262603) (lf 1153012773467504652) (lf 15772262603) (lf 15772262603)) (lf 9298240007368016167116) (lf 918841536971112478)) (node (node (lf 3825541159) (lf 131953475846196) (lf 3825541159) (lf 3825541159)) (node (lf 64327403610133) (lf 140747421040660) (lf 64327403610133) (lf 64327403610133)) (lf 140204310323383) (lf 12886237248))) (node (node (node (lf 2483134469) (lf 7379562406379015110684) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669463) (lf 139654889193596) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321375) (lf 1153029269094957112) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 11745222791) (lf 7084324435803647606824) (lf 11745222791) (lf 11745222791)) (node (lf 125907840344261) (lf 1153029265873731592) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 1153056758496673872) (lf 7047274567) (lf 7047274567)) (lf 3219847)) (node (node (lf 1279072873654468628) (lf 105564793733166) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 130306960629957) (lf 1153035863212032012) (lf 130306960629957) (lf 130306960629957)) (lf 9372026984762366017710) (lf 13087604776)) (node (node (lf 92919941079177) (lf 8855337980866691924032) (lf 92919941079177) (lf 92919941079177)) (node (lf 122610110881943) (lf 936831191234428950) (lf 122610110881943) (lf 122610110881943)) (lf 1153060609204256988) (lf 1144024269602144328))) (node (node (node (lf 2617319431) (lf 1144000075715477532) (lf 2617319431) (lf 2617319431)) (node (lf 106115288703145) (lf 6051171642093026263048) (lf 106115288703145) (lf 106115288703145)) (node (lf 17248821471) (lf 972885277557702724) (lf 17248821471) (lf 17248821471)) (lf 3440973)) (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (node (lf 40136939708425) (lf 8707836055084459556872) (lf 40136939708425) (lf 40136939708425)) (lf 13282160193960349040680) (lf 756694358065217564)) (node (node (lf 15101075613) (lf 9371909855430677545006) (lf 15101075613) (lf 15101075613)) (node (lf 1071978771065159822) (lf 7231952417295469838350) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 141303419347153) (lf 900827139535339566)) (node (node (lf 7315234853) (lf 131954281152576) (lf 7315234853) (lf 7315234853)) (node (lf 5973385289) (lf 7674593222366639472676) (lf 5973385289) (lf 5973385289)) (lf 141304358772929) (lf 1597524))) (node (node (node (lf 598025) (lf 7084324430306089467934) (lf 598025) (lf 598025)) (node (lf 1417373) (lf 6789077433839769534472) (lf 1417373) (lf 1417373)) (node (lf 1876163) (lf 9003074065242245660740) (lf 1876163) (lf 1876163)) (lf 3391835)) (node (node (lf 5838921751) (lf 8265006130714777223212) (lf 5838921751) (lf 5838921751)) (node (lf 57730333745161) (lf 6051198665889813790732) (lf 57730333745161) (lf 57730333745161)) (lf 16040960235) (lf 85767544659996)) (node (node (lf 8412526040113556504708) (lf 109963242962996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16174948553) (lf 1153051256509267982) (lf 16174948553) (lf 16174948553)) (lf 13724904574675183108148) (lf 1008913530995081268)) (node (node (lf 4362461229) (lf 13690896460) (lf 4362461229) (lf 4362461229)) (node (lf 1827027) (lf 9002947946860493013028) (lf 1827027) (lf 1827027)) (lf 3178773) (lf 16107724912)))) (node (node (node (node (lf 1335431) (lf 783712102706954268) (lf 1335431) (lf 1335431)) (node (lf 11363716797751741530132) (lf 9298167937122211463254) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16980353181) (lf 8560226090190170095654) (lf 16980353181) (lf 16980353181)) (lf 3211559)) (node (node (lf 112711552966797) (lf 1080950779504394270) (lf 112711552966797) (lf 112711552966797)) (node (lf 581699) (lf 1153012773199069192) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 140753461166150) (lf 7852564517) (lf 7852564517)) (lf 3244399)) (node (node (lf 3825377289) (lf 9372026947921477763116) (lf 3825377289) (lf 3825377289)) (node (lf 59928820162629) (lf 1153022669072302092) (lf 59928820162629) (lf 59928820162629)) (lf 1957999) (lf 1080950779504255006)) (node (node (lf 57728185999399) (lf 139650057355316) (lf 57728185999399) (lf 57728185999399)) (node (lf 102762974726248130400632852) (lf 1153035863748902932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144050111280365750) (lf 1135014321366990912))) (node (node (node (lf 4630814725) (lf 900805693018800156) (lf 4630814725) (lf 4630814725)) (node (lf 135252279746710) (lf 17180876870) (lf 135252279746710) (lf 135252279746710)) (node (lf 2089183) (lf 140749836959800) (lf 2089183) (lf 2089183)) (lf 3162439)) (node (node (lf 122893) (lf 810740297540993064) (lf 122893) (lf 122893)) (node (lf 918844288368394372) (lf 1062924286098456584) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927719) (lf 1153051261475323992) (lf 7449927719) (lf 7449927719)) (lf 3441021)) (node (node (lf 1286285) (lf 8855337970971087274030) (lf 1286285) (lf 1286285)) (node (lf 8117504253868195217548) (lf 1153040261258608652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211049) (lf 918841537910636588)) (node (node (lf 128104447402121) (lf 8265060184905422045248) (lf 128104447402121) (lf 128104447402121)) (node (lf 999917878962176150) (lf 8707800033984021921814) (lf 999917878962176150) (lf 999917878962176150)) (lf 14093884496544902398014) (lf 13690830915))) (node (node (node (lf 2617434119) (lf 9371909845535072895004) (lf 2617434119) (lf 2617434119)) (node (lf 105565532881064) (lf 9002650693891923230728) (lf 105565532881064) (lf 105565532881064)) (node (lf 17248821469) (lf 7969930296323065118788) (lf 17248821469) (lf 17248821469)) (lf 3211601)) (node (node (lf 5704491029) (lf 9371729710346070769708) (lf 5704491029) (lf 5704491029)) (node (lf 57730333745223) (lf 9076842994153359736840) (lf 57730333745223) (lf 57730333745223)) (lf 132506789404841) (lf 878296495806578716)) (node (node (lf 15033958558) (lf 9298239972726016966702) (lf 15033958558) (lf 15033958558)) (node (lf 5436448841) (lf 936826793187917838) (lf 5436448841) (lf 5436448841)) (lf 1153054011731804368) (lf 1080971124630487086)) (node (node (lf 15906218125) (lf 9372081002112122585152) (lf 15906218125) (lf 15906218125)) (node (lf 15034163414) (lf 1153022670682914852) (lf 15034163414) (lf 15034163414)) (lf 1157564759124345056) (lf 139651063988308))) (node (node (node (lf 92368171745412) (lf 94568603549726) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362592311) (lf 1153003977105915912) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 972891874627551302) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 118209782145171) (lf 109962706092076) (lf 118209782145171) (lf 118209782145171)) (node (lf 119310502109321) (lf 8707529812508821061644) (lf 119310502109321) (lf 119310502109321)) (lf 62129722466349) (lf 1080971123422527516)) (node (node (lf 88859811120682653817520134) (lf 8855355988668131672116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132506252353741) (lf 7969669061156398088212) (lf 132506252353741) (lf 132506252353741)) (lf 134706416615604) (lf 1135006070465912884)) (node (node (lf 532527) (lf 9298167931624653324364) (lf 532527) (lf 532527)) (node (lf 1810525) (lf 9076770951952484466724) (lf 1810525) (lf 1810525)) (lf 3391773) (lf 1144046259834699888)))) (node (node (node (node (lf 1597579) (lf 9371729701549977747484) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 138552827412566) (lf 1499191) (lf 1499191)) (node (lf 8523620447) (lf 1153049059096592422) (lf 8523620447) (lf 8523620447)) (lf 3424567)) (node (node (lf 918828892453707914) (lf 117658348077086) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1663171) (lf 7969822176946659196936) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 8707836094666878156880) (lf 15638241477) (lf 15638241477)) (lf 3457393)) (node (node (lf 1261056275651919880) (lf 7084360467899201519662) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 100344827939109294114947140) (lf 9076680866765797359628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194347) (lf 1134993975838007326)) (node (node (lf 7046766629) (lf 1080963973643927606) (lf 7046766629) (lf 7046766629)) (node (lf 65426915254295) (lf 1153055654958497812) (lf 65426915254295) (lf 65426915254295)) (lf 1024123) (lf 109956800512067))) (node (node (node (lf 13221568645) (lf 8855355975473992138780) (lf 13221568645) (lf 13221568645)) (node (lf 3825655861) (lf 7231754255613330292744) (lf 3825655861) (lf 3825655861)) (node (lf 12986944728738600517712) (lf 1153035866164822072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342663)) (node (node (lf 663567) (lf 900812290088566824) (lf 663567) (lf 663567)) (node (lf 12027736550504451858498) (lf 140746615734280) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040927463) (lf 1153056760107286632) (lf 16040927463) (lf 16040927463)) (lf 3359103)) (node (node (lf 10551960965571011592206) (lf 1008901980485746734) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8707854109071898083468) (lf 6789077437138304417806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584194641) (lf 11543085091)) (node (node (lf 828755251310133384) (lf 12885590080) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1108007568553951382) (lf 1153040261929697302) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140754603131102) (lf 1144026468625399884))) (node (node (node (lf 10134560903) (lf 9372026939125384740892) (lf 10134560903) (lf 10134560903)) (node (lf 11585104751532353863706) (lf 6124985639985762959368) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 9445746397716005191888) (lf 9002947964452679057476) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3391829)) (node (node (lf 810733704834072708) (lf 8264952087519248678956) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 57729796874309) (lf 9003083039456151584776) (lf 57729796874309) (lf 57729796874309)) (lf 1080992019110461640) (lf 810733699330375708)) (node (node (lf 1351843) (lf 100067638165556) (lf 1351843) (lf 1351843)) (node (lf 6510223433) (lf 140747018387470) (lf 6510223433) (lf 6510223433)) (lf 16577896691) (lf 1135014320159031342)) (node (node (lf 7449468967) (lf 1144024264971288648) (lf 7449468967) (lf 7449468967)) (node (lf 761931) (lf 1044925280483328036) (lf 761931) (lf 761931)) (lf 1157563658807279808) (lf 14362894422))) (node (node (node (lf 109962438189190) (lf 95668115193886) (lf 109962438189190) (lf 109962438189190)) (node (lf 4228309023) (lf 7674584199774221926408) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1107999865461932102) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 118209782145159) (lf 963864884029325356) (lf 118209782145159) (lf 118209782145159)) (node (lf 1044953874766045380) (lf 9076473701182937939980) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 132507057873101) (lf 1134992876326379548)) (node (node (lf 8486285992611741450374) (lf 1080962874132299828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839167571) (lf 828743699994705940) (lf 5839167571) (lf 5839167571)) (lf 69826975162455) (lf 13087719478)) (node (node (lf 532525) (lf 139651667968076) (lf 532525) (lf 532525)) (node (lf 6510321693) (lf 1153052357497307172) (lf 6510321693) (lf 6510321693)) (lf 3522845) (lf 17046683715))))) (node (node (node (node (node (lf 1106053) (lf 756690504942682140) (lf 1106053) (lf 1106053)) (node (lf 925761) (lf 1144031961552699476) (lf 925761) (lf 925761)) (node (lf 6241755165) (lf 1153022670817132582) (lf 6241755165) (lf 6241755165)) (lf 3522847)) (node (node (lf 1155085) (lf 100066161770526) (lf 1155085) (lf 1155085)) (node (lf 1581121) (lf 1153011673687425032) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1108004263508508742) (lf 7852597349) (lf 7852597349)) (lf 3178857)) (node (node (lf 963870386419851398) (lf 8855401020266358947884) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8560262142083443753096) (lf 8707601870102859120652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104396091597) (lf 878297595452440606)) (node (node (lf 31338833174565) (lf 117659824472116) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089988771729391762) (lf 1153029266679037972) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 140204310421687) (lf 107215269298240))) (node (node (node (lf 2483101701) (lf 9297969746852769595420) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101321431) (lf 7969876246530466807864) (lf 15101321431) (lf 15101321431)) (lf 3440961)) (node (node (lf 10671480971) (lf 138549069316126) (lf 10671480971) (lf 10671480971)) (node (lf 97926681079912863791333380) (lf 7969876220142187741192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1153051260938453072) (lf 15369543845) (lf 15369543845)) (lf 3252619)) (node (node (lf 1286173) (lf 7379562416274619760686) (lf 1286173) (lf 1286173)) (node (lf 130305886871749) (lf 7969930265536739541004) (lf 130305886871749) (lf 130305886871749)) (lf 17114718443) (lf 810740302842593320)) (node (node (lf 7046766601) (lf 131953610063926) (lf 7046766601) (lf 7046766601)) (node (lf 103367511432038389123694614) (lf 1153022669743390742) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 14020088513050675347548) (lf 1135017065582231619))) (node (node (node (lf 13221798021) (lf 1080949679992766492) (lf 13221798021) (lf 13221798021)) (node (lf 106115288719541) (lf 9002641686692668473352) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401323098192) (lf 1153052358839484472) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162443)) (node (node (lf 1543675923) (lf 8855401018067335692328) (lf 1543675923) (lf 1543675923)) (node (lf 44535120453701) (lf 9076734907762302648328) (lf 44535120453701) (lf 44535120453701)) (lf 16577781927) (lf 3539327)) (node (node (lf 12953313437) (lf 8855401021365870575662) (lf 12953313437) (lf 12953313437)) (node (lf 130856783577290) (lf 7674584203072756809742) (lf 130856783577290) (lf 130856783577290)) (lf 141303419363561) (lf 1135014320024813612)) (node (node (lf 1417261) (lf 9371909865326282195008) (lf 1417261) (lf 1417261)) (node (lf 5973401673) (lf 1153056754604359702) (lf 5973401673) (lf 5973401673)) (lf 141304359002305) (lf 131954482479188))) (node (node (node (lf 1122313) (lf 7084306415907579953182) (lf 1122313) (lf 1122313)) (node (lf 1482925) (lf 8707529810309797806088) (lf 1482925) (lf 1482925)) (node (lf 106994141370981130044981282) (lf 1153040265016705092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473751)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (node (lf 57730333810761) (lf 7969633027961332547596) (lf 57730333810761) (lf 57730333810761)) (lf 1925227) (lf 900827138327379996)) (node (node (lf 99517413531813) (lf 9371810779537410097204) (lf 99517413531813) (lf 99517413531813)) (node (lf 15101206733) (lf 9076770939857856561166) (lf 15101206733) (lf 15101206733)) (lf 68727329300565) (lf 98961684193332)) (node (node (lf 15973343398) (lf 9372081006510169096264) (lf 15973343398) (lf 15973343398)) (node (lf 1827037) (lf 8560226089090658467876) (lf 1827037) (lf 1827037)) (lf 3514795) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 94568469331996) (lf 1597573) (lf 1597573)) (node (lf 64325255864357) (lf 1144046255204073556) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101304989) (lf 1044926379994955814) (lf 15101304989) (lf 15101304989)) (lf 3260709)) (node (node (lf 5167751181) (lf 8855355976573503766558) (lf 5167751181) (lf 5167751181)) (node (lf 2105537) (lf 7969741112153366380552) (lf 2105537) (lf 2105537)) (node (lf 7315693637) (lf 1099008059235991622) (lf 7315693637) (lf 7315693637)) (lf 3195245)) (node (node (lf 3825393673) (lf 9298167914032467279916) (lf 3825393673) (lf 3825393673)) (node (lf 1925323) (lf 7231952416195958210572) (lf 1925323) (lf 1925323)) (lf 9298240007368016167084) (lf 86867056287774)) (node (node (lf 2751782921) (lf 9298239976024551850036) (lf 2751782921) (lf 2751782921)) (node (lf 64327135043605) (lf 7969930269934786052116) (lf 64327135043605) (lf 64327135043605)) (lf 140204310192311) (lf 12885450816))) (node (node (node (lf 4630618117) (lf 7527136358968959959068) (lf 4630618117) (lf 4630618117)) (node (lf 135801968320663) (lf 74771488530440) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 936849882932101176) (lf 1827031) (lf 1827031)) (lf 3178821)) (node (node (lf 11745353871) (lf 94569274638376) (lf 11745353871) (lf 11745353871)) (node (lf 112713432342661) (lf 936823494653034504) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 9076843038133824847960) (lf 7047274535) (lf 7047274535)) (lf 3375485)) (node (node (lf 1279072873654468620) (lf 9298023799943902789678) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 121509793800333) (lf 8560262104693537964044) (lf 121509793800333) (lf 121509793800333)) (lf 1974385) (lf 1134999476013858856)) (node (node (lf 128104447402149) (lf 109964048269376) (lf 128104447402149) (lf 128104447402149)) (node (lf 135804250415255) (lf 1107967979624644630) (lf 135804250415255) (lf 135804250415255)) (lf 2089087) (lf 112155823800387))) (node (node (node (lf 4764803079) (lf 8265105201110486532124) (lf 4764803079) (lf 4764803079)) (node (lf 105565532897460) (lf 639585918575034376) (lf 105565532897460) (lf 105565532897460)) (node (lf 141302345474265) (lf 1044942872669372484) (lf 141302345474265) (lf 141302345474265)) (lf 3457357)) (node (node (lf 115458788458643) (lf 7084333445201925619756) (lf 115458788458643) (lf 115458788458643)) (node (lf 48933703852103) (lf 8781623031379431981064) (lf 48933703852103) (lf 48933703852103)) (lf 108807456308923179341512744) (lf 878294296783290396)) (node (node (lf 12886196380) (lf 123156980039726) (lf 12886196380) (lf 12886196380)) (node (lf 130856783577230) (lf 7674674275065304383502) (lf 130856783577230) (lf 130856783577230)) (lf 141303419314385) (lf 918841538044854318)) (node (node (lf 7315234829) (lf 9298239982621621616704) (lf 7315234829) (lf 7315234829)) (node (lf 6510288969) (lf 8560036937906308562980) (lf 6510288969) (lf 6510288969)) (lf 141304224686305) (lf 138546787287107))) (node (node (node (lf 4899282953) (lf 7527046288075924013086) (lf 4899282953) (lf 4899282953)) (node (lf 2072749) (lf 675614715594063880) (lf 2072749) (lf 2072749)) (node (lf 1876131) (lf 1153051260133146692) (lf 1876131) (lf 1876131)) (lf 3440987)) (node (node (lf 84023517546408279781031942) (lf 105564659515436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99135164195684672269221896) (lf 6789068428839538032652) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1941613) (lf 107212853379100)) (node (node (lf 88858040197222780681601030) (lf 9371846808334429126708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16175079633) (lf 1153056754067488782) (lf 16175079633) (lf 16175079633)) (lf 13724936101521842143284) (lf 12080021539)) (node (node (lf 385069) (lf 8855401037858544992332) (lf 385069) (lf 385069)) (node (lf 1827019) (lf 9076734923155465437220) (lf 1827019) (lf 1827019)) (lf 3277079) (lf 1135039055815114819)))) (node (node (node (node (lf 1597575) (lf 7895990175650529263644) (lf 1597575) (lf 1597575)) (node (lf 12416622741) (lf 131955757547606) (lf 12416622741) (lf 12416622741)) (node (lf 1135030266232406172) (lf 1153035864956862502) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3309863)) (node (node (lf 774704907278172292) (lf 10603888670) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 614467) (lf 7231952413996934955016) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 140753863868486) (lf 6778560549) (lf 6778560549)) (lf 3285391)) (node (node (lf 5972860937) (lf 138550008840236) (lf 5972860937) (lf 5972860937)) (node (lf 44535388872717) (lf 7674728317161321299980) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574767) (lf 1080971123556745246)) (node (node (lf 57727112241161) (lf 105565330604086) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 1153040261795479572) (lf 1761367) (lf 1761367)) (lf 1144050111280234678) (lf 1144019866924638272))) (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (node (lf 1107986675685179542) (lf 5239505895649074839560) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1826975) (lf 7969930289725995352120) (lf 1826975) (lf 1826975)) (lf 3211591)) (node (node (lf 5435940877) (lf 98967321215016) (lf 5435940877) (lf 5435940877)) (node (lf 8412634141899923931268) (lf 1071931485487415304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 9076870059731589120088) (lf 7986798663) (lf 7986798663)) (lf 3473789)) (node (node (lf 1810589) (lf 109962840309806) (lf 1810589) (lf 1810589)) (node (lf 8707800064226900869260) (lf 1153049057351761932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211025) (lf 94568939421740)) (node (node (lf 128105521160357) (lf 112163071557696) (lf 128105521160357) (lf 128105521160357)) (node (lf 9076798002144061571222) (lf 9076734915458884042774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544365527102) (lf 13691805772))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (node (lf 516147) (lf 1152999579059339272) (lf 516147) (lf 516147)) (node (lf 15101272273) (lf 8560226106682844512324) (lf 15101272273) (lf 15101272273)) (lf 3293521)) (node (node (lf 5704687637) (lf 7084360466799689891884) (lf 5704687637) (lf 5704687637)) (node (lf 48933166964745) (lf 1153049057083326472) (lf 48933166964745) (lf 48933166964745)) (lf 132506789388457) (lf 783712101566103580)) (node (node (lf 15033958556) (lf 138550143057966) (lf 15033958556) (lf 15033958556)) (node (lf 62128917192781) (lf 972855590743752718) (lf 62128917192781) (lf 62128917192781)) (lf 1153054011597586640) (lf 11677491246)) (node (node (lf 129753983254668) (lf 112163608428616) (lf 129753983254668) (lf 129753983254668)) (node (lf 14564376776) (lf 7674728330355460833316) (lf 14564376776) (lf 14564376776)) (lf 1157564759124345024) (lf 1080981565829988419))) (node (node (node (lf 109960357789828) (lf 9297933719155262193694) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362592303) (lf 6125057697579801018376) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1044949469739221062) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 100615985488007) (lf 918828887621337132) (lf 100615985488007) (lf 100615985488007)) (node (lf 128106595131529) (lf 1153002877862707212) (lf 128106595131529) (lf 128106595131529)) (lf 68726792233005) (lf 10940022812)) (node (node (lf 88859811120685952352403462) (lf 112162266251316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353737) (lf 1153003977911222292) (lf 132506252353737) (lf 132506252353737)) (lf 138554908639412) (lf 1144013269854871604)) (node (node (lf 7583834159) (lf 131955086458956) (lf 7583834159) (lf 7583834159)) (node (lf 6510321749) (lf 1153040262869221412) (lf 6510321749) (lf 6510321749)) (lf 3440925) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 7379508363183486566428) (lf 1335443) (lf 1335443)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338079) (lf 1153051258119880742) (lf 6510338079) (lf 6510338079)) (lf 3359035)) (node (node (lf 918828892453707908) (lf 123155906297886) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1728707) (lf 8560117987306438590472) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 9002983999846767853648) (lf 15638241445) (lf 15638241445)) (lf 3482023)) (node (node (lf 1261056277933637640) (lf 8264952088618760306734) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 100344237589254090412032012) (lf 1153029266142167052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175194343) (lf 1135014319085289502)) (node (node (lf 31338833158153) (lf 12214501430) (lf 31338833158153) (lf 31338833158153)) (node (lf 65426780905495) (lf 7674584207470803320854) (lf 65426780905495) (lf 65426780905495)) (lf 1040507) (lf 1080973869248479299))) (node (node (node (lf 10000375941) (lf 112160655638556) (lf 10000375941) (lf 10000375941)) (node (lf 4362543159) (lf 630578719320277000) (lf 4362543159) (lf 4362543159)) (node (lf 12986944728738600517712) (lf 9002983986652628320312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375433)) (node (node (lf 106505) (lf 7896107275837910876200) (lf 106505) (lf 106505)) (node (lf 12027736542807803314182) (lf 7969930263337716285448) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 1153052362329145452) (lf 16577798375) (lf 16577798375)) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 1080959575597416494) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16040845521) (lf 675618014128947214) (lf 16040845521) (lf 16040845521)) (lf 7584161873) (lf 11544059948)) (node (node (lf 1044936279962468516) (lf 8265105220901695832128) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1777753) (lf 1153049058022850582) (lf 1777753) (lf 1777753)) (lf 140754603065566) (lf 117653516222531))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (node (lf 1581237) (lf 6789068426640514777096) (lf 1581237) (lf 1581237)) (node (lf 942181) (lf 1153035866970128452) (lf 942181) (lf 942181)) (lf 3424597)) (node (node (lf 85771907383428) (lf 8855247897879028072492) (lf 85771907383428) (lf 85771907383428)) (node (lf 44535120437257) (lf 1153052355618258952) (lf 44535120437257) (lf 44535120437257)) (lf 1080992019110461608) (lf 878301993364799516)) (node (node (lf 1368227) (lf 864790090139303988) (lf 1368227) (lf 1368227)) (node (lf 7583965257) (lf 7969930266636251168782) (lf 7583965257) (lf 7583965257)) (lf 16443662547) (lf 1144009971319988270)) (node (node (lf 7449468943) (lf 123158724870216) (lf 7449468943) (lf 7449468943)) (node (lf 778323) (lf 1062939679261245476) (lf 778323) (lf 778323)) (lf 3350935) (lf 1135024762163740739))) (node (node (node (lf 109962438189188) (lf 9371729702649489375262) (lf 109962438189188) (lf 109962438189188)) (node (lf 8523341879) (lf 7969732104954111623176) (lf 8523341879) (lf 8523341879)) (node (lf 1597603) (lf 140751447654470) (lf 1597603) (lf 1597603)) (lf 3539297)) (node (node (lf 819742003734659206) (lf 1080958476085788716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 972891882211803272) (lf 1153003977374351372) (lf 972891882211803272) (lf 972891882211803272)) (lf 132507057873069) (lf 1135014318951071772)) (node (node (lf 8486322021408760414342) (lf 12080283700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438002440724053245970) (lf 7674674278363839266836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 69826975162423) (lf 1135007169977540662)) (node (node (lf 7583834157) (lf 9372081008709192351820) (lf 7583834157) (lf 7583834157)) (node (lf 6241820749) (lf 1153055656032239652) (lf 6241820749) (lf 6241820749)) (lf 3359007) (lf 17047249022))))))
set_option maxRecDepth 524288 in
private def p20264 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36b614d82b89b3701fc17d8be502322de46bec03900e933c625d8059052a36b430c46119afa05da2bbc3f107de0eca29ac03700e908b601b80768457366c5f5421785ee36aa012cbe717b202e405f8b47160600945f2811b022e04445e88b79173e00fc09881430aee33c4123814e804b36c405f8b0301722d1c03580250c222f441168bef04562f342608535173e04245bc828b042e0952116c483045936c605f8b0301722d1c6d88be50236045c0888bd116f22e7c01f8131028615dc126814e9b6302fc58180b9168e01ac01284830c222f440d98bcd04562fbc116cdb117ae124c5f6855d0aea2de40848b9f02860ebc11681029b2f12dc6a04d9586160d326a0c15b1a81360e27484f89adf04c404c402580d60092072c131029d00965ec80e5004a2f322cdc295044a35946d084b79afa18ea012c02504562fba153c21d0b363682115c15b096e013c05c8b47045618ec33a86171b4205cc10e822503b233ec5cf40e5817e2c0c260861117a214d45cf810916f200fc098821701c908ae25b8d3c804b2f641158bcd004a0a9a115c4bf02be08ac05c8b471ade043c5cf822f075e050c08142a797ca02e405f8b47054e2c0a6b5c42f07e5009605f802516062f44308c10f022a2e7c6c88b78854f12ec026815b054e07640b9859b9b2e1862153c59b02863652012c0bf160602e45a384bb009a056c25f80251b622f5c6d982a702e607646b542a7817e2c0c14a86150c321ab431086310c7a0a9c15482c106260e5c6b386111b0535ae14a804d19f62e7c69f81090c6e2de4356803f0c6235aa6d9c295009a08741168da1173e185435686311ad6042401f8b789b630a6c24e82f300860ae26c0cd8117a1359e01f80b91ace2d1a6d7c4590bb936b6310863d05820e5c1eb46a38d561a8a6d5c49d09c115d610c85749b3f12746cf4da599e2050c6d24d4189723502115cbd1036605fe115817e9b530e5c10e81049b3f0a6c6cf4da7893a0ae26d2c1db168d368e2fa86009b3f01146cf4da182b612ec0ba4029898214d2012c02500522f5c14d849d1b3f0bcc15c4d9d82862d1a6cdc54717e1366610e83970b31365e310863d1a7d36560888b9e9b27046c5e84d91826200fc68f4d8f852a12dc1cc82c09b1b12141ea4d8b97e2362622c83d89b0f045c5bc4d8581da0b026c1cbed071e2de26c0c10f173d35fe00380131aed35f633a8616890b11645f843ad890a13421d5c3ad07560fca6bdc4d11af334a43434d778262037a6bac1dd02e535ce2d4850f08ee15c26b8c29309260e241544d6f82362f921ddc5b917e10ee61dc83ed077535b61c582a89ad700a41538313021202e405f8b79168e359c5814d69807e359e0988d429acb12dc1cf82c09ac7017403d4d61806e165a6afc105001601da6aec00b000e03fa34bc007020117be34b85ee9ab706ec6acc2fb00fd041e21783b28207041c00981029aaf09144b14d5586160d222bbc0c901b915ce2bb846b0ae5354e1a78347010602c26a8c4ad09a1353e117822d037d353604080969a970324080416382b200b40e881628d8713b4289459b810202c22cbc081013511ce2cb84730b35060626381808c3b0a6c20582ba844f089c36186a90c39352626185b90b29351e14d846b0575351614d84a70575350e04080989a8308840ba4d3f897634f614a82be9a770a5402c82c09a73013402c8ab88c1f183c350c6970d4134de02280de9a6b10a41a44d3382e618ac34346578cea195a329cd290ca50e461c886b50cbf1aa432f4d318a5602c41a44d2f85360bd4696c03d05711ac625e84de8bc31ac42f08679088134ae14982a69a531aac31a4d2782b2058a692c05d00ed157e2dd83f30abe15c2691c55f07e5348624482e109a1347e06480de813f10e42df409d813a002404f4d1d8862163c2de4d1b824a09f4074813e9a3313dc2d243dd8cf619f4314432588563462190c32107ba0c9268cc5cd0b7d0e961d28d178bc6180a1c6c12308820e3409640e181c2002c072407f80fe001c03e4d1580ba01f2689c0450569344622185b71a1f17ec33b45f18d5217c2686c49d056514d60af8229036605fa254c5350952134a685c155081e053a683c1431a0e02c2684c04501c5341e00c81009a0b09ac137816c888f111c41f808f101d340e06481049a030a6c0ae8047004533fe250832d05751a4e355869299fb129c02382b699f7050c07f80190161182e356860a8c2315742cc45df8bbe1842676c40b06160d9c19a45ff99da17fa67cc51503d117ae2ff85eb0cee110a67bc181098a131c2e04cf5898e05fa679c15f030133c606480fe99df14ac6754ced8d7e19da675c0af03d133a6332844299cf10d429585be99cb102c1b883348d231a9c3484ce38d5a18c2330c6bf0cc133862fa86788ccb332433c45e38bc6199266fc4110675186e30d86a90bed337631886ad0d11336e30d86a90d691396234859489c7138c23484e48d3b179c35c45e58bca1a72666c59d19993366667828899af18942fac6b30be9335614e829f07e5334e20484f30b49334609184090259333e6648624999b10242d14ccb8c1218ae35586128bd317a43154cc98d661ac2663c623198b1afc2ff46bd8d8a181633e86048bf71afc35e45e78bce17ea223c08b011a23e2222c12307fa04b21edc44707b61112661c30f068d) (ReplayFast.packedGroup 6 0x6060bf80250322013c5ec818105962f5c01e829b058a0a9c256829507ae0e5c15c84a117d214ec26686870d5618d41614181854e05fc0128bd9095a0a540c8818082eb056c25682951aa21a1c35586130c6a36140ba417f804a2f640278bcd00be05fc1628225859609745eb417f809e2f3402f817f16f200e411281b100e908965bc8bd917a208945f28113173e0324117863b0cea1a2c0648025095a069469082171aa2134c1d68bd717da120c2978be917e235cc1338d08844b0a9c5e880250c3e2f620bfc04f179a017c0128bd9095a12140d8817f0c6e18ec35686750c621a2c1468be50a6a2c0c015822517ae12fe01e8074851b009415384cb17e214bc012853b17d20a342d58dae82ff013c0bf8bef0362017c0128bd9095a0a541608d65072e2e7c11484be890b2f4408c8be5054e00940d28485004a2f6425682951aa21a1c355863505820e5c1ea417f80be06c40bf463d82b60a54309863502ea36a4160422f809e017c01282d5095a0a541608d8f072e2fbc11781048c4300e4692461f895a0a540d28180854f013c012848309120a9a30cc19102b612a40ee8d328aeb0c2c19c455d80b601da2acc03d05ea358a264c4ed19850a96309863502ea05cc160821d03b60e5c15244c78522094a25fc04f020a002c03a43ef8066348466e8224865f057c1178cf486530fc41de42bf886e0aa6185834682ff057c0bf42a59b3a040a115c6b30cb9089614984891ad9086614982a8834f056c0ba4181844a35420bbc06502be08bc0c040ff895a34f2027ca7d01fe05dc1cb8bd9004a0bb40d38295095a013c160863b0cea046c08881170d162f445cf8b790192085c5f68219017e2c0c01f813101b902a6054802282ef009453e80ff077e132418281770456070401281a705da22fc1e188bc8457361c0888b9f00ca08a4681417794fa364c07f413582b635d207fcbe514fa2f64027802505b212b414a8177034e03fc5e6813517a236341cb82c10c7619d430b8d811b41089634386ab0c6a0afa0f0c55d094a15d209ac0ff179a29f45ec804f004a0b642568295034e043c5cf8d8d075e0e5c5f78d97058103fe53e81e117a203fc09a8b9e81ff009453e8d8d0992042407f4217890e35420bfc4c702fd078653e80250992078408a80ff96f2362c07f830083c32f640128a7d05b205dc0d384c911820c040878b9f00ca04545bc80451a3e352c0a483d482ef009426481c502ee2e7c53e8135817202fc5a38b03028604d4145814e82ef29f40848b79004a13240e08d8b0602363407fc0450536057c05c80bf168e2c0c03180811ace008c1978329019635aa024c52b0b8100a620e8d10804b03fc0248bd9052a2f9c1f78a7d00ba017c02d8b9f179a2d1c0ad84bb004a12f425f8beb17de07841cf822502ed00960128be707de29f401481bb17b2085c5eb82c91ab62f92014cbd901fe0fbc53e805f179a12ec02e8b9f00920a545f38bd1031a00a430c86210c7a15645f2822b097e0a922acc0ff00ba044c5cf422b81fe0fbc53e805d173e2f445f3822b17ae367c6da44e7824e0eee143814e845703fc1f78a7d00be2f3402e8b9f17a22f6425d8049052a063401486190c4218f415280ff00922f641f78a7d00ba2e7c02f8bcd031a00a430c86210d3618f402d8b4703b612ec5f3822b09322fa42738beb077611ac14a861f0b25139e27485330a3508ae07f83ef14fa01245ec805d173e017c5e6818d00521864310869b0c2a1ab4340805b168e076c25d815b002a005c14a8025058a2f9c26e822b0ab215745f6849308ce2fc42a3854b1aed08ae297848109ce146c11543ef81fe001c00b8bd9004a0b145f382cd1b4e2f5a1a7c6ad0d1d05de6cd817686970d2c1f7834e8d2b1a9c34a40ff97b203fc6c84d9b8c32188431e82c29b2300941628be505922f5c16b825d14f935c601c807a9adf1864310869a99e3050c080461f872e0b0a152cbef073e0b0a12ec03d00ed094621a8cd481ff00941628d8a81671afc30f825c804b00945f38bd9016603fc02f8bcd00b62d1c0ed804900ba2e7c25d815b03760a54003801119e22f941cd82c10c6e18ec35686750c62185c0bb821d044a09445f784bf042e2f5c0868b7904322fb46b88389092600bc1528b03062635ba678c05f179a016c5a381db009212ec0ad81bb05f633c40bb8d81843a094c1488bf0854f34bc5eb40ff804a29f407f8061054d35de5f584e917d103fe5cf8a7d02122de40038013017e03fa69fc42908b90a9e05c8b4681670a9c0594611830601fa153c05b168e01745cf8bd1000e004c0858b79016a03fe6bb8b02816729f45e88d8100c22d1c08a8b7901663644581407d893213b42a185108053087c6d04025804a29f45f38bd900fa06ec03a82a7005203fc5e642a7804a29f45f3807d037601d401c8b791ab62f940868b9e80fb2f645e88d9b17a201f45cf8295030606d45e6815b00b212ec07f807705f6184415382c10c7619d430b8da102e608746d242a7872e2f3402c80c9054e0412308cbd11b662f9207fc4bb00b2056c004800b006e2c0c05a8b47028602c407f8d3f03b20874308863a80fb36dc6d8807c9b6f015c14a8183036a2f3425d821f1b421864310863d05820e6c5f282fb1b6e01da6dcc03900ed36de01c8db582162de26d9c11916f136c617d811317c9)) (q (ReplayFast.packedGroup 6 0x249a020c04103a605b2443c0eb01da221a459c8b303ea22ea6c6c21102c936066718d809b170d946aa4d87806a125c6934d8586ca14320d3c497034d1a1625080430d0936062448d2a99d333a429d41698082128c0e981689af700e406f4d79884a05026bbc4090a7535d666382889ae712ec1614bed884a2fb223bc4770a25185e14d830288e311c428944858c2e12141614d45883e35126b6c27905110246048812e89fb13f428184809ad70a7c1da4d6786da190e05786429acb0ff45f34d6381e603e40114d5f85360a7419944fb8a0213ec24049c7883610744e345078a0e0cea6adc3fd1a4135461fe8d2119c211026a5c3fd1a42351e67084428bff17fc1ed4d45828234f62ff84409a6717ec66282851a0a050428a80a106a134b61b48d949a43022c0974d1998ae2b041668c7695330b1c16f8a98887b10bc1a841eb8a5607aa155c3f9087a0aaa689c507066534460bc82369a1b1724291c5230b7d341e0bc81e68d6b0e0c0674395872a1ad2682c285084a134a042c3110109340e202853a99ff10d42df4cfd8b3e16744f34cfb880a0aaa67bc51509a50e5632f839499eb15cc65c44ff8a0a13fc2404cdd84f616a22afc5690abd336e28b84d299a712846d64215842a157a636c5fb09a52fc62048bef89de14ea21ec6b9098e10f25f6c2850b522fae35e814097d3130c2c94be781a604b210accdb04292f964f083cd14152f6627b885a97af16042d44bd1863e119c2fc44a989521ae25e6c6b708ce0c8a5cfc17903c91a9e24b802c894f126c24e8c6c835f018c353417d80c605f20acc20d02b1011e25380471b5905ae0d7816a826b12d409a4b79826235325a3c45707b129f61078a7c9607126c26e4a7d892a059245fc0430c2522f60288ccb0c8d1afe6958cdd099d00b601681cb1a4d069e019820d02c9015602a821f034d086601a84970432083431985df02c91ace02c84bb026908661c582188d5b016c116463d897a18f225fc03b03ad0b066bc82c082d7127c0b5826702d10cf602d84be866f0cdc1f5833c8d5714242a846a98c6e0c2c1f383468d4f078c34fc4c519e505f60f1817c8d370e14067468f88820aec33c468586620892341c13104351a0636084d28cfb0fb41f8834c8cf7077c28d467588760552339c3c5142d19c621d81528cdf12f424c854309bd19b618583328cd710ec0a845ad881a16b232ec5fd1a7d196609381568ca3158410b464f88160cca325c14b135d192621b81448c8f076c0b94645807a12740d246438a4a0d2a31ec54709b918ee0da805f00f118de18583348c6b12842ba463188720512257c05103b612bc0b9462d8912133a25bc4b70565187e25081a48c330fb41f883488c2712746d6417d898a05f22fec3e70bf9181e2148d548bfb0fac1a4438d87fa0e322dbc00b1a8d16d60238d448b67018467d45b180c2341a2d3c15f19ed166e02c859a8557167468c412d824604b209dc12502750506092814082c316742d3415982b205820b2c15902c904be091812e8253048c094412b824604aa0b7c293055504fe092813e827b049409e415b82b605ba160c295058105ce0ad817282e3056c0b845ab8b3e16ca2d4c59f0b6916962cf85b08b471674669455f8b3a168a161c295058514ee2ce85a489a7167c2db44d18c5a181a265c62d0bf90af633e82bc898f19f433d44a98cfa194215ac6750569121633a863a88cf1a7c32743ef8d3e19121f2c6a90c850aee35982ba875b1acc32543098d7e0c2215cc6ab05710ade35582b6870f1a14233437f8d06119a197c67307c90cb633783e4861319ac1f242bd8ce20f9215dc66d07c90ae632c837e856f191c18442b58c920c22159c0591b41058e2488162854f0a6c68942a582ba341212ec29b19fd08be14d8d0c82fb057c0be416d82ba05b20b5c15d02d505a60ae816884530a6c15a422585360aea10bc29f070d069614d82b683030a6c15940c980ca0cba024c4350091013e14d8cfc804b2f640648059179a06040278183004a06945f88bd10452131a027c217058a2f6414a8025095a013c1cb82bd0c7619d4345842f019201645e6815f00a62d1c14684d3075a12a42418487091214bc5f48beb17da2f5c5f885a9098a0d0c276829b0a1a12041968d22809f2f640648053168e013c0c0805d044a050c1178074844b2f640648059179a014c5a3804f030201740a18d0702f2040a10bc217072e2f64027818100ba009412e8be5054e0894146c4ad052a35ec15e425d872e013c5ec8025095a0a5416a82bd0c7619d43458d511a42120c5eb829b1a59085e0278181042e3452117c00b0201085e0c08bd9019201645e6804f00ba357c0bc804f03022f640648053168e017468341e18a4a15420c0c0c9173e015c5ec417f8032025a0bac4ed0a1903260128bd903022f9416a817f095a064430c8beb01922de41f7811917ae2f440ba86ab0d0e134426983ad042e2fc4241852f17d22fb42d4829109da14342eb832d064e157a0bac18117ca05fc012819102ea2e7c5ec82d502b612b414a82a48193013c0bf8025032205d45cf805d17b212b40c08be505aa18645f58039019218f4355868709a2134c1d6821717e2120c2978be917da16a4276850f04ce038a0bac02517b206045f282d502fe043408981750b362de45e8848709122fbc5f681e117ad) (q (ReplayFast.packedGroup 6 0x26dc4778091106506a60b38512834331d464d82d9157d06062508180833f107c69e813e832b00ec03c4193832606540cf818b034606820cac193035206540d0419f94f2065c5e44193832621b40c3819f034121b66018189153d064e5e98bcf03262a02434c86910d9276e1e583cf13b539d613485cb137310ec0ab492b87f60fe444948cf83de24aa0f8ce6503e122c61fd83f9137122b6263844290f702e405e8abe90db21b40f7887a83e322c40f881ef115922c646781fb1161379628483691bc90fae1f5834690cf0f2c44b486590ce07d4101886490cf21ec0f8886690d307f40fa88689ce726f41e489ae9ce30f2c4de4e6f85023512736c521086a016c0118dd306da01da733ce67125a07c445d4e6b898e0f6a734c3c507962812733c203116539960fa8e6383fa234a730c3c51385397e0f7892c91e307bc4784e5d925a396e0f788ee8b3311f423a85989c8717d46648d9d1aee021c7214b15987a2c540608aa09beb016c6fa807682db128c0b64e59806e350a72bc019002602c22b0ccd50ac20fca72ac34105f937b60c58ac08d570a0c355484581a621120e4cded0391394e07d8db69ca30e041f94e4f9c5a08b20e4c1c91391393623484a30389392e004801901c5072613181c89c930d042ba4e47861a0fca722c3d5075e38d2721c4ef03ad390601f80dc9bd30a146f44e2184f6388271ec3850ac5292671e80c3018a292271fcb6301722b2271ecb2d017e2b2271dc0190016026210ac5690802035c10a4213847a084a717ce2f0d3a157a71cc24119ae2f9a71bc15d02be06fa71ac3410c9107260e481569c470db471141c984c20722113c0ed044d141e14d829d1c56141a711c4db0aad07260ab82650391186e30d81288b87170c6cf494f82f2253c30286c51a0a14540f3494f9af202845cf41c982a2253c51140b384fe07240594d119c463442113c27f0b02089c5eb4ddb8b96367a4a7c94f1bb2376a422c0d7108938ce24f81d69c6310245f34e2f8806036606c812c8adf249c34e8d028ad7002c009807488bf15bc22f856a9c5b0044003809a9c57007400780969c531094142813e9af30a146bc4deb8a4a0db41a544a99bd6277a190c321095233ea6f4c289198e37a2696c5251a59389e1b28433015e35526fdc439015e14ac6fd4e25893e126c10d4de3885e378a6cac4f71b29388e0a18b9e9c43372c2694beb84d2387a07bcd05050a10945f540f181ee03c40114e1f84be055a70ec5f51a41386e1c183f29c3310bc6fd494f929e243270bc579077907160df81c500be33ca70ac3690aad384e06580de9c231b143028da89c1f0a1c0ab404380863532667cccf1999253e0f7894e9513179c36241a1951229dc0d08a909c1b172c67f4e0b8be60a0c66286aa9c1310e466a4cd799ae0a221d2c423074937c629a80371be136ee2018dba9c0f003c01080de8b0f10d42df85bd0a4e161a702c08d0255380e28a8d048b1b16343014e018a120da42a94ddd850a10946ee8d04952b0b2c55746bd850a1af20c8ca9503222b5a6cbc4091b2d29ae0868a6a9bff05dc3244dfd8a9e151c1a54dfb86160d426fcc42f068d019621780649bef016c03a8df5801202c26f7c2811bdd37ce6208bbd021e2b4a35ec1e503ce028428a86bd1af137c600880988d3f017c34f4def8a2e1aac35ec6bd1a0916ae2bc85150b5537b61038a209bd70f345044de9884a346a6f3c405063214ea6f2c095082615d26f1c619076909d613a823f0511018e21c80629bc3163c2e04dd98a4a33aa6e7c5151bc101966ec83b480c7018c0328dce99ff148467f4de1814234b26efc521068d372e6e586c69bbb1af409f4dd7886e14940578d2c844709ec1114dc986363092355c4251bad088e35786bb0446372a03cc05b00f105de0558176815b0a040a040a9815a02a22d3c4090b4e04b2318c0a5050237222d3c69d19990dce1b986aa835f085c1f94177814e008a031c1770b4e018c3184065835e169c03281449bb728844868dc310ad36562048d951b8916362f8811e8b0f16342c34dd987e20d1a6ebc0a50281375623584690b311836348860c9ba70a741a34dd19aea346a2b0c5610901373e21c85c08b0f161c2404dcd86ca0cda6e5c5e90511372621181409b8f17d44934d0389e2340a6e2c4091a41370e2d184090d3a34826e0c51d0a3e12026c6c36d0aa900a62cf802899b70a0c66d4635861618d224ac4951b19141e208850682b300c40ac4cf180c233c2323c0510c8d0ae614c82b8856b0a5c15a42b7852e0ada6dfc4251b7d2f5e13f8bd6869b10a41a64daf885236ba6cdc40b1b35129e24c84a68abf10042af44af832212ba6dbc4371b6d010625180408c8b0bdc32243b7850a33142fd84251b7e04fc2bc80e7076d024620380909b7f0a142d44dbd880236ee06a812c97af10845eb434d86160d9c1a6437588160dd422e4223884a33142fd813f044616a2493c407124d36de05781449b6b107422046358c6a0cd26d9c41b07fa11026d8c0fb0c9136be205836708b90e961d2813e9b53108c075813e9b4f0f141ed4da58882343c2d44da1887216f26cfc521013d3676204812e96830e645a04d9b86160d9c19c4d97825e365626586bb0a75364e1b7845c9b2317ac0a04d8f86d215d2493c08d025d074e0e981f503f226b20e9c935040e) (ReplayFast.packedGroup 6 0xb442708aa880df0f240f982c508ea11b414d871100de19e435b83db05be0b4c17584e1189d1ade1718ebc80df07cc14d85f519921adc6ce8d77010e13bc19b806f0e511c460f9806f0e551ade0f982c508ea11b414d8de70a82312c16c86a989c2346234ec69d19a10f261e487cc88ff0a344934449802e003c03b43c986a607cc22483c907b6115633c85f51b79105e1408b7e83e7105c0f98ed8889338bc3b641f383e60dde224845119a907ce3d2871103e611fc093800f003a026435b87dd1d821ec4354808d06ee115459647dd88a6115465146b788523352354c56f0f8d179600b800f05360ddc17f8ecd05f9105e0f9847f082e0f6c76087cc882f105c3db87a5053619e42fa8cc91b3a35dc04384ef1b99105e0f984170cf215062fa8cc91b3a0c6c6bb441788fe1e9420483db08860efc20c841f083610742a084170a9b0a741b68dde8a833a143f144178ade1fb2146c08d17a107ce23f8e6d08123b6420b81f31b3a17d433c83db08860efc20c841f08360a7438d87dd0692050c6b541f388fe0a6c20b8c4b18be39b476c85a1010e153404687b7066e1aa43e684ef0a2a15142b38d770baa1fb435b852b19d217943ac841b03e60a342a0454d853611fc20b85a108da11f42b88c5c882f105c23f8e6d1db21e942048d9d0bf217d4233867908860f8418f83650f6d105e0438ed70a9a023420b454d8f4a168423c846d0a9a361220bc7a506ca11fc7368edf024e168420b4edf853a0a6c19d87b69db7249c3d84ed78f4a0d94093800f0536007404c87b7011a2c7a736ce6d1d7f114c75f4e6d85363b5462f4d5f88b2317a388c3711abd11fe3d2871106ae11fc76d87c288ff11fc1ab8e6d077e10243ee837d1da336ec06a8ec78bee197c1c94e6d87a23b621abc47f077e102473683131bce19e4220841d06ae1ffa736ced106a60a6c2fa8cc91cd91c463d2847f06a6102414d8ec91d8e3b5c3e187110cf217d46648d9d1aee021c27783370f611c461df83530882107c20e87110faa1ec415f852106c21f1a76bc3531abe1ec2763cec90f4a3b1c768c6791da211fc1df835308121f9c3db8441083e107438d87ff057e148476b4ed186a6357c3db447f9da211fa76ec27b05113b460078127003a0d4c6af80990f6e0a6c7684edb801e049c00e83531abe026414d87b11da302347648b1f089a3b4223fc47f1db31db471787c29abf102c6af476d97d61db2768c29b1da22c7a76ac44d1da3115466a447f86a60a6c23f8ed10cf217d46648de71cdb36746bb808709de0cdc6de87b088ff0d4c14d82ff0832107c20e8ed51dae3a141a9847f0042003c14e801d1cda0d22742cd6b1d0a03ec3914ed786c21fb276ac41d083610641a9829d0fc60d1c29083610fb13b4e1e287dc86af0d4c14e87b706ae10d46ef87ec9da310242208ecf87961f326f3c5f51992379c6ce4ecd89b601d2765c3590e193b2618b83151b2d1a7634e8d769d8f17d46648cd1071e3332762c42b19a91d363a681f90f41357e14e829b1abe0cd4761c4ef010e365a760c3890716169a75fc44b19a93af614d82e905ae312a45ac38f02dd088627681e882e308840ee8170900f035c0698806900b22d406a88048917122c2674ebb89e63ae61fd853a833307340cc8d2699b333646bb45318a62360a75bc5310632073c6c14eb589e213cc47c405380a603fa69dc6930a3533c61d78cf0896f12dc69d4eb39a5203fa758c23f13993abe488895303da2732756c4bb030a191c6658d869d5707346934b05839a2c12753c35709e233a2262c4bd098a070228bc51700512dfe1b080a516fd35be2798ce896ff107c1fd8d90831b3a9c0c68abc8cf72dfc63f8c5305b632220efc20d041e2e720c6cc5305c632220b9c1df031a12d40b98d6f0cf53aa60898a749d4f3a9c56982cd18cd3a9e16482d715592dfe5bf8c67058e328a5bfc2cf16fd34ee25d8d3a96ff317c1648c7e84fb00d41c4820f04fa29f2108c21116fd372e6e58cdc93d710744568cdc91ff23fc27b89ea87db0fb422e445f88be3302307c0251956083c61e445f996a0e24637427d8c1e117a074c0e904fa067a6d1ccd11b4604fa113c209044d343e6828d0f07b50e562af8569072938161418da49a23092c6884495880e3812018c0310929009e01380249a6710946994ce987f633a2752cea50ec239bc3914ea59d260a14751c2830e0d3a4e20e8e9308813a8655382dd15953a7e66b812e9d3b02947374e9b84f236a2056c0a501593a664938812948302e405a80bd14813a5e21783b4946f03140618a36876700440038096819303241d94c158346062460a487b90f63a5c0628a529d2f21ec5af4e9587f20fdc4f64e7f954e39fc56548ad915a1b12749cc6d0ced23ce0f788f291ab07d40fe88d49d230c441a44e8f8036025a746c0190016026a745c27b00513a261728c549d0f0da415f4e85853e11f423a8595076539f673e8c61059a3202741cabf176604245c74e819cfa2a9c73fc2cb156139f616c82e5189939ee2518512965307340e58b289cf3043c5d94e7787fa0fe41fb883a9b930fe41fb87b087d710ec5f543e787ce0faa6d2c41d1b4934f6208833288ef11ac23b4c0388260cca5e9c41f0bd604f2238c46908e12f3e004800701612f26250855090970fec1fe83f7109529e66e48c3890db)))) (q (q (ReplayFast.packedGroup 6 0x15043dc841d0886371c33c40178f9a22d439a8017116a008400785c701be14ac06c86f5020b07e436c40d980de1f9c1e580d5172d005e45a806f0fce1aa421b83530a2a0cfc00b86cb0e461c0c20f84430cee19e42fa80d91ab6099c3a6401788ea11e429688b5086e0d4c03787e70a2a003c00e8e351a3e0de404c80170f7a1c0c0468a6e802f01bc3f386a908ea11b40108017001e107422186770bf616942bc8419020a344403a84df0c2d1b2e03787e706a61b2a2a0c541100522d621b833f026f04dc66a474d853a1d2469987048b37081c3f645998b7610542ee443795322a5402a829b086e0bfc3a6443780de1f9c14f8a99053a10dc1a481431d2e3b4c00b800f053601dc03a82fd030606d40dd859902ae1c4420a88b50bba328a2ccca99053a10dc1a4814308ea11e454a852d00de1f9c02a81470b3216e42e3859b0ef205c603d81708b37328463a8c130b362eca54cc06f15322bb61318150812b0a7414d8413012a0cd254cc06f02a92a5614e8437015e0d222ccc29d053e1e9421a8da10692050c74b82310b3129be1e580d515e528fe2858d3c947b11e4236829d053638ac19a83370e1b104428746cb8d5210740148443050a19e43658dc70e1922d603787e70f870d843e147e3822a2dd23eece9b198e35b23e8c3f519a91f0e1ac87b28f6f0d4c3d247b180f61bd23d2c435002e0a7400e8d31068d1e861b0835d0f411de61b086f48edb0b645524549853a0a6c2a4854318051da614381528ec70f14075819e8c4f10d4388454d887610d42a686270f490f761ee82888ea339d467f450784de141a39dc28713711cd637d807b0ff51ade35b86ca8e570fec1fc87b88e5333846b247118826335235bc07b0e3d1aa61fe83f90dd1056620881588c4f0f6402a4121824217c431382888cf70904144416195de2bb410781cd02c118360358a5d030a296a2f3c2c507b1105620a8cd48bcb31bc1c781331735153e3a881f50f0d124667083da871303543d841df80f603543e8416386b2110a037c06f0bca058a0acc29d0536344a037c1df053a0a7c03781df02c60e2421481590a8e11720efc0550921058e214838908f211b400b800f08fa0a6c00e816306d60bfc76a8daf08ba1034207850d013201d470381bb037215c40eb81df0fe208043a341df8436077a2a0c07b0e05058e0b183888a63103421585c508b9125e2078ec487130a6c1c4849386d60bf2248c40d081e117e3d4807b0dcd077e224829b08be2fec62181df0ed1123e38b80a50ea9114e39180a50ec1112e3f684f10f6d112622487b309ee1cea224c4f109e61cd21e4c42707690e2602a87a4869f1b8c03d8794836f12447554199839a361a0c6c1cd1d59015600782c5002e01dc02a416b83962cc202ac055053606640db818d02d507ce73586b882d70a6c0cc816b036d03663bc80d90e0506362a7818c836f39f416b82ed05c6313a0ccc055036e07cc2a78199069d07ce14d818c83330a6c0f982c905aa2aa202ac05503310d3e14d8e7e836f0b1423a829b036e0d3c7408b0315950d3e0db8475058a0d3c16482e116062aca0dbc1b705363a040b58aca836f0d3c1648ab9069e0e240db83c888330a7c08343c9879e1f0a1a7c46d08ea0b1414d8aa715460b5426e8aa883e72a8c1708ab2836f06dc75f8054836f3afc0ccc29b03322a9c55882c7157d066614d819905a60b7c6264199853631541668c7482e73aec36a417186c21fc20acc4291ba501ee0f9802b06ee0a7414d829f1daa19ec229806f88960fca015c3c900de00ac03d81f302b20d7476c415980aa0a6c1df867b18960b8463b81bb037206d46178025181600d424b815918f6077425a81710a5e152c63c84e9033234ec30441718536312c1708c7702d70b140b1c47508da13720acc29b18960b8463b83bf0cf60b14236863c80f707cc02a829b077e19ec0c182c508da0b3c16482d518ae06ec0dc81b5184a0094604805900f618f462d407b824e168423c846d053604d430a860b00f635dc62c86b90a96179c2878cd1038e056203dc1350c2a182c1a7800f0536007424881cd0a6613a40b184f9162e0c4c04c40558d6e0a6c388402b80de060c0f982c5024e11d4236841900560b7c76482c705ba112403d8abd1566137431e852f0a962adc55a848f00aa29ec01a81cd1a4e18346c14055891e13a416f82dd058e2acc0c18021001e05ac0db8a8b153212d40b98a4f09261a34315805502e229bc6788aba8927003c00e8eb70a6228fc0e3809682e701440b94449883207cc01582c705be0b1400b800f00ee2ac2015c419079201bc01587e685cb0b9454a402b83060a6c1ed86790bea33242a08cd11b3a33346bb802b010e124c2778337116a18cc2ef8163004a38c43b181671b8a1cd220cc3c903e60b1414d841908922a943f383db0cf217d405f8d9c88330a6c20c81f300f60314551441983e60b1414d82d308321124556441983e60b4416982c5053610642248aa8883307cc1e482d3058a1024236863d00f61aa40438d9d0bea19e43f384410832374a354c29b018628f203dc2c5089101be0f982c5002e003c03d83c903e601bc35447118e222a8c1678aa48e230b6c1648aae8d530b1423a846d05361c445528aaf05961aa2388c2c508ea11b438882c705ba13845594711858a11d4236829b1546) (ReplayFast.packedGroup 6 0x2c34b4017802e054459383151631054618c831b18a9005e64e8b31062e318a007c0171d9e05443c8800f0ffe15342cd400f82e21bec00782710ff5003e00783fb1b6a19fc0fa82030bd21d6439682751a0e1df20b8c43b02a219620b4c2851b520f142ff4163883a336a0acc361026f0a0c28b4133883a058a096c2470469041621783bc81d30a146d440df9c3a19e203dc5e10a7501be16882eb15450086200837d01ae0e5200ec19b030a0674548400f801e005e3f3837700dd003e0078017003a0fe40968782803b0084007c00f01be107400b8515003a01ec13881470e56041203dc01d001e037c20e80170a2a1aa4014844304ca0a0c33b85fb083a03a43ae814700f61b62010c00f01be10740108442825b003c06f80170a2a37247454105915a03a66828ea309a5003e00b800f06b214943a780e903ea1e0a074c359002e037c00785250e9e145420e828309a61b1430286ab1d96051c1ac80170dd201ec13283590f71037e007854d0ffd036662f8c7f059a2b22010c00f0a2a19dc2fd8020812b0734585405584fe00a2015c4911ac90076292800e802f005c189800f0a5e0a7414d80550a92104c0158c03066a151462f8c7f194a03642568489003a00940b481830c5a1afc34380011d6501560078507002e003c2a68541083a1bec1fe84430cf217d40ef812c80570da4007401d891200d40ce86be802f003c14e829b06a6056400b8c030e69005e00b800f0a8613bc1a981590a9a145414d801d10060fec1ae87ad05fa14941df84531d490076007801d0d8a1814015871f0d5614943ae402b803a1b046648eb8803b107400785151a0a134c14185250e0d005e1a9800f02b213bc2848017003a051c0158eb90e8e07f43ca402b86a6003c0ac84ef0a12005c00e81470a9a1abc2fd802b0e921e640f68dd70ec100ae0078515083a0086269827b050614943a5401d801e153428a87030dfe10741fd85250a761b64357828318d9005e00785430a120d4c0ac843b0056003c2a688030e8e10741a9829b06ba1ea417e83bf1aa1003e010800f003a005c2088e090f6d005e04a87e7001e05c400e80950fce003c01080550872005a02ac0210f6e003a00ec0950fce1f0c00740178e221de2007c021002e0154074815101be005c1df87e702661d0c1ed8679199205cc09b85f5001e0a7414d801d020a0cfc208829e820b0a7414d86e306660ff4082812e826f0d3c09b81ff0e8d04ce0a88021067603a406f862704e204cc128827108da11f414d8571198217943e3878703fe1ce20b9c7b100f605ca19dc15101be008400b83bf0b76335422787e70b32177420883db0cf217d41998345067602441c48444868b1b5439c80d508890cfe1ed86790bea0cec04881ff0f650cee0ff86f486671b8c39980910f050a7e04b833a81d3008406f847908da144400b80e9092e1c4421883d481d3037c23c846d0a22005c14f80e90fcd0a7e01080df053e38240a88670853f11e4236870d0a21054613182650e6904de37a807b0fe104ce22487f10e8e13d43dc40e988ae28f206fc0df0266051c00b802101be125c21a87e7082a1f44295829f01d216e41ea83bd01ce04dc3ae871f014a2f4a074c4970fce1f4420a83bf07aa347409b878101d21c7a09bc7ed0eb2105c38d41338042037c24b8599026605540108497002e39146d0413380421e9401080df092e166414d8c5f08da11f470482710ae232ac09b81330a9e0e3c5ca41378a560082082c08719bd037e01080df0a56041403d813704de1d7209bc1f901bf025437a802100f61fc4007801d01be1e94704841101321ecc04687c70dea381c06a8af081bf008429584350dea01ec3f8801701be38d41ea8157075e171c2de40df8eaa1f9c37a83fd077e1c5c2478e6e812b008400b805588ae1e942288e088043145423c84750a5a008454a805501be05441998095067e04dc3f3433f8dea1c5c3fa828507fa00a2199c15108ea11e42968021152a037c38b87f5002e0efc28a829d06660d242148d0f0fcd054623c847500420a740a883330692037c21787d90a5a2a5438b87f5050a14547088d0486670154010847908da0a7414d8345147a300c20a850e82a311d423c852d00422a5406f87170fea01540a881e30d79054604a86f5053a0a6c2fe8349066610a428587e70fe20d5c3d040df80aa037c09bc4290816335206fc05508ea11e42968021152a005c1df85150fce04dc06f809504021d2209bc36102a2343c09b4151853a0a6c51e83db0cee17ec6828a3f0d6d04de04a82010e09037e14e829b147a28fc2a04055802e0ddc3f387c300aa11e4236850d00421754653844b0ff5036614d8c5f18fe0b2c652405580aa10a421783d5002d015623a84790a5a008466a840d082a2a540a84021802e115c00b85e7067e00841bc871108be104466a402188f211d419f852d002e145402a83650fce0d4c1df83db0cf2332406c826300421bd43748d030dfd03661df87e707b619e42fa86770bf610540a880d9083a134c2d2827f0af2037c76d86ee81bf0efc3f383db0cf217d46dd86f50dbe344410286ce81b31ef438187d501aa125202ac33f026e055a00bc06f002e22d40ab4017916a10dc02a801701b20d9437340d9802e10dc02a807b01b20d943d440d9802e104421b833f19a9008603d86a906a6)) (q (ReplayFast.packedGroup 6 0x339c3fe44df8b3a0a6414b83090be636f437c447b824a0a6414b832f09a204fa237c425050a050624380a102822fb430285790d8a380c1b580f18aee37e2001c0030ff1036e30185e30b7d000e2378003000b10943fe400388de189c237862d00061be4002812501b60a5c14c84ab0f95036e13c85e10c0218940a0813f1ada044c098845b052a31d405b8b20800b1e5c0928299052e183414280da800711bc2ce812505320a5c0018797050a001415d80db8d8218046df813f1b5215e4073847b0f1100162008784800711bc00185e101b609e42ce812505320a5c18482bb0c4618046b68005027d036e20087ca800b0a540898b88800718b40928465000a000c14c8461052e03c431386530c02180c66286050956178c31186c50f0a09e413a84df0cf6046406d85bf0bda1a8c2c18cdd0fa5189e316814d0df103c62f0810d0216189c148810b0f1e16740928299052e35b43118625061212ac20287d301e21eba316c59d0bc2049414c829708120c2415d85f30c4618046688dbb17ce18b4329810b1ada1e12329ce29027e09e43cb462d8c5a38a412f87768c5b043408582910c4f0a5461846178cc616fa237c5cd08de1e3a306c4ab0f0911be2e485e6815b02b436b852b08dd179e10387ea8a2f0dac21b8ce71a3a0fa428b437188160dc22f2c12505320a5c19784d10996050405b812e8bc30f441df82930532178411587db084616fc33484d11d3617942f3826504e21b84201860781aa0e4a2ffc4230b7e19a426880e88bcf17941e887db077e108c2df866909a23a6c13287848bcb0f442f087db077e108c2df866909a23a6c2f285e70f9e1e14204814d0dd9179e0928299052e12ac2018793029a1bf22f2c4230b7e19a426881250b72096c6d445e187a2178421187da8bc3198c1df87db0b7f0a6414a80eb074516ee73a85dc8267101409945b9852e0a6415d43df86ce181a094c0d319ae04a2199c3cb0abe0ccc35c83df098e00522d2c23d047e258a2cdc989141215a45114187830e350217bc03d05ee184a248cdbd079612422ccc3f90265162e1b38d5488eb2fac4b542a988520d9c15441db86c2352a0adc15b01a6035c41a415b903e03544b4405183b601440ad419583720652006c00d08e915860068560801f003400743bd801a0ef21cac00d07290e260068388815300340544177801a05da1bbc00d06ed0d5e0068356869f00341a74349801a0d221a2c00d0689008e00680228b0f39d46cf4585883e15261b08d6e8a83039c70b453b8aaa13b42ab41c3838600ec0df45178bfa16cc1da432189ee0c82147c28f1ac90b965c081091539024e20980928257100c095422785ba0b920c7c23d044d0136026818e848f0bec123405385a2014a285c4991c990f761ee8440803702346cb400d801a09bc28581270035142e13686f68a0f101c74f44ff883a351a23dc3d1077111be21585be83172a2c0c58ab2851f17d433c846c803700343fb86f704ce006a04bc1fd1231006e00d80970b4d095e12484fe843310ac68642158a76095c10a41bd999e0a220b0cad3177a04245cb415f87f611020aec41d09a503760458128802b0f2c1ea400d802a00343c640978a82152200ac1fd0e7d0036132800d0e8a098c368825f0e6238bc39b400d851e098c00a800d02ba073c04a401f839e007a006c00d1d1d007e0e68b0880371dc42b487c8802b098c12f800d003e057400d8097002a037410c815f0a161b34393872f0e4a367420480d309961aec145816082bf00540af815d051606f210cc01f001a03740af815d03f6145c3064015801a005403a8219051638da10cc26304be141c0dd8183001a006c04b847b08de005400f815d00ee037416284db05f60bdc2878b1b160e2c4c598821915e90d362fa8cc9069915c62148d928a9f082410a454d84f614ee29d855e8a931bac06987648a83035406b86da86f70dec1c9437186e2117229dc6bb0bd219ea28bc73101a61b42285c72501161b32283c6f701161cfa27fc179046513f65208a3714a202fc5724099811e023440940118022001c04c44fb885e362a26fcd75027d1336203808d1d3d12ae2ce840105750f8e20380d502560a8c2fc85f708ce197c18f83e30725125e36086c50bea181409780b51af1123e1ae83da890f378c1a5848181ce14546ee447d878a110223cc41b07a911d62c58585068911b61e28db288bf107c0564453883a0fdc2f0855e889f09ec33d444b885617342de444984f611162048e388873103421bc36b1a7d10661b58530882b335c6dd44118c32041a0c7c18f026903fe16883630ca603fa1eac3f708810cd621280f0855f17cc357834c81270abc0498334869b36746bb808709de366a078c285198a17ec6bc84d3014214541a6400f801e03c21dec00f1b810e560078dfe8713003c2c340a9801e02a20bbc00f02ed0dde00784fe86af003c6b1434f801e13ea1a4c00f09f90d1600784808047003c011433f8956121c266407b87f6107403d433b807e2de2199c401072908a601e8228853f0a7c19988d909e2237a199c4f709e625d214fc97911c613d44c7429d808a184a14dc23f1bd109464f3883912de38bc4ee424780be06d46b841ed80ba08b20efc4091d3d06762ae8d54833711a42c9418584821f72095c0d5025505ce45b8241117505c6403880482a3) (q (ReplayFast.packedGroup 6 0x1a3c03d82591b4a3a4c232846104ea160c35286950a66118423181f50a350cb61328154851b0a343fc429385260a641fb8392851b09c437c412182f60d1206dc6f901b609c43fc40db8ffa0a3409080db0f1e0c760a3871881b70a3418e877301b61f2a18ec2070ea21faa177c5bd0b8214842ee428d80060a3215dc28700060552146cbeb0ed6036c3e041ff85320a5c092841f0d1d048620f812082bf000c0ab4121824a0a5c14c859d07f60aec33c815e81b710041c840058f96001409d40ad81ae09040904005800a0a4c14a80ad14620014056839700060a5406d83d31465036e00280ad07ee108414a80db08820a4c14c82950cee19e4330822b074604241c940db94660bd451740ad87ee10842cf8299052e1a3a002c00500060a4c14c80ad0de60fdc23c867904560e4c06b8e1f0db902b613880ad0e32051c200839105260a6406d8393045619e423c80030ed6000c5f540db8276106c06d83d48277000c3f240db8802167414c8295052e19dc33f8661061217a41d1825902160a243c740ad80060a4c14c82950fd2200438e841b07ee0f5433b86790cc208ac1d083930af2035c6d08775028e16ea002c00305320a5c092842d084603ac2df86690bc6134409f825b065a0fdc37982630f15000e0028003051a0534056847b027607fc37880db0e0104ee056828d02960bbc09d872085df000c201812305de0a4c14c82970b3e0c2432d860682770bbc05680050fc203ac09d42ef815a0014177842508461f82177c0ad051a052c002871308421c82056c28d029a02b209dc0030806048c146846f0b3a099440040038276000c3c2413d8b8a339a001c2ef000a000c14c8295029a02b43f087ab02961c8421180eb078e0e8c333866907de134426f813d0c620d541af80a10ebe1eec3f984291a5902b613280050006052c05687130e1207fc38e83c70812383438a835f07fe137c385834d0c8102b622585790b9a09940028003053202b43ef842b01d60e941408ce70eb502b61928005015a383429587d703f21d4a056c44b0af21734211859d024a0a6414a829701d60e9c33186690576134420480ac85df0c7400280030f7e1e7417785ff02961c3a18ec13b0f0900163e58005077e0c7420c828d04ca1fe218ec6f9029a0a32002c005051b04ec3c74005829a0014001835b063a0eb414683bb0dc90c761ad8005051a0d6c00280030dca145c18e86fd0ba20eee1fa83ba863b0a4c14b8405063a19341f283f509bd0d6e1a98005084e000c1ad847f080e0d543cf85d31c1a11740a5840d06aa1c243d58cfd084a0a142f2447f86aa1b921ffc293052e11fa002c003000a36bc3cd83ff07750eb62e987ea800b17343fe814d0f6a167c2e685d105320a5c0a586f90ff2001409183ac800b001438c451789e2099437e446f85320a5423744ab866a0aba215c7df078e1e9a09dc00302761e8c0a4842b0aed04ee2f3813b0f6a0a1c0a78de503fa1d02215c3cd0f950ffe1e687ae87770a5464443ad855e1024184431f885202bc2c5413b8bce04ec2e484ab08560dbc22e840f1b3e0eea177c3cd078e1efa09dc13b05de0c7a1c8c2930532157c2b48390863f000c1498299052e05242f683ff0a2e17841aa84df0c820eb4115831f0726023c06b86d304ce1b72177c00305de04ec2f6c0030f3a05242f086ec827704ec23dc7cb00060bbe1e687a282771ff413d859f040e04ec3e28715084a0a4c1ff8299052e0494184865b072618fc001879f052a11ec084835505dd04ee255813b00061e741aa829506de31d209dc3ff0ffa167c14c82970e32049421283090d5e15dc13887f90abe33ec09d87728bc30d5414644df85260a5403682ee895712ac00183d6895712ac3fe85e7084e172429181f50ead12ae26f84aa8a2f145c37244ab80061c643d18355051a12aa26fc3bf09be15de2f686f889bf1094092827b0b3e0a6414b826909be0c24311867b0ee5137e1ff840504e21f3a216c4230b7e345c74d43f5879a1bb2001c36b0aee137c001842d0e3a103421b83f50006173c2f0442d885a15dc306840d08ba173c2f383f48c1b137c3fc4577877e15dc2f6c7cb0a2f0a4c14c84031da1137e00184df0a2d1786103871489bf0fd42f0842709be000c38c87fd0f9636ec2fa862503ea09d43ab877b0b1e37846d880fb03c608e22f0c0030a2e1f6c3e583c3083114c674b80651bc60e041c185471caa0ef4158817689bf178421085310aee1f2c091812709bd17863ed83f504f6000c2bb87cb082a08fc0fa877b0eae394c38c45778006145a298c0030812100437681490e1d145e38c84ab82921be2237c5b90cc60e8a20cc40905260a6406a8ec71b790fd63c7814b00061c620ffc14b029a1b22001c36b000607fc1fa840d0bc214c43cb85d1086d0fd600185e108320fd2146c293052e249c203828c87eb07fc00185e1081a10dc2e782070fe5036e21282851b520f0c06d41ff800610342f0836b086e17442e7846f03fe1e2410387d683ff1fac3c781850ee607fc09dc2670e81000e1b580030ff21f6c3e58423024a0a6414b83c30956185a001c0030bc21fe42ce842708ba0fa41fa8e9701ce04ec142842508f504ee2f080030a2e04ec3e94517884e145a09dc0030bc2109c22e85fd01420fa474b80e7081e1fe437c8dbd0be6331409d82810eae) (ReplayFast.packedGroup 6 0xf4c72e83d31cc913b648a84f112351396479893089bf3abc1d281f912590ca628a834a80c30f64217836d1aa637e41a580610651134601e822488df11bc1dc445589da12f42a1852c871338fc06280bd14ad07fe1c481ff08a908461078210898b12647194491969e02d4588447f893a1ac223dc46b09c911e61ed8443079e10744f2446f87021652232c0e10d350f4e13083d288c70e042c48562832307042628cf280d701ac0c844618796211a22ac38916c5096612c8ba688970f2c4ec4011802208b2071ce57179e038a21ac2ed05c22a92216c455002910ae17e803d0609106670d80a8880f0d641ae89d688070d5c35a43ff86160da41a343f583ea157c49043ef86da10bc15c8357014e3a421f2ccc50bf635e46e78d0487c700f430f43d384da26e21ddc10b18810d36209834c875b107c6c84393872616944cb43a787962502177c2ef112d0e9610383a383ea254a1c9c5a507250e8607e80f500450e4e120895c8723258c4e8856913790e3649681f913990e2605e80b516590e1e5ca8bb9021630f21bfcd19044e1db4625437b822230da1b2cc41174e0444550433381ae0cca197c20f17ed0c961e58a12861327ec4f182a31421001600280f085df15a4441423d847a153a15fc36d01e10ae61b68530827704ec1ed425982122e0a0f2cb27016a2d7a0a9c08904ca04b2021c0430cd904b6096808904de0792096c089025a09642e7826f081a10a41b7845d02a60ae429288b90aaa136c1eb42bb813a2cb2096c25902aa3764096425984b209bc044411f80d6090c08f42b9840607ec4754259857209620a9c15305750af620484971b7d04b609689c2857723440fa88ea8267249c6708132857307f410089c084b3096447542b7930e15a450242af8b96148a156c3fb0886199467d42159c16249a068c41f0bd6117a044ca1d011203440f2c1fd1211000e28d869500050226068826d050e053c0448215063e079214ac48d0ada1a8414a41e581a207940448215055a080c44e8a1f055e253c46442af8536268a156c219040e285a0f2c2151bb2022410a80d1029233bc0578207040607944f78a1b10a2231c0bc808d04f6268411f8506853313e4348800380060dfa14ac003070d085609680d1842a03444e1417f82fe0402068c08910a60a540a5829901120a54429814b055e0d9c214840b064a112c2948527056e0c2c15c83890c6a0ab406842b99baa158215bc089052a214c0a582af07ae36ba157c5cd05330abc44e8335143d0a5e6cd8cd319d90a564f882950112214c14b892709961aec2e9836f0a4a2fc42a9429793e2249c2f98cc5029638346ca889d04c22344355890a852b214c4f8856f142d0a4e0468355079a0f8a12dc30b0cda0fcc150837a845703546d14215811205344e141ff81862ba20cfc5c919fd04de22b8ad2824f116c22b8c668113049c0448a15137e2fac4c28241042a2802093c19f03fe049c6ec812d83ea2522093c1ff025a049c1b0826d03fa241a093c1ff026e067c11580af07f633bc10381271435096610389068457081c0fa894683ff02244e14137833e02244e28137040e286209bc9c503ea37644a5412d82ae02260448a15033e051c4278beb130a38bc5004089833e02246778a1d033e04dc0a38261025a242209bc0891bb2067a044ca1d033e02240a38e0d026e08ac248893b03fe08ae1b08a1683ff12440fc8a02826f205c0fc8850811328740cf8089028e04dc4a681f9143504de1fd841d026e0d843398851088207fc33c413787f6285c09b89488113051c0448a1e81a33b0c336408981120d4c1ac894913e239a414183fb1d26145415f4089845625240e383fb083a110c33c8cc90bea19dc2fd852f0b3a0a0c01485a90a32214c09189271b3a36f46688ccd1aee0224068848d0ab613e434682b705720c22115c41d0456205c6a588d084570fec20e84430cf217d41158d4b1b7a23f2115c1ef101504b6096841d10aa370c50d41ff8bea36f4501419f95da05520afc23f1ba1054e0fe88ce825b1524428812d1aa104ee1e58a06825b0f2c501412799f23a2a06dc5cd19cd001636280a10c0a35e2001c003000a049c0af407b8b1e0bba001c07b01b6000c38c40db825a099406d8ddb0276001420c87c506c200ac12f8766825b001413280db06ca10643e940db8276036c1b2880100061c7409d80051bb61fbc1b083db0cf208ac14987ce8007001409d83fd083e000c0a9807b03fe11042ce825b0cee19e40cf8cc50bea039c15d879301d62f9c68d87df0eea1dfc2c7812c82a7000c09d841f06ca00141fe812305320a5c400859d065e0af42dc84cb0d7219e4666838d0fa5000e14a8139000a049c00181530ed21e3c2e3825882a7001409d83fd083e110433c85f5052a04e41b28005024e000c0a985c707210a5609d800507fa0a5403d8a3503fd0e466dd87d2857704e415d425986ca096409d407b80f604ea1b2c13b083a00141fe8299052e167c091807b0d1d0a4e06a8292800b000c00287e485df10d4177435b8bf603c21a6c43306ca0c2c27d83f301260e0c0bb431d84820852146c4211c4109d62198357028903c626985a90a2a15e4078425987961f4a06dc3cb0f9d0016002807b87961f2a002c0050df2036c09d828d07f6167c0ff831d0f1e0fec14c841d088219fc2f482970b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x43c5bb416d837e070c0b643b19b7a240214cc48d053104ce0fa8921076204ca0b3c3f7128504ce0998587074904ce0fa8957050e10ec2ec8959040e254c09988191cc63794002413384f610741038953050e07f409988d31272080c4598e0102ce14547218680879f23844c98dc510490ec6138873a806f00dc6a6435b879e123a187c30f06b30d6421a812a86b30b6c17382e915510c8e56081a105aa2aba187cea1157d0c0e02281a4855f166c62442758b5610420afc31104e9055628285568257315c64d82e3158100160028155012226dc1368054800b00140a38154800b001413582af01220554095815e855f00143a882aa800b19d41328004855b3a347168100800b00140488155055a0224095c58b025619e466489fb13ee3aec13688f8855b024400282af06060ab41fd892b116206144bc42ad825619dc66282ac860727cc4d98973063a27a2158c0d301aa25c2157ce0d05550ab64db8e9b11210aae74a809113fa0aac0aa8091000a27c4095867f0bd2113c1348976855702444fe8155012200140a980611122051c4db41559cee024441f8005012227c409586790bea36ec4f6412b883611f2048c09102aa33bc15585c3074a04aa155c12b012205541fc8cef074a33bc1438005025a0f1420d84410cf233242c381f512ae0fd44a0415f800a0222095c00507a604ac4dc812d1cc209c41ac841b02bd098e10088ee82ab10ec0aa812b84ca04ac002808904c20fe41e28359083610fc33c85f5124e098c1ac80f9055a3a9c406413b91fe2832095ce0d01230244095813b012d07ae14386748257024414383f9000a0d6409689eb03fa1604095826d11ce02440f5812b04da080c1fc835913d615e40fe81f504af234c12b88ae83d702442cc867f0bd2113c0fe88e10b3219fc2f4844f0cf217d4493826d1049024609d8005012204b44e381eb04e226e20f5c3c506b2057e47782ab13a104ee136812b937202460488263000a0f4c12f835910c20fe421885f50cf211b409d409184c60242079c20110e9037e18c8a42812309941ac809104c2037c07940f988f22042079c26110be1074156880e81bf0fe420e83c5088219e42fa808d0266352c0954091800a0f4c1ac841d10a6352c4844061850a1d8a024c2810ec50016024800507a601560fe88f8801b09e40af4005800a01244db400580c2001404880550876003406f405581220014024814713ee0d8420e83d300a90246024889107a60014024841f13ee23e42a4826513f500160028061055e037a002c0f3028e024474a83530092001444840f3812201843358d67080d0016142800481230184157809101bf01244fe40c981be0f6a048c41d0192051c04840c980c20abc02489fd1d2a107402484430cee1504448409187a6012402ac8f91a9620fa024c5c100c210ec02a800d0b823764030400d886636dc024852b015e0d2c21e80f301f20ebc1d88379061e0c44011800d012203240f54091856201cc26c830280ab01540fe83d30122246204cc241132902462e3805503fa166433f85e907a6146476e405586b202641388055087613fc0ab85c10272148c048820106b5024604783f91a9602441f085f90bea119c33c832307b613d42944523883a352c100885889ff0f4c48c83d30b32160c33c44798402216a04cc5c10132051c23c808f0a46274223cc3d311dd02661e985cb083a14b202ac359013217040a389d30132170403085c7028e0fe44cb80550a2a33aa04cc09907a60fe413284fe8133170403083d307f2172c20e80991ace11e433c85f5199215dc2ca8cfb10c5172e1fc84430cf217d42bb82ad0122217a2bbc5771d31171e2e08e5300c113fe4e984ff10d914b62968a2c89ef21cc27b88a28b8310ec0aa85bf84c619aa15fc27b1151090e15f89da82e705cc1218d568b7b0f2c4bf443197ce024447242af88620aba2ddc8ab1136221411e88888b7313d45ec45af89ee28aa2cacd9d0122246a1adc85d028e2292030c06106b624e22c5c3fb13f507ce1b081f31d750f0e6e1883e86b701840f783d311f10ca61ad85f280c30d640304005865210742d7800480c30f0c030858b0b2a023c291820112a9148e1fc85228b2b162c1e988d28b1713e41e1806103de0f4c2c589168b1f0f2c480458b8b16051c1fc80d110e9162e407856f1221018603084f90b1638344ac458b80c20f4c1e183f9083a110c33c8cc912ae33ec469412b8256240a030c3d309f23834030858b064a107414185990cee17ec15f81ef079e23d22c5c58f09f238341e1858a8b1f0f4c1fc80d103de21d2030c4f91c1a0f0c1df80610b17051c1ed86790bea0f4c2c581ef1d31162e0f785768b0717d4493880e8aef203c099891680c30efc1ed8679199213e470683d307860fe40688577050600a428a83bf07f20f0c1e984f91c1a0f6c33c8cc901a215dc21d8e050af201822bbc8ab19f621e2243c4f109ea21da225c3cf089500161df832510ce121c14280048adb19dc2a0c5fb198a10bc6998e291b7e0fc42a0456383de07e448a43c384ca13e2094c241025100861e180208abf016c29a43b7814219f41db454f83ea24ca298c3fb07b90ca66a28e9301420ca2296c861123236544fe45298796283a293c3cb1421148e1568cfb09ee0f845e64519847e239a28bc3cb1091141e6fe842a89f3) (ReplayFast.packedGroup 6 0xfac006899104da080447240a3801a0492024c00d0556028c0148049050e04ca051c0a30092090400682ab005203c420e844f1c42189431485151992131c00a80f307a609c423380af1c3103ce078841d0092113c31484c7002a09ec1208153078a369c298827106c22832078c049001a081c51440a3809204e40f540498092047c19980f1028e225a024c11f00920fec01480f3001a0aac030c0610145047e078811f04ca051c453411f809203c40798029001a0aac048c0910147054c2928368812300a4132852f012207640518a1081e703cc1e58a0b07a608042c740f381e2051c08f88a1023e09b4079411f8092047c0a98093883a0034155841300520c2c2a08677002a0d6c1ed835306c227640498418823f00a40c7806102d203a407583f706c2180c4ce85f1129e047c46140f181e200a400682ab0267375c33a40f1809210740788333137615241e988e881e309c44e8404980920ccc0068a1280930124006826514590126006827113a9000e2748002805303c4014813302b213e41328049083a05746b285f50cf207ca0aec02909f209940ac80f102662054199881a82b300a40a3827101e204cc0b38277048205641d3858682b303c40148133001a090a078c15d02b20994014814703860a0c20e813302c60f1404485171aca17cc2fd80f082c705741328029028e212c0e1841d0266110433c85f51aca099442f833310910566014815d028e070c099816302b207e41fc4159883a148c1e283bf002a0a0c0ac844308c2280c1a983291ac9058e014815d028e070c09986770cf217ec2fa81631aca21620aec43b02ae070c20e8281001a0aac1418029026607dc15a84411d0e14540ae86c70bd2113c73842b5801a0aac0fb82711bca07bc29541f7801a0aac01482b5078a054c1a68e7303ee112a15ac1c3083a0a0400a83db06c207d44dd4281801a0aac1408de504e2070c01481330cfe17a422788f1066607bc4744281838619dc2fd8029026619fc2f4844f02c626ec1998271139d070e014813303860ccc00683d303de24120e1c1c3001a0f4c13285e0838710ec0ab800d04e228b2014c2810052070c44b833311050a06014867504ca229a092c8ab0666226a024c00d0b862072014c66b065a00a4002812500922504189852f0146054c20f8015085e0f92024c029065a04941428005083e117c30286c509a61454140804906d2054a024c0491bca10f2140c45f198a19dc20f8014824b003409283f50487256c1998944824b003422f8cc50cee284c20f800d064a0f52078c3bf0485034600683fd0b8d00a601488a100520f4c068887d02b20fdc0f7887081a30f4c014800d0ac621fa014c0d1005200140788125128e0a1449f83f70796351474980a10a2a3862092c313127e028e142859f083e04941fb83c106fa36946a28e930d1e15f405182b484ef0fd44978333125100a6002827706c203c4068802907ee24ec2b683a707b500a61b08285075a00a428a80a11c32054a13bc36102d203c6068800d12b1034613b8def01a210c413883f881a309dc06883531d3a0efc22f86050d8a37bc66286770502107c1e2801501e2280a13bc00d04ee123474e800d0a5109de22f8cc50cee0d841ed80f9864a0036006841701f204ca015c1fd12210036015843b02ae09c40068417000a37ec19984cb03ea2502006c005001a229c20d802b13a2090413b82890c52131c203800d114e0f74002835b069a278a1eec00507ba106e6fd895687bb00ac4e88a1d078a106c13b850507b9003601589d10876107c0c2800d143a01ec4d444cb805626f220bc02b0ce9101e4dc802b8b7e00ac07ccdfb000900ae1328e0d080e04cc0a380f906660f4c42483331aca132c35d8a0b06c2168c2c7802a81f3101c0a381331c1a0f4c07c8d650bea19e451383610a4e0f6a203c41707ea070c706899307f6101c0fc8880880f101c4c6441787a638342f285e70666105c2c288968bcf0ccc50545e59c1a289c1b088a712ae1414068441790ea105c469404987f601222f1c5251b1914b629688528bc307bc48d45d1876608b22e5c05d020110fe26b843e8a5b14b443045c787ee21322e1c3f5128a38bc4ad44e591aa13921acc3bf06b112a64ed84a88b570fd448f41c38416070a2cccb29004916564c0854912f905ae0b581cf160905ae0b58bf28b0f10742c344eb89e627fa15ac4eb0a360ad434c458b840e237a2c3c27b07b9160e28a8d068aef2edc650839b18f914b62c0882a89db13b447d452b87f60fdc481452387b611041b083f88a3314946fc432d88760cb2282c3f7142113fe55e839f15c1106620c84fa891f221c0a9448d87ee283a20cc42f0616106223ec2d3190111e665e8c8d073e2efa237cbb3073e31d21dac46f076911b63f18a7288cf226444a8ebb10e10f961f2867681230c4c048443f8a06155a21ec1ef12050da618583691bf110d61b4866c88630fec1fb8a0c880f0d8406843f987fa0fdc42343f5838624821f0c1190226368a0e1c25f038507ce00a894082cf0fec0b341c38cea04ce1e981c307d626e4132813311c2264c2de81f3131904ce09981c31c1a26e2099c3d302650f3e0a3896682670fac09981c3079e09944b143cf932a16f420e825907f6110433c85f5079d09664138d5111c5070e1f58133028e258a08ac259022a)) (q (ReplayFast.packedGroup 6 0x234033809f83ea24da046c9af08ae019a03dc0550866057c1a84057814e100c0bb405580c20aa40a5814900aa0dac22d807b00ae099c13780e10ae60e445ce808d02b501ee67580610292015c13380e100aa116c22b836f06d6052c0e981f7172e081c069405780c2015402b814306de052c03d405780c201541b7814b00ad01ee0f484de80af36dc26f405580c205240a582a902720e5c1a5814300c601545dc8ca918fe015c25982c30c7217bc03d8267013a111c596407b977203845ca8387018e093c10e80ee80ab0d2c0a1806100ca0f44031814902960aa403d826b04de027c1aa80550119027e070815b013a030c57b407b80c20d2c0a1806507a2052c03d81ab00c20d2c0a1806500c6027c0a583d108660d1c1f881050552052466180af01ae16442c480d9068901ee1a5814308660d1c1f8810500c20aa40a58149198602bc031809f00ca0f4406b85910b120d1403d80d98aaa12642a940d788f6035c13385130aa601ec06c40d781c2093c1c9812b02b62e0a069c98d01a6035a06cc0d90a9e26aa06cc35b040e26c42b7882c80cf019c06c8aad058e2af20fbc3cd141607e44a041f3845a12fa0f5c8f9078627ea095c35500da04ac5be8a5f058e00f45bd41c9977a0eec5cb41ab935e058e10389e0811b20cc4de8293136d01ee1aa835f13ed018e22c845b00c90186046814705de2fac03081ab00f600ac1588573049e14840e48d6700c609140b141c987b212a461f41ab84e20232030c08d04e202340a3802b05de2fac2ec82b10ae601841278255043a03ec5e281ab07b212a40e441ab830614bc1cb82c509b6325c65d8057096e12b415a8c2103562ffa0e4c5d9056233d2046cbeb03e62fac0e4808d01a6077e2d082b10b4d058e11e8276811b098c04681d8824703540fb408d811a00ac6eb837f03de0aaa046c08d051e07f41328250811b023401540b389b20f62046cbeb011a07ac1378beb038602cc6b382af052607da059c24303de16aa046ce0f0392048c493808d0be6098c1be837f050209640ef8209042638341bd80b302c50dfe132815686fb098c729815704ca0aac0f781de84c709840ab41c99c1e04e413181c886f7167c2ce8162848b30140ee8c4480c3176403041a3848a27320cbcba306f62a6a0c4c197181e06245ee41978346065c5e5436986460b445654361804a30546f68a8c8647068411382e7059e2aca113c2eb05d211f20d0c32303420bb416b8c7680df0d841bf822700dd0d8e6148c39062e2c4a1b0c37f06c20b7c1638ab286c32aa41698c4e81af263406b884686bb09ec6e5435b926a07d44d6400f801e08d20a0c3d106d6050209fc425050a163409f43598b9e10e2006c00d1205098e131814702e9084e069861b0425010e1b3840b0086366a1a6c40b0cd90cce199846d0236046452c433394da2e9408b8b7080cf019c22b80d905a60b7c629432d89da0cb427a84ea865b16bc4fc4329901213cc4204325890e21bc2798892861f13dc4474287901a16e441e423d85560a1c11e85aa84270824069821285df024c1208beb03e50b0624e84a10aad0ad6160848a8457108c075822a800b001442242b1800a166a157c00508e903fe00280fe855700144a84297800a288a147c00513e90a1e0028922850300144d24277800a24f2131c005113d096600289ca84a300144da4243800a23720fbc00512f507ce002898883d700144c541df800a243a0edc00511d90766002890c8393001441841c3800a208a0bac00510ad05a6002836282cf00145104163800a28920aec00513bd05661da851f00c90506212814082670174180412b8562210c41788411042153441d412584da2e7c130811f815e053a07cc5251a0d03ce13d81de81e30a9c022829681a312640ba40c98052098c4e640a3861e0d64051812b05be3182051c2eb1d11024e00289c880c300142b982ae80930bbc453402b800a0722014c2070055005621483f2801b23fc27984f111ed00161f58029001a00141558dd70b8100160028061083a00542d08093079601242ca826111b5024e049801500c2107400283d31aa210b446d401580c210740028093002a0f2c4be81db07a6236a024c95f040e25f200ac06100921074002801504c2099412c4093800a00544124061801a00144c88361002a03444148983079603241e988e4800b018404980a301f200141e283d3011200a421d84a90b1e356c185842f09f617cc69980af10cd028e00a85168127028c20e8093002a01840518849002a03ca051c0a300c2001400a8029001a03c414780890126359420f85f50cf20f6c1ae85bb1c4e0942051c01500c2212c051841d088219e42fa8d65002a21240308015014603ce229885e814701840788029051e0224049841f1ca6028a078c015001a2134199886281270ff4394844081230804407406184ca01264dc8015801a0aac01480151bae01840fe804907d609b42c54061802a051c1f58049002a018420e896106c209c44b28d6f07a6235a030c00d079d005602483eb110600a400682ab002a024c04883fb00c1024600a8093001a0aac01480910ce9024e006804907d6265200ac0f104da005402483eb0b7a01241f5809301e50056136841d02a60f1408f804907d600541ed836112f9047e1f580490cee331407480f390d6080444040f18092) (q (ReplayFast.packedGroup 6 0x18ac09a834115b90bae5308a5d14b6299c02c8035036e06343048a4b0c5604d41a08a6882df05bc01381b30376127c24c846b030629ec5458ab500620776304862b0d26073455b8341149e0144323821d09722aec6a48abc839b14cc27481dd096a146a0b7c38f0066009c0d981bb093e120c0c181cd02de18bc319862b0bbe00c453b80590976191c09a8a4d06822a0a0e6c4d90442009c26b831306f2073401381bb093e115c53f41cd8626135c01384d906f208840d981bb093e12640c180310c1218ac1738177151e073402c813505d60bb61a08ace85cf115c01342c380b235ca013c027050206ec24e84d900d301a462a8aa5048a312a034c069013e089463a4069955e088455f4027893e0a0401281830376127401384d909320b0c0db86091a520f6403483d685870b9c62c4069872e06cc0dd8281093a13640348aaf151a01641614069872e136414081bb093a06cc03482c308b231fa175ca53151e29fc7568ab085d332dc1108c9285cf31e41128ac282ef05dc55a822115990b962e285ac85c72f841128a8485030a0426b84d905c60a3c4fb42e3893212741a984d705020d340b3428189b20a02161c2c309762a341128c0885c32a8461e823d18690b7e16f8219047a2ab216fcabd04ee314a16ecadb192208946374177813e08946414027804a009c01a8aa4820b0d8c0bb8104850f0a1c40784f50651037e55f80df1599070e0e1883285b7389427081b504650b662a384e285ab019c22d82c905aa09141288cb085af2b241128c7e853333346bb8dc505310b5655e8c7f191a115c10a8c8885a7128426841fb884e33141db8d78827304e445d81fb11dd0b3e16780bd0aee11bc1ce839917590b3e16782d3073a0e7c5ab42d396822cfa168c26d029d0b3e5ad8b6707362d0a166cdfd0cb90b2e16582cd16c2089c5ac42cd8412090c5aa42cb96be2d5c1158b6485932b4c56b82431579076e100820703b50b1e1638243044231a2163ccaf04463192162c3a5071901ee03d820707210af6599822116390ade55d8ad104422aaa0e7c4bb039d0ad607783c881a704c4069429185221772158c04307bd05fe0a883b302fd0abe1e881e88557065c54e42a383ee26f2097c59902d6089c097429b858a133a14ac2c51a5505a61628168813f0b8c04f429385c2027a147c355013d0a061af809e84ef0b7c04f426385ba027a034c069013d096e174809e84b30f1c04f425185b2027a122c2d7013d090e16a809e847b0b4c04f422b85a2027a113c2cf013d0896166809e84470b2c04f42218592027a10cc2c7013d0856176809e84270bac04f420985ce027a03ec07d01a10006168800081a3150c0684203893a0c0a0cbc2db013d058e0b1819683ef0f3404f41e986d617f421b406d80da027a0dec325061d043e0de810f066501f6137807c83a7298c05e8a4a839f016424241c381aa26f20dec33305ca04340888a5e82c7058c08d8e7883573a0c0d5810d022e29c20d5cb8f16e6044453140a381460c1c04f41a39416035442c41a18346232a087c10b0226043c532419b931a09044e64177863229e20b1cabf022629c20afc4a11a5d00060b480ff0caa00046c0415d858208920adce51069104e610181fd115d04be0978b01039a2c8a097c1cb039e2f7a095c491017a030c5714067860a019c04f4123858236b2082c363161e0c54588406f860201bc04f40f98546027a06cc24f037d034e71d8e40815708fc13d8445082a33640de835d0156388204fc0f9135e0364069883704de278c07c89af013e2794133844912d9034e07c89af020a034c44641058292057207cc15d01f2041413088f4820b022c13289e3081204144f0809f13ca0574214812313ae052c446812f0be633146bc86ab014234b449b412382ba048c189810513c205741b781c704ca278c20485d3013e279469082150be624dc66285251af215542a980a1093208842894105820a09944f1412382962232082c26102ba23d46e180f8813f0574082864b020a057409585c90b8a27844f1809f13ae15bc091412b82c6367c082c88d02ba034c4d785cd020a38344f0410583f2041204fc09f13c237ec0fc89368247052441b409f813e38344d7409f82ba086404f410599ce24da07cc14d106d03be1f483ec81af015c5794005800a048c0e140d381a6058c0ae80d7033e279206cc1fd11e9035e0fa8937129e080c46040d382ba26640fa8937040e278410c829b13c902ae2ad84e90afe0a52001c2b1000601240a58003009202ac1c880c783ea37644904003856202ac4c980c70722000c412826d03fa2382063c97f029a383441289951b760a142f9822b0a820ada055c99312fe1004158898d0156031c02480d3104a03546dd85f70cbe15bc34e897709de102c21484ab06ce26542e68daf077e096a069c0ab029a0ac2063c14b0561000e1c8852f132625fc2b3856508021dbc15881f51242031c10c895d132a088c24b82bd1a0a35dc2588002818f0e4406380ab1242080c07c8060818f07d41c840ab87220236103898c80f7263451385691415019e0d08323044e0da4558406180c22332031c46b033501864628569116d0056205830b0029015e02b8117021a28ea02bcaeb022228e202ac0610552015403d80a7015602bc0bb805706ae0e0c0318e9702960f4422b82a700ee) (ReplayFast.packedGroup 6 0x10c0024141828200120cfc19f000903c6078800484fb15c4002421f8956001209ec13d000908766af8004824f049c00240db81b6001210dc31f000908461548004841f0f7c002420d886e0012105c335000907e61ba800483cf36bc00241df8c3a00120eec4270009076e1e8800483b310a400241d18b9e00120e6c5c9000905260a48004837b174c002414b829600120d9c36f0009066e1b3800483331174002418788b600120bbc451000905d6226800482df103c0024165881a00120b0c40b0009055e0cb8c2282ab28b42c089a8829b124c002414786d6001208dc00508b637cc1b2811b1d5104ee0b0813b14d629d209dc11702222dda09bc4590009042622b8004820b33b400240d3800a1164002806706a60b5205cc14d0009000e271800309b9026e26b8154805b0c2c217815a800b00b40028aec812b02e40628b3a8107020c0408ce4812710342e7845c80f705ac00b88f880a3096c1138197154500d616f81768067042457d4005806600d40ba8beb000a077a01ac147005900ce0168265052d00b6049815703fa09b40ec402b8c8a2f242684027863227da00fc2d9000618f2006c1b503cd000e01982610932000c09d84d7006600ac1b3849d09b2115c0a6809d088e2c6c59882211645000e00f813b09ae000c24f8027006600ac1b384d90056099412f826108ae053414f809d005a00342238094805b0cbc620401f8276135c001849b093e00cc015836704ca1364016826108ae053404e801f001a32e2016c4d7093604ec015849909b2129c0168221191d00ce0b784d90276000c24f849d0932126c0c1803318de33045fd803514fa1824315805116da0d0416e8c91197e06d43598c1e80a3060c16e8c91036a307c25d8646806704ec001816f05de136424e809b006601ec09d84d7000605bc1778499093616b426c849f004e060c0da8137020a06640c68609192e18ac028821f176218840694137826e0592082cbe30442066a019c07b0276135c001816f05de0d9c26c8499093e060c08289f7063600cc304862b0d26061c1a081b3036a1ab458681cd167106ce26c8003027612740b7809b05dd00ce0198199044a2d2458586ad150d0416001813b093e01ec0c18533020a1854305819916920d045fe410580f604ec001816f05de0d9c26c849f0a66061c1a081b317fa1ab426281051671061e001849f09b2060c5ae8b49044a066452b8609036a34a45a58059030e06f45b7407b89ae000c0b782ef0936126424e8c730b5a0324133807a837b11a423582b31b320b0a0d9cc95044a2b7a0cdc45717ed05be26c813b0006009c24f849d093230b46218bd503060664304869302de06d45508225186905be60381cd188e0d040b7413b8006009c1408c3d093e009c14080030936183c24e8c5f0932329c26b81b3069a16b4012813b020a0a7c0de8683165904ee26b849b0932127c1408027000606cc24e834d0276099c1c9819b03f20494103891c837b041415d413b8b5a097c1308ca70c1e0a7a001c1b308b2000a069c21b00f5000e0d9845b01a606cc24d8499004e0a0424f849d09ae1364172813b037a009461b8c9f041e099c00141bd8b9a07445f2413b869a173417281bd17ca27dc64e8c5501f204ea0dec02500da06f40e8c207054506f664e8c55157e04147278b268367135c01540d3837a034c0138281093a126426c845b1872316422c8c9d0226046404f8bb51722188456140d389b236240de845b093e0a0401281b30936136424e80d3037a12641a681d103b6327c1078c550612000c1338eb483b707dc50884f113d9074624c849d037a0d3424f8281004a06cc24d81830b4209c4137809d03a231540828b2683a302742238b2b04fa2c5a0dec4d7037906ce26b81b3037b175413285da8367009c140849d09b2116c6128c3702cf088461741058636074447c40d389ae06cc069898d04d6097c2eb40d38416135c0b380270502127c24e84990936116c012834d187627dc10880d3020906de6128c37013e2a6a0d9c4d702ce0a0424f849d093206cc0db898d04d6099c2eb845b029605341a681bd013a0a1c4fb832d050a10942cc801707c2244a0dbc4d70936126424e849f0502059c105845b004a0d34107820d13ee31745c9831b01a62caa0d9c45902cd05de16b8c5e801b07dc006416f986a301c5ea818d16a1026e059809a82cb115c60d41378442304204dc457013502ce0598245013e314a059cabd04422ab204dc137024e01361128c88805b115c6594027805a009c22d84d702ce0134132826f03b5013626b8291005b135c015802d037612745568c5309b2091424e8027024e00b6016802708ae02cc016403397c60664648402d89b200b4112809f004e06cc0dd849f093211ac0c18177181a2f6c0cc86090c5601346428c8906822d5c0288647043a12e46a48c86805b009c0d981bb093e12642358183005a29ec5458ab503ba0662016c1b303761364110802d02de2a3c17383d8805b00cc01381bb093e1364304802d168e29fa016c0270376126426c8483030600d46c3819902ca00b40e38acd041629141ec803f06ce392c04d416f830613640dd8027044218ac25d864700b204d469482c3072e0f5c1768a528067009c0d981bb093e126424d84d903060bac019816f05c62ae45498ad9036e063469c860914aa)))) (q (q (ReplayFast.packedGroup 6 0x57e09a8bab018a0bec5df8bb10a7e000418b8aff017a2d1472c826d1ac10116022813a80fb14f429b8bc100fa2f0a09ac2f505e22ee4062c0c514e904c60848bbc81d30a7409d40cd83ca0b6c3108236805b06cc0ee822f117e00b46aa8e49042102361958e4e810704c42e8407986861582035c2030105005e0a9807900d601fc0d98259011a0f5c04181b9053e016c116801707ce150c03d408d80f208a4035407980d606cc0ec8d5500b6157401e825280d706cc035807902c207641ff830b0a860ce445f82ba80f301e40d9824300a101e6117806a802f096413e8079002d01ae0d983d700cd011e0de81f8803b060c108801d026a19bc066401d803a04dc1078183067a066c108801d0306019c2a3847e803b060c0f3808d0336084403580e90cde03340af804706c2062415b822b003a2a02074c1e7030601ac1eb820f011a066c0b08575026a157c00188bf008e088c0c98015075205aa035c20f03ce02340cd8161030603a42ba81350abe0bcc03540e983ce084404681830cde033417a806a819b083c0cd81610c6e157c037408d83060232063c0cd04690236107817d0421010e66281b301d206dc0a94037818e0232001c1050172000c130803680070844021833100de12f42a18051026e058c001405185fe0142021c0b904c2010a0b1c1d9020a0a1c18582f3052213241a384990a860994130850e82af076c15a411b8a3216ca019c1ab018600ca04ac09503a5043e17d81e8820f041c04485cb059d04360a5834308ee05b40f18e5703b239540bb81db035d00360a58df50a4a0032082c0b901c7098404e40cb933616044fe403f8196384c69b803f020902de05b810f01c60a9c08d816681c702dc087819b02c6059c12d8209008a184c54f40b7816e00f42ae820f045102de05b822102ae061c61a40b780fe060c12c8ba1021a2dec01c8db90aba017c5a68c23180212ec0e7864680a707dc48081fd054501261c083d6805f0bec17a8049026e00bc02980c3166d014e0618b250b4a0e4c0c1852f095a2c7c244829b0d121a1c305862b1a520acc0298b0d15d205e40d680e31616069c57b402f8092053c09b82f505f60db405b802f165902de1b68ca4805f0db463f836d18be12b40c1836d0a5e1224017829b0d12338c3058295011e361c01281ad1c4609b40b6404983b605cc2b585cb025a0bec09b814f04e201242f18df6809315cc1b680b7189203ac02442bf80e2019a06bc47108ee164a05bcaf9174602dc59e40579a160662019c05701ae00cc521418b84f20afa0c4c18903150b0e1618c8905aa314a161c2cd05850b1e0b08d8f042215140f342c38586319a15ec19f00c5062e0c58a7a856f08f40c44263832a34bc101421d9c8e0d12101c21d0405094e1168104840704dc10142478286083a050c0a1176109160ee81db033106061938180844709142ac81370329087609b82230432098c6464203843a080c65242459a2a01ba121c137006908962928bce832b090c0ca8225047a2b5a121cca518fe0944564422584560652111c21d18a608ac6354203844631fa0f2c24709820b6a09ac161033619b208ccccb0061045e17a822880b30efc12c8059022e04d46458119058d04d61df82430526314408cc03d023201da08bc1171576090c56a4117848a08546454059826a0efc02c81171576089c0cd8ac6822f091408b809f17160a746284135877e016409a822d00ee00f40824135877e096408cc05d0772054a02cc059023204d4122822f056d04d655d8117013e2e2c1018c50823301fc32281bb026a0884619811302322ebc3108b8a826b30ac0898119175218845c24059990e0794568807f0c8a06d40dc818318ca30645fa821900b212ec65082250c1218ac323813516ce0d0416b422580fe060c3538d87057a071c72741e5990e08941178c64832b32341098abc82eb274c074888a82d708e4129412f84f6336206fcc9118de088465a40b3897a000a026c0b318ce013456940a1975608645dc407980f212642a58175030e1324288826f0a1901e60c3813701060f8c0694017830e04dc03c801701be08a40694079825e01e40b58187026e07940ca80a082d701e40978187026e020c01e855d03c901e60978187026e01e4041803d02d602dc2ae82ca82d72c841158b2e814305ac16e4079825e061c09b864500f60284061803b037201e4573412f830e04dc028804f025d037e3228187026e01b406f412f825e0b760eb88f883f70f9c13e408383f6020a16cc55d041d0aae0f38175003e0ffa034c1f704b22812028c06900a201a41558aa704322ac216bc2e918e10aae034823d04ee3132050c0a1017a079203dc1d700f507ee155820903f50aae1558227032e313a155c2ab18ad0b561498c8c859b088c1108cb08587090c63542ab844231da0fdc08304860a4c62541b78bf6341428a81fa82cf06dc0b382770555059e54b825b184d02fe0b38b2b017e2b120b3c0c50186291a0abc167044e055a0b3c1671849020e0418c55189a08ac6304083810631d41118c9a810708641318c80800b020c00240938126001215dc34d00090ad615a80048563197400242af855e00120fdc1fb00090aa61588004853f0b34002429786b20012148c64f00090a1e1b8800483d307a400240ef81de0012140cd350009005600a80048087) (ReplayFast.packedGroup 6 0x225c0b781b30a96015c01283bf07ae039c1d583af027e060411d8241047e00d44bf80cd133d01ee00889bc80ab009424080be803f004400f80bd137a00440fa85251281007e00f81130366334c01e8066803f04dc0848113094202ea008c017003e034c05a807b02ee004418581d90366056c148401180f604dc00f81b3006a01ec047801100aa01ec09b80b7836607fa02ac177002e034c05b808f002a00340a78055068603e203dc01f01a6023c00a81b3055601440dc801103ee0a7c08a819f001a047c082845500f504560d9854b00f500b6123814e803f034c117816105ee02d4016801e821304dc08440d3815a034c089c1b300d503e60ec8e510779034e0ec81b3045200f40ce40ad8366034c0ca408f84e2067c05680b913a209b44778113136e023c07c828f0641044e03e80b91cbd04464938298805b024c016407b866e01ea084c10904c5043e0d9806e821706cc091402b836600aa083c1db07dd04160d981fa813706cc04d40fd836610fa077c015034103a604985e281bf051c20840d181260dca065c1db0299031671180148187076c74b404d828e0132060c1b30a7502fe0d98552817b06cc2a840bb8366155a05bc4d7002902d626a8014815b07f40fb80b500da02b4134826d11c102d605c8149016a222c0a4818a816b02e4142827913a502ce6928034814309044c9409f863a061444b40958402245a049c4db002901860a38060811b051c182408389fe04d200fc21103360f5c0f3801f00cd016607580008007123c08184730006040c239814700b204245dd4007802a134400e85b5000e0642001cbb7018602f4001407f819627c2001cb4300062bf200ec1b302b9005600a81d90a4a0ffc00a801d04c23764168403f8366155200ec1b3002a149401f801d0aa900fe09b803e803b005429281b3069600fc00a80af003a01fc00e8015015e053c134825480ff053c03f826902e501fe6ac813703662c5455082e10676165c08a81db02a10076132801c80e306f403a401d837a005429281b30aa60074038403f83660054292803f00fe053c136813880ff06cc321801480fb149403f40658366078200ac0150296399a030c2750695013e0d982b9056900560d981d9002a013c0b0830b0a12379421a834700c238540de814e80c3147c2a38dab05e6079a027c04f0366399c0de81051491017e0ec81b300ca0d2c6a980fd0b6500fe0de81fa802b017c00a81f1003b147c0d981bd0aa60844238401580be013c0f881bd00fa01fc28e801502c206cc28182c10869005600e81d90616058405c81b3068a0054691803f04be01840b880bf0006025203fc1d907fd01f60f8804f037a02e403bc09d00eb06cc524407183b211dc24c84c90689017e137826503e1013e02f8df7009e06cc03f8071009a04dc096800101d62192038cdf7036601fc0ec8d8b017206f46f881fe80bf37dc03f804f0ad606cc14f82fd0c3207646c5804d0126041c15e84d0809f15ac03f81b300ba172c03a82af03b6141a026c1db1bc501260f98076804701cc038802280730a140a04031870a0052013c5b505a6075a012c027004a00c408482c2804f0094084802700fe06ec01c8001009a072201cc02700fe06ec0dc80390aba18ec0128031004e00040848049009b044c05b40499912049c5fb8c1b16d23ab40c681c70396037c0468b34804b00c4013807f009206e40da804d1b72016c0278db900b631fc62f8025182e2d8c75681c70396020c596404f809e02f45a9404f84322d7405a8d7f16490136013807f009206ec0188001070e01340858b8d04322e1a026cc35043230b2024c03100d5011675889a68063012401380450c2200f403f80770aba017c02781bb009a00c403f803d00ee004c2ae8d091af609340a480e503fd0136013803d094a01340d2403180622f8c5c68c1116ba325c03e8c8c806300c41158b63172a305c655802500fb0464257403199762dac60e8bf9173200c425d88bc809f009c01e807700be01fc02482f7037d013616c80268093009c027803d05b10116013819b0451009e0138109032a00d4013849d045e084400a80b300920ef2013c0270002011408882c8808b2b4c65882511911009e074804c800300045dc819b00022ee40a38001177204c40138bbf052608545d5822914e9009e0008bb9004e0be43228bab008a2ef41108bb0808b00040848bb8804f00045dc810900022ee40a38a75177a027c0b5400180022eac03e80450142009c0008bab026a0d4c0778e9700ce2ec45de807d052e134404482bd07322f1a013c0011756028409a83530856019c5df807d041a0ac4169816f1a862bfc5e08539004d0286050807d000201145d5407d80022eac03e80bb093a2ec4113823d177a34bc53a40bb80fa02865df822b176101f60008bab026a079a000c00105420d4c0504001818a01f400082fb03cd01f600083530176030417d810f00fa08344fb816507ce0c540688bc0821f02ec00080c1021e016c17d8bbd09b635f429a8b7715fe0e2c18b89ec8183058c05d4001800214fc5df400181820c4c5df8001176103060af8bbd032e0d4c15082fc817729d40608aff01762d146b4815f027501160af835303b20664322849d008a077a0afc15f02ce29d41098277177e05ae1178baa82cf057c0b1c353176202841158645177d)) (q (ReplayFast.packedGroup 6 0xa3429788250ede04bc2748110800300040de800b029e001c12080368017001c000800502a600240de80150292002c1208393110607d407589210b063772005c149000e000c00281530fba027c4414009800e000c0028153033e002c3ee80090292027c442400b800e067c04c40098006067c43089951c5e284a001c00103a2067c516800b000e0004002815303a20034210827b132602840c2867b114e189471081490bea145442f800901a2000c094400b800e00040e881fd04ce245a004c00103a2249c4fd4007800e0004002815303a206f40068093033e274c4e88283001226dc202800b106605240ba888b0c02029466480f70a2a2fbc05e400b800a054c210800d0126249c00d85f309de17ec67b80bc8013001c00081bd001a067c4e98283000a054c21081d113a20024068851509a61b0436285f50c0a05d40a4883303863342004c007000206f472d4007800206f44968007000206f400a88ef001204944cb4009800206f40cf89d3000a054c0c7826712c5001e000800502a607440de800d0126067c003806509de01f44db89d119f6006c3578833198a05240ba4007800206f4496400583b2001c0028001026e067c0d981590b66046c292830b0015001e0028009000e02040008137001a024c007808d01960b1c0138001037a00340cf886900721392007c0050012029c003400b800204dc006809303660bf40158066800f001c0008137001a02c40a1804e80130034004838301ea030a004c01502f2001400380a9000204dc0068093002a06cc0048073014634040e04007800204dc0068093002a06cc15f4005800a37ac0064005800a05240008137001a024c00a81b3011a0134065805f01be0a0427d842b0622008c1d085b71a910016002800d0126000409b808c800b00040de814f001a005403981068007022c48b40018076000c1388003000a06cc006816f048a00042d881fe800b00140008003029206cc006816f048a05440818093002a0ab413380c5007e00742b980410266353c0808e3d002a026c1de4005800206cc006800302de09142d881d91b160032001c005001a000c04e81d50189000e0008003005900160008003029e050c05b4003801a06cc062800303b6005c1224003800209840a5817f0b6202da000c0070006002c00c8005001a031404980c1007e007c0bb801101d2147c0098025000200bc007825f029d003e0ec819f001e19240318078805f003404980150a1606a40e24001804a00340628003000e024c01f851f002603a400a824d04920002012c00d018a000c0038093007e147c00980e90022067c00a80e10d362fa41de83770946009401780c7038900be1458272804b000c00380e1019d004e1358465069d001e13881490006004c00c801f001a001c0748025016209a40a480b9001a06cc27e802f0255009600a800500063a3404d80b9029203940068093007e1a6c1de4007800a0034001800b003a024c08780b904d2093c00a81b104da0044002800d018a067c06b82388007004400380030076054c0a480b900b221a2001c003001a005401280730062092c0194031801a00540128073006200ce1ca814e80630014003809d002a00340128023010a007c08b80c5012600fc12f8265021900960028077000f0764001800d012600fc00f817700220054130826d029e19241a1800707e6194411a8239036201d2003c005001a031404986851cb2043a001c03b000e09bc00180018022022400080ed124a07d44cb4003802209bc0448005001a0314277819f029602e4001807f02aa006c296400783b200ec002800d018a024c060803f003e05dc0088015000e39ec36184770942085c01281c100460c441f94025801a024c0d98030800f00ec002800d012600fc06281b30a02001c01280318d3e01ba012c005001a024c01f803b018a14040038015021e01cc152826b04ca0362002c1d9006200d40088153002a03f4189800d0126030401f801f02ee06cc2978d8b0066001417a8083000211e4025839f004900160068093002a06cc0378005004500c600a80fd001a024c01f8031077900ee074800c806b0034049801501fa030401f801f02ee00cc64c81d9001a024c64681b318fe005407e8313007e007c0bb81830a5e0c2c1de81691a46195c64b868b067d00ce0ec84c306161582012c0ff1959007e0ec800d036606640628017801a024c0d982fd08560972008c00d0366055a006c1d9002a00440de801f001a058402380fd002e0094125825f0ae6118c0198231046a05ec1d4821c806705841d783ab04660c340904025836600440de814b004a357408580b2801b004405c80e30022052c0de8015006600d4006855d044a00fa01ac071002100ce00881bd016d007e1328011803e053c01a81d1003e053c01a8011007600cc01e88bf015900f609b81b300a100ce00f814f006a00ec0a18137036600cc0788050807706cc02d803b0ab900460ec801f029e051400f814f006a04dc0e68011036600f443d84fd00d20a8c04380fb1092284c508899f047e03ca01ec01f029e00d40d9805d1a4a00ee01e803b00d608b409b854b022a01240294035836600940a181ff03da0e2200fc06d033e004403d8a130022052444b8279003e00d402a81370086188c0fe867b00222404133897e806b076405a80110292) (q (ReplayFast.packedGroup 4 0x20cc4db806d1b6e039c24a85f70be20a8c08e400f800a052c00781491066004c4db856f13a204f44e980af002a394c0ed899704fe070c0308a8909290056002814b029220cc00989b7025a00540e18494802b00140a5800f029220cc00989b70ade274409e89d30be617ec5eb8997000a02bc0a5800f040a2e7c45d4013800a086c004c0050296001a002c005040e0022000c001008900460008a28801f00044e6400d80022162005c00113ed0026000800500122164136800100510026273800580020014004800b1142003c0088a2901b6254c0f7800c8023000442c821f0416289c2f9826f1222068c06e400f801609940008005001627dc0048859144e3654006c2611221002e0a780098002001405c89cc800f00041624005800a09b4000800501720322002c14f04c2053c1328091000a07ac2b78094800b0aa42778201122e370c34e80d51201000e00083a31399000600182670001000e0018007033e025a001c00104d20004004800504ce000a002c1fd000d000e0018007000a054c21080010e7a02ac47383b1000e09ec0028153084200540c185f30bf616a40fa857904ad0026000800703fa099c4074001800e000c00281530012002c000800d08920084424400d800e000c13d82890c4a33242fa800502a610841ae857b0afa) (ReplayFast.packedGroup 2 0xa05240078001040e0032000c0050296001c000821b000900060078005029600041038002800300040078005040e33bc0084001801e09ec0048001040e002a000c005015e003c0a58207099a00045cf80ee801f00140a58007000a052c0a481c3000a052c0a48013001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20264 : (runProg 6 (evenMask 217) (s20264,get4 s20264 0) p20264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h94 h99 h103 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4731,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5838 u106 106),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u45 Z2335 45),Z7578,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462⟩,⟨⟨(R u65 Z221 65),Z5243,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1567 29),Z6800,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z7776 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3767⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5491 u60 60) u106 106) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1867 u99 99),(R Z6950 u99 99),(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2771,Z4187⟩,⟨⟨Z988,(R Z5636 u106 106),Z988,Z988⟩,⟨(R u109 Z2121 109),Z7241,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3018,Z4508⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5118,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1369,(R (R Z5863 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2394 45),(R Z7631 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3613⟩,⟨⟨Z300,(R (R Z5307 u60 60) u124 124),Z300,Z300⟩,⟨Z1712,(R Z6838 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z7801,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3847⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5518 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1947,(R Z7002 u99 99),Z1947,Z1947⟩,(R u103 Z2821 103),Z4251⟩,⟨⟨Z1004,Z5694,Z1004,Z1004⟩,⟨Z2210,Z7343,Z2210,Z2210⟩,Z3158,Z4576⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5163,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u12 Z1425 12),Z6723,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7717 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3653⟩,⟨⟨(R u8 Z366 8),(R (R Z5379 u60 60) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1789,Z6857,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R Z7847 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3882⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5569 u60 60) u106 106) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z2013 103),Z7061,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2861 u64 64),(R (R Z4359 u60 60) u124 124)⟩,⟨⟨(R Z1038 u88 88),Z5739,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2243,(R Z7391 u64 64),Z2243,Z2243⟩,(R (R Z3263 u95 95) u125 125),(R Z4655 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5191 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 (R u93 Z1528 93) 94),(R Z6755 u99 99),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u49 Z2497 49),Z7748,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3716⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5440 u60 60) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1832,(R Z6883 u64 64),Z1832,Z1832⟩,(R Z2678 u124 124),Z4147⟩,⟨⟨Z904,Z5604,Z904,Z904⟩,⟨(R u8 Z2050 8),Z7146,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u113 Z2933 113),Z4420⟩,⟨⟨Z1167,(R (R Z5783 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u45 Z2303 45),(R Z7536 u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3331,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5093,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2339 45),Z7589,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3488⟩,⟨⟨(R u8 Z249 8),Z5257,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z6807,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7781 u64 64) u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3794⟩,⟨⟨(R u12 Z567 12),(R (R Z5496 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1894 u39 39),Z6956,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2776,Z4215⟩,⟨⟨Z992,(R (R Z5644 u60 60) u124 124),Z992,Z992⟩,⟨Z2150,(R Z7258 u99 99),Z2150,Z2150⟩,Z3041,Z4531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5126,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,(R (R Z5870 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7692,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3618⟩,⟨⟨(R u103 Z342 103),(R (R Z5311 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1736,Z6842,Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R Z7814 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3861⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5535 u106 106),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1957,Z7011,Z1957,Z1957⟩,(R u103 Z2830 103),Z4280⟩,⟨⟨Z1009,(R (R Z5705 u60 60) u124 124),Z1009,Z1009⟩,⟨Z2218,Z7360,Z2218,Z2218⟩,Z3195,Z4584⟩⟩,⟨⟨⟨Z88,(R (R (R Z5175 u60 60) u106 106) u124 124),Z88,Z88⟩,⟨Z1441,(R Z6730 u64 64),Z1441,Z1441⟩,⟨(R u80 Z2468 80),(R Z7731 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3668⟩,⟨⟨(R u65 Z434 65),(R (R Z5405 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1820,(R Z6862 u64 64),Z1820,Z1820⟩,Z2628,Z4123⟩,⟨⟨(R u80 Z807 80),(R (R Z5574 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z7094 u64 64),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,Z2872,Z4368⟩,⟨⟨(R u24 Z1096 24),(R (R Z5744 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2253,Z7490,Z2253,Z2253⟩,Z3298,(R (R (R Z4662 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5208,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z6760,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R u113 Z2506 113),Z7757,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3724⟩,⟨⟨(R u12 Z518 12),(R Z5457 u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1836,(R Z6900 u64 64),Z1836,Z1836⟩,(R u49 Z2682 49),Z4156⟩,⟨⟨Z932,(R Z5610 u106 106),Z932,Z932⟩,⟨(R u103 Z2059 103),(R Z7157 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2965,(R Z4444 u106 106)⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R Z5796 u106 106),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨(R u109 Z2314 109),Z7541,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3339,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,(R (R (R Z5850 u60 60) u106 106) u124 124),Z1327,Z1327⟩,⟨(R u109 Z2363 109),(R (R Z7604 u64 64) u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3496⟩,⟨⟨Z267,(R (R Z5282 u60 60) u124 124),Z267,Z267⟩,⟨(R u80 Z1651 80),Z6812,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2529 49),(R (R Z7790 u64 64) u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3813⟩,⟨⟨(R u12 Z574 12),(R (R Z5503 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6984,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2783,(R Z4228 u106 106)⟩,⟨⟨(R u24 Z996 24),Z5649,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2157,Z7267,Z2157,Z2157⟩,Z3045,(R (R Z4544 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5143,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1407 u89 89) u95 95),(R Z6533 u99 99),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u109 Z2420 109),(R Z7698 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3633⟩,⟨⟨(R Z347 u72 72),Z5329,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1754,(R Z6849 u99 99),Z1754,Z1754⟩,⟨(R u49 Z2586 49),(R Z7822 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3874⟩,⟨⟨(R u80 Z708 80),Z5541,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1969,Z7017,Z1969,Z1969⟩,Z2843,Z4318⟩,⟨⟨Z1023,Z5715,Z1023,Z1023⟩,⟨Z2231,(R (R Z7369 u64 64) u99 99),Z2231,Z2231⟩,(R Z3232 u64 64),(R Z4596 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5179,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6740,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u80 Z2474 80),(R Z7739 u99 99),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3677⟩,⟨⟨(R u12 Z460 12),Z5425,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1824,Z6867,Z1824,Z1824⟩,(R Z2652 u60 60),Z4130⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5579,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z7127 u64 64),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,(R Z2889 u88 88),(R Z4396 u106 106)⟩,⟨⟨Z1114,(R (R Z5750 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2273,Z7514,Z2273,Z2273⟩,Z3306,(R Z4668 u106 106)⟩⟩,⟨⟨⟨Z177,(R Z5215 u106 106),Z177,Z177⟩,⟨(R u94 (R u93 Z1536 93) 94),Z6771,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨(R u113 Z2511 113),Z7764,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩,⟨⟨Z550,Z5462,Z550,Z550⟩,⟨Z1855,Z6909,Z1855,Z1855⟩,Z2748,Z4167⟩,⟨⟨Z958,(R Z5618 u106 106),Z958,Z958⟩,⟨Z2067,Z7177,Z2067,Z2067⟩,(R (R Z2993 u106 106) u124 124),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5804 u60 60) u124 124),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2322 109),(R Z7545 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5112 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1349,Z5858,Z1349,Z1349⟩,⟨Z2382,Z7616,Z2382,Z2382⟩,Z3506⟩,⟨⟨(R Z295 u72 72),(R Z5296 u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6830 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7796 u64 64) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3824⟩,⟨⟨(R u12 Z581 12),(R (R Z5507 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1940,Z6994,Z1940,Z1940⟩,Z2802,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨(R u24 Z1000 24),(R (R Z5669 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2197,(R Z7282 u64 64),Z2197,Z2197⟩,(R Z3049 u124 124),Z4552⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5156,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1412 u89 89) u95 95),Z6714,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u109 Z2424 109),Z7707,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3647⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5367,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1762 u106 106),(R Z6853 u99 99),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2590 49),(R Z7831 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3878⟩,⟨⟨Z724,(R (R Z5556 u60 60) u124 124),Z724,Z724⟩,⟨Z1974,(R Z7033 u64 64),Z1974,Z1974⟩,Z2852,(R Z4344 u106 106)⟩,⟨⟨Z1031,Z5723,Z1031,Z1031⟩,⟨(R Z2239 u99 99),(R Z7376 u64 64),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3242,Z4616⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5187 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1475 29),Z6748,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u80 Z2480 80),Z7743,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3697⟩,⟨⟨Z478,Z5434,Z478,Z478⟩,⟨Z1828,Z6875,Z1828,Z1828⟩,Z2670,Z4136⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5585 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u8 Z2045 8),(R Z7139 u99 99),(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2893,(R (R Z4412 u60 60) u124 124)⟩,⟨⟨Z1148,(R Z5770 u106 106),Z1148,Z1148⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7531 u99 99),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R Z3313 u124 124),Z4680⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5221,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1556 29),Z6795,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),(R Z7771 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨Z556,(R (R Z5478 u60 60) u124 124),Z556,Z556⟩,⟨Z1863,Z6921,Z1863,Z1863⟩,Z2757,(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z967,Z5623,Z967,Z967⟩,⟨(R Z2082 u72 72),Z7207,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2999,Z4468⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),Z5813,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u45 Z2331 45),(R Z7556 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3455,(R (R Z4723 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4732,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5839 u106 106),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u45 Z2336 45),Z7582,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩,⟨⟨(R u65 Z233 65),(R (R Z5244 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1568 29),Z6802,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,(R Z7777 u99 99),Z2522,Z2522⟩,Z3769⟩,⟨⟨(R Z561 u76 76),(R Z5492 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1868 u99 99),Z6951,(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2772,Z4188⟩,⟨⟨Z989,(R Z5637 u106 106),Z989,Z989⟩,⟨(R u109 Z2122 109),(R Z7247 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3023 u60 60),Z4520⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5122,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1370,(R (R Z5866 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u45 Z2395 45),(R Z7688 u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3614⟩,⟨⟨(R u8 Z302 8),Z5308,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1723,(R Z6839 u99 99),Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R Z7802 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3850⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5527,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1948,(R Z7004 u99 99),Z1948,Z1948⟩,Z2822,Z4252⟩,⟨⟨Z1005,(R (R Z5695 u60 60) u124 124),Z1005,Z1005⟩,⟨Z2211,Z7345,Z2211,Z2211⟩,(R (R Z3181 u30 30) u64 64),(R (R Z4579 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5164,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u12 Z1427 12),Z6724,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7726 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3654⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z5399 u106 106),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1791 u39 39),Z6858,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2612 113),Z3883⟩,⟨⟨(R u80 Z755 80),(R Z5570 u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u103 Z2019 103),Z7066,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2867,(R (R Z4360 u60 60) u124 124)⟩,⟨⟨(R Z1040 u88 88),(R (R Z5740 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u12 Z2246 12),(R Z7394 u64 64),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3292,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5192,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z6756,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u49 Z2500 49),Z7749,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3718⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5441,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1833,Z6890,Z1833,Z1833⟩,(R Z2679 u124 124),Z4148⟩,⟨⟨Z906,(R (R Z5605 u60 60) u124 124),Z906,Z906⟩,⟨(R Z2051 u39 39),(R Z7151 u64 64),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R (R Z2942 u89 89) u125 125),Z4436⟩,⟨⟨Z1193,(R (R Z5786 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u45 Z2306 45),(R (R Z7538 u64 64) u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3333,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1307,(R (R (R Z5847 u60 60) u106 106) u124 124),Z1307,Z1307⟩,⟨(R u109 Z2357 109),(R Z7597 u99 99),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩,⟨⟨(R u8 Z261 8),(R (R Z5265 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z6809 u99 99),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨(R u49 Z2526 49),(R Z7785 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3799⟩,⟨⟨(R u12 Z568 12),Z5498,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6958 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2780,Z4219⟩,⟨⟨Z993,Z5645,Z993,Z993⟩,⟨Z2151,(R Z7263 u99 99),Z2151,Z2151⟩,Z3042,Z4535⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5135 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1395,Z5871,Z1395,Z1395⟩,⟨(R u109 Z2411 109),Z7695,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3619⟩,⟨⟨(R u103 Z344 103),Z5312,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1737,Z6846,Z1737,Z1737⟩,⟨(R u49 Z2577 49),(R Z7816 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3866⟩,⟨⟨(R Z693 u16 16),Z5536,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1966,Z7013,Z1966,Z1966⟩,(R u103 Z2833 103),Z4296⟩,⟨⟨Z1017,Z5708,Z1017,Z1017⟩,⟨Z2219,(R Z7361 u64 64),Z2219,Z2219⟩,(R u94 Z3199 94),Z4587⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5176 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1444,Z6731,Z1444,Z1444⟩,⟨(R u80 Z2470 80),(R Z7733 u99 99),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3672⟩,⟨⟨(R u65 Z441 65),(R (R Z5412 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1821,Z6863,Z1821,Z1821⟩,(R Z2649 u60 60),Z4124⟩,⟨⟨(R u80 Z813 80),Z5575,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z7106 u64 64),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,Z2877,Z4380⟩,⟨⟨(R u24 Z1107 24),Z5745,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u12 Z2255 12),(R Z7492 u99 99),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3299,(R (R (R Z4663 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z5209,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R Z6763 u64 64),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u113 Z2508 113),(R Z7758 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩,⟨⟨(R u12 Z519 12),Z5458,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1837,Z6901,Z1837,Z1837⟩,(R u49 Z2693 49),(R Z4162 u106 106)⟩,⟨⟨Z933,Z5612,Z933,Z933⟩,⟨(R u103 Z2061 103),(R Z7162 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R Z2969 u60 60),Z4451⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R Z5798 u106 106),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u109 Z2315 109),Z7542,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3341,(R (R Z4711 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5101,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1328 u30 30),(R (R (R Z5851 u60 60) u106 106) u124 124),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2364 109),Z7605,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3498⟩,⟨⟨Z291,Z5283,Z291,Z291⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6815,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7792 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3818⟩,⟨⟨(R u12 Z575 12),Z5504,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1924,Z6987,Z1924,Z1924⟩,Z2785,Z4231⟩,⟨⟨Z997,(R (R Z5650 u60 60) u124 124),Z997,Z997⟩,⟨Z2158,Z7269,Z2158,Z2158⟩,(R Z3046 u124 124),Z4547⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5145 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1408 u89 89) u95 95),(R Z6573 u99 99),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u109 Z2421 109),(R Z7703 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3641⟩,⟨⟨(R u8 Z354 8),(R (R Z5337 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1759 u106 106),(R Z6850 u99 99),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2587 49),Z7824,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3875⟩,⟨⟨(R u80 Z710 80),Z5542,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1971,Z7020,Z1971,Z1971⟩,(R u24 Z2844 24),Z4328⟩,⟨⟨Z1024,Z5719,Z1024,Z1024⟩,⟨(R Z2236 u99 99),Z7370,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R Z3233 u64 64),Z4608⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5180 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6741,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u80 Z2476 80),(R (R Z7740 u64 64) u99 99),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3689⟩,⟨⟨(R u12 Z471 12),(R (R Z5428 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1825,(R Z6868 u64 64),Z1825,Z1825⟩,(R Z2653 u60 60),Z4131⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5581 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z2030,(R Z7136 u64 64),Z2030,Z2030⟩,(R Z2890 u88 88),Z4399⟩,⟨⟨Z1140,(R (R Z5751 u60 60) u124 124),Z1140,Z1140⟩,⟨(R (R Z2290 u76 76) u106 106),Z7516,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3310,(R Z4671 u106 106)⟩⟩,⟨⟨⟨Z183,Z5218,Z183,Z183⟩,⟨(R u94 Z1552 94),Z6772,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u113 Z2512 113),(R Z7767 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3741⟩,⟨⟨Z551,Z5463,Z551,Z551⟩,⟨Z1858,Z6910,Z1858,Z1858⟩,Z2749,Z4171⟩,⟨⟨Z959,Z5619,Z959,Z959⟩,⟨Z2068,Z7180,Z2068,Z2068⟩,(R (R Z2995 u106 106) u124 124),(R (R Z4459 u60 60) u124 124)⟩,⟨⟨(R u24 Z1208 24),Z5805,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7547,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3451,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5113,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1357 u89 89),Z5859,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u45 Z2383 45),(R Z7617 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3566⟩,⟨⟨(R Z296 u72 72),(R Z5297 u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6831,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z7797,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3825⟩,⟨⟨(R u12 Z585 12),Z5508,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1943,Z6996,Z1943,Z1943⟩,(R Z2810 u39 39),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R u24 Z1001 24),(R (R Z5677 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2198,(R Z7286 u64 64),Z2198,Z2198⟩,(R Z3050 u124 124),Z4555⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5158 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1413,Z6715,Z1413,Z1413⟩,⟨Z2435,Z7709,Z2435,Z2435⟩,Z3649⟩,⟨⟨(R u8 Z360 8),(R (R Z5370 u60 60) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1763 u106 106),(R Z6854 u99 99),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2591 49),(R Z7841 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3879⟩,⟨⟨(R Z745 u16 16),(R Z5566 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1975,Z7045,Z1975,Z1975⟩,(R u24 Z2853 24),Z4356⟩,⟨⟨Z1035,(R Z5734 u106 106),Z1035,Z1035⟩,⟨(R Z2240 u99 99),Z7381,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3245,Z4619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5188,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1476 29),Z6750,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2481 80),Z7744,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3707⟩,⟨⟨Z484,(R Z5436 u106 106),Z484,Z484⟩,⟨Z1829,(R Z6877 u64 64),Z1829,Z1829⟩,Z2673,Z4138⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5586,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u8 Z2046 8),(R Z7143 u99 99),(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u49 Z2895 49),Z4415⟩,⟨⟨(R u24 Z1154 24),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2297 45),(R Z7532 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3315 u124 124),(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5224,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1557 29),(R Z6797 u99 99),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),(R Z7772 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3762⟩,⟨⟨Z557,Z5480,Z557,Z557⟩,⟨Z1864,Z6925,Z1864,Z1864⟩,Z2762,(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z971,(R Z5633 u106 106),Z971,Z971⟩,⟨Z2083,Z7238,Z2083,Z2083⟩,Z3011,(R (R Z4503 u60 60) u124 124)⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5814 u60 60) u124 124),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u45 Z2332 45),(R Z7560 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456,(R (R Z4724 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5075,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u45 Z2337 45),Z7585,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5246,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u29 Z1569 29),Z6803,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),(R Z7778 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3771⟩,⟨⟨(R Z562 u76 76),(R Z5493 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1869 u99 99),Z6952,(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z2773,Z4196⟩,⟨⟨(R u24 Z990 24),Z5638,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z2128 109),Z7255,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3037,(R Z4527 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z5124 u60 60) u124 124),Z35,Z35⟩,⟨Z1380,Z5868,Z1380,Z1380⟩,⟨(R u45 Z2398 45),Z7689,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3615⟩,⟨⟨(R u8 Z308 8),Z5309,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1733,Z6840,Z1733,Z1733⟩,⟨(R u113 Z2556 113),(R Z7807 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3853⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5529 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1950,(R (R Z7008 u64 64) u99 99),Z1950,Z1950⟩,(R u103 Z2823 103),Z4254⟩,⟨⟨(R u24 Z1007 24),Z5700,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2212,Z7346,Z2212,Z2212⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4580 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5173 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u12 Z1430 12),Z6726,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7727,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3656⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1818,Z6860,Z1818,Z1818⟩,(R u113 Z2614 113),Z3885⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R Z5571 u106 106),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u103 Z2023 103),(R Z7067 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2868,Z4362⟩,⟨⟨(R Z1041 u88 88),Z5741,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u12 Z2249 12),(R Z7396 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3293,(R Z4659 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5194,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z6757,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u49 Z2502 49),Z7752,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3719⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5442,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1834,Z6893,Z1834,Z1834⟩,(R Z2680 u124 124),Z4151⟩,⟨⟨Z907,Z5606,Z907,Z907⟩,⟨(R u103 Z2057 103),Z7152,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2952,(R Z4442 u106 106)⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R Z5787 u60 60) u124 124),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨(R u45 Z2312 45),Z7539,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3335,(R (R Z4699 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1321,(R Z5848 u106 106),Z1321,Z1321⟩,⟨(R u109 Z2358 109),(R Z7598 u99 99),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3491⟩,⟨⟨(R u8 Z262 8),(R (R Z5274 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u94 Z1645 94),Z6810,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2527 49),(R (R Z7786 u64 64) u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3810⟩,⟨⟨(R u12 Z569 12),(R (R Z5500 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u109 Z1905 109),(R Z6970 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2781,Z4220⟩,⟨⟨(R u24 Z994 24),(R (R Z5647 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2152,(R (R Z7264 u64 64) u99 99),Z2152,Z2152⟩,Z3043,(R (R Z4542 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5138,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1396,(R (R Z5872 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2412 109),(R Z7696 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3620⟩,⟨⟨(R u103 Z345 103),Z5316,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1750,(R Z6847 u64 64),Z1750,Z1750⟩,⟨(R u49 Z2578 49),(R Z7817 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3868⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5539 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1967,(R Z7015 u64 64),Z1967,Z1967⟩,Z2835,(R (R Z4304 u60 60) u124 124)⟩,⟨⟨Z1018,Z5713,Z1018,Z1018⟩,⟨Z2222,(R Z7362 u99 99),Z2222,Z2222⟩,(R Z3205 u125 125),Z4588⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5177 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1450,Z6734,Z1450,Z1450⟩,⟨(R u80 Z2471 80),(R Z7734 u99 99),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3674⟩,⟨⟨(R u65 Z447 65),(R (R Z5415 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1822,Z6864,Z1822,Z1822⟩,(R Z2650 u60 60),Z4126⟩,⟨⟨(R u80 Z819 80),Z5576,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u103 Z2027 103),Z7118,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2880,Z4384⟩,⟨⟨(R u24 Z1108 24),(R (R Z5747 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u12 Z2257 12),Z7493,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3300,(R (R (R Z4664 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z5211,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z6768,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R u113 Z2509 113),Z7760,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩,⟨⟨(R u12 Z522 12),Z5459,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1838,Z6903,Z1838,Z1838⟩,(R u113 Z2708 113),(R Z4163 u106 106)⟩,⟨⟨Z934,(R (R Z5614 u60 60) u124 124),Z934,Z934⟩,⟨(R u103 Z2062 103),(R Z7166 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R Z2970 u60 60),Z4452⟩,⟨⟨(R u24 Z1203 24),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2318 109),Z7543,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3412,(R (R Z4712 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5108 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1330 u30 30),Z5855,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2365 109),Z7606,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3500⟩,⟨⟨Z293,(R Z5294 u106 106),Z293,Z293⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6817 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7793 u64 64) u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3821⟩,⟨⟨(R u12 Z579 12),Z5505,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1936,(R Z6991 u64 64),Z1936,Z1936⟩,Z2787,Z4239⟩,⟨⟨Z998,(R (R Z5651 u60 60) u124 124),Z998,Z998⟩,⟨Z2159,(R Z7271 u64 64),Z2159,Z2159⟩,(R Z3047 u124 124),Z4548⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5150 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R Z6599 u64 64) u99 99),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7704 u64 64) u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3642⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z5345 u106 106),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1760 u106 106),(R Z6851 u99 99),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2588 49),(R Z7826 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3876⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z5547,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨Z1972,(R Z7021 u64 64),Z1972,Z1972⟩,(R u24 Z2847 24),Z4336⟩,⟨⟨Z1025,Z5720,Z1025,Z1025⟩,⟨(R Z2237 u99 99),Z7372,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R Z3234 u64 64),(R (R Z4611 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5182,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6745,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u80 Z2477 80),Z7741,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3690⟩,⟨⟨(R u12 Z472 12),Z5430,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1826,Z6872,Z1826,Z1826⟩,Z2661,Z4132⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5582,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u8 Z2043 8),(R Z7137 u99 99),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R Z2891 u88 88),Z4408⟩,⟨⟨(R u94 Z1141 94),Z5752,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7521 u64 64),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R Z3311 u124 124),(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5219 u60 60) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1554 29),(R Z6778 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R Z7769 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩,⟨⟨Z554,(R (R Z5470 u60 60) u124 124),Z554,Z554⟩,⟨Z1859,Z6912,Z1859,Z1859⟩,Z2750,Z4176⟩,⟨⟨Z960,Z5621,Z960,Z960⟩,⟨Z2070,Z7181,Z2070,Z2070⟩,(R (R Z2996 u106 106) u124 124),Z4463⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),Z5809,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2329,Z7550,Z2329,Z2329⟩,Z3452,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5114,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1360,(R (R Z5860 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2385 45),(R Z7622 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3575⟩,⟨⟨(R Z297 u72 72),(R (R Z5300 u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6832,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z7798,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3829⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5510,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1945,Z6999,Z1945,Z1945⟩,(R u103 Z2816 103),Z4247⟩,⟨⟨(R u24 Z1002 24),(R Z5689 u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2199,(R Z7291 u64 64),Z2199,Z2199⟩,(R u45 (R u29 Z3115 29) 45),(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5161,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u12 Z1416 12),Z6721,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2456 u64 64),(R Z7711 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3651⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z5375 u106 106),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1786 u39 39),(R (R Z6855 u64 64) u99 99),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2602 113),(R Z7842 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3880⟩,⟨⟨(R Z746 u16 16),(R Z5567 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1976,Z7057,Z1976,Z1976⟩,(R u24 Z2856 24),(R (R Z4357 u60 60) u124 124)⟩,⟨⟨(R Z1036 u88 88),(R (R (R Z5735 u60 60) u106 106) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2241 u99 99),(R Z7382 u64 64),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R (R Z3260 u95 95) u125 125),Z4620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5189,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u29 Z1483 29) u30 30),Z6751,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨Z2482,Z7745,Z2482,Z2482⟩,Z3708⟩,⟨⟨(R Z506 u76 76),Z5438,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1830,Z6878,Z1830,Z1830⟩,(R Z2675 u124 124),Z4139⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5595 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u8 Z2048 8),(R (R Z7144 u64 64) u99 99),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u113 Z2921 113),Z4416⟩,⟨⟨(R u24 Z1155 24),(R Z5773 u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2299 45),(R Z7533 u99 99),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3316 u124 124),(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z5232 u60 60) u124 124),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u29 Z1565 29),Z6798,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R Z7774 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩,⟨⟨Z558,(R Z5488 u106 106),Z558,Z558⟩,⟨(R Z1865 u99 99),Z6930,(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2763,Z4183⟩,⟨⟨Z985,(R Z5634 u106 106),Z985,Z985⟩,⟨(R u45 Z2084 45),(R Z7239 u99 99),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3016,(R (R Z4504 u60 60) u124 124)⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5815 u60 60) u124 124),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u45 Z2333 45),(R Z7563 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458,(R (R Z4727 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5081 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5842 u106 106),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u45 Z2338 45),(R Z7587 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3467⟩,⟨⟨Z247,(R (R Z5255 u60 60) u124 124),Z247,Z247⟩,⟨Z1606,(R Z6805 u64 64),Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z7780 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3793⟩,⟨⟨(R Z563 u76 76),Z5495,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1870,Z6954,Z1870,Z1870⟩,Z2774,Z4200⟩,⟨⟨Z991,(R (R Z5640 u60 60) u124 124),Z991,Z991⟩,⟨(R Z2133 u106 106),(R Z7256 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3038,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5125,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1383,(R (R Z5869 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2409 109),Z7690,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3616⟩,⟨⟨(R u103 Z341 103),(R (R Z5310 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1735,Z6841,Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R Z7811 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3854⟩,⟨⟨Z671,Z5532,Z671,Z671⟩,⟨Z1956,Z7009,Z1956,Z1956⟩,(R u103 Z2827 103),Z4262⟩,⟨⟨(R u24 Z1008 24),(R (R Z5702 u60 60) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2215,(R Z7352 u64 64),Z2215,Z2215⟩,(R Z3183 u30 30),Z4583⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5174 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1440,Z6728,Z1440,Z1440⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7729 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3661⟩,⟨⟨(R u1 Z408 1),Z5404,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1819,Z6861,Z1819,Z1819⟩,(R u113 Z2616 113),Z3886⟩,⟨⟨(R u80 Z806 80),Z5573,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z7087,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,Z2871,Z4364⟩,⟨⟨Z1095,Z5742,Z1095,Z1095⟩,⟨(R u12 Z2251 12),(R Z7397 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3294,(R Z4660 u106 106)⟩⟩,⟨⟨⟨Z141,Z5197,Z141,Z141⟩,⟨(R u94 (R u93 Z1531 93) 94),Z6759,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u49 Z2505 49),(R Z7753 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3721⟩,⟨⟨Z512,(R (R Z5451 u60 60) u124 124),Z512,Z512⟩,⟨Z1835,Z6894,Z1835,Z1835⟩,Z2681,Z4152⟩,⟨⟨Z920,Z5607,Z920,Z920⟩,⟨(R u103 Z2058 103),Z7156,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2963,(R Z4443 u106 106)⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),Z5788,(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨(R u109 Z2313 109),Z7540,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3337,(R (R Z4700 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5099 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1322,(R Z5849 u106 106),Z1322,Z1322⟩,⟨(R u109 Z2359 109),(R Z7599 u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3493⟩,⟨⟨(R u8 Z263 8),Z5281,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u94 (R u80 Z1648 80) 94),Z6811,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,⟨(R u49 Z2528 49),(R Z7788 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3811⟩,⟨⟨(R u12 Z573 12),Z5501,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6982,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2782,(R Z4227 u106 106)⟩,⟨⟨(R u24 Z995 24),Z5648,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2156,Z7265,Z2156,Z2156⟩,Z3044,(R (R Z4543 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5139,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1406,(R Z5993 u99 99),Z1406,Z1406⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7697 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3632⟩,⟨⟨(R u103 Z346 103),(R (R Z5324 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1751,(R Z6848 u99 99),Z1751,Z1751⟩,⟨(R u49 Z2579 49),Z7821,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3873⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5540,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1968,Z7016,Z1968,Z1968⟩,Z2840,Z4306⟩,⟨⟨Z1019,(R (R Z5714 u60 60) u124 124),Z1019,Z1019⟩,⟨Z2225,(R Z7368 u99 99),Z2225,Z2225⟩,Z3211,(R Z4595 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5178,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6739 u99 99),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2473,(R Z7735 u99 99),Z2473,Z2473⟩,Z3675⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5420,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1823,Z6865,Z1823,Z1823⟩,Z2651,Z4128⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5578 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z7120,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,Z2883,Z4388⟩,⟨⟨(R u24 Z1111 24),Z5748,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u12 Z2260 12),Z7495,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3304,(R Z4667 u106 106)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5213,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z6770 u99 99),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R u113 Z2510 113),(R Z7762 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3737⟩,⟨⟨Z538,(R (R Z5461 u60 60) u124 124),Z538,Z538⟩,⟨Z1840,Z6906,Z1840,Z1840⟩,Z2734,(R Z4164 u106 106)⟩,⟨⟨Z957,Z5616,Z957,Z957⟩,⟨(R u103 Z2064 103),(R Z7172 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R Z2972 u60 60),(R (R Z4457 u60 60) u124 124)⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),Z5803,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2319 109),Z7544,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3427,Z4715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5109,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1345 94),(R (R Z5857 u60 60) u124 124),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2381 u106 106),(R Z7611 u64 64),(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3505⟩,⟨⟨(R Z294 u72 72),(R (R (R Z5295 u60 60) u106 106) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6829,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z7795 u64 64) u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3823⟩,⟨⟨(R u12 Z580 12),(R (R Z5506 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1937,Z6993,Z1937,Z1937⟩,Z2796,Z4240⟩,⟨⟨Z999,(R (R Z5660 u60 60) u124 124),Z999,Z999⟩,⟨Z2189,(R Z7277 u64 64),Z2189,Z2189⟩,(R Z3048 u124 124),Z4551⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5154 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1410 u89 89),Z6713,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7705,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3644⟩,⟨⟨(R u8 Z357 8),(R (R Z5349 u60 60) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1761,(R Z6852 u99 99),Z1761,Z1761⟩,⟨(R u49 Z2589 49),Z7828,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3877⟩,⟨⟨(R u94 (R u80 Z713 80) 94),(R (R Z5548 u60 60) u124 124),(R u94 (R u80 Z713 80) 94),(R u94 (R u80 Z713 80) 94)⟩,⟨Z1973,(R Z7026 u64 64),Z1973,Z1973⟩,(R u24 Z2850 24),(R Z4342 u106 106)⟩,⟨⟨Z1030,(R (R Z5722 u60 60) u124 124),Z1030,Z1030⟩,⟨Z2238,Z7375,Z2238,Z2238⟩,(R Z3235 u64 64),(R (R Z4612 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5184 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1473 29),(R Z6747 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u80 Z2479 80),Z7742,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3694⟩,⟨⟨(R u12 Z475 12),Z5432,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1827,(R Z6873 u64 64),Z1827,Z1827⟩,Z2667,Z4135⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5584 u60 60) u124 124),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z2044,(R Z7138 u99 99),Z2044,Z2044⟩,(R Z2892 u88 88),(R (R Z4411 u60 60) u124 124)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R (R Z5758 u60 60) u124 124),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7523,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R Z3312 u124 124),Z4679⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5220,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1555 29),Z6793,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R Z7770 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨Z555,(R Z5474 u106 106),Z555,Z555⟩,⟨Z1860,(R Z6916 u64 64),Z1860,Z1860⟩,Z2754,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z962,(R (R Z5622 u60 60) u124 124),Z962,Z962⟩,⟨Z2073,(R Z7187 u64 64),Z2073,Z2073⟩,(R (R Z2998 u106 106) u124 124),Z4467⟩,⟨⟨(R u24 Z1210 24),(R (R Z5811 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z2330 45),(R Z7551 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3454,(R (R Z4722 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5117,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1368,(R (R Z5861 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u45 Z2386 45),(R Z7626 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3589⟩,⟨⟨(R Z299 u72 72),(R (R Z5304 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6833,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z7800,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5516,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1946,(R Z7000 u64 64),Z1946,Z1946⟩,(R u103 Z2819 103),Z4248⟩,⟨⟨Z1003,(R (R (R Z5690 u60 60) u106 106) u124 124),Z1003,Z1003⟩,⟨Z2209,Z7312,Z2209,Z2209⟩,(R u45 (R u29 Z3121 29) 45),Z4575⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5162 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u12 Z1419 12),(R Z6722 u99 99),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2457 u16 16),Z7715,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3652⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5376,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1788 u39 39),Z6856,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R Z7845 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3881⟩,⟨⟨(R Z747 u16 16),(R Z5568 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z2011 103),(R Z7059 u99 99),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u24 Z2859 24),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R Z1037 u88 88),Z5738,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2242,(R Z7387 u64 64),Z2242,Z2242⟩,(R (R Z3261 u95 95) u125 125),(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5190 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z6753,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u49 Z2492 49),(R Z7747 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3710⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5439,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1831,(R Z6880 u64 64),Z1831,Z1831⟩,(R Z2676 u124 124),Z4144⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u8 Z2049 8),Z7145,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u113 Z2927 113),Z4419⟩,⟨⟨(R u24 Z1158 24),(R (R Z5780 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2302 45),(R Z7534 u99 99),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3328,Z4687⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z5234,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u29 Z1566 29),Z6799,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2520 113),(R (R Z7775 u64 64) u99 99),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3764⟩,⟨⟨(R Z559 u76 76),(R Z5490 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1866 u99 99),(R Z6931 u64 64),(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2764,Z4184⟩,⟨⟨Z986,(R (R (R Z5635 u60 60) u106 106) u124 124),Z986,Z986⟩,⟨Z2107,Z7240,Z2107,Z2107⟩,Z3017,Z4507⟩,⟨⟨(R u24 Z1216 24),Z5816,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u45 Z2334 45),(R Z7565 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460,(R (R Z4728 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20264 ok20264)
