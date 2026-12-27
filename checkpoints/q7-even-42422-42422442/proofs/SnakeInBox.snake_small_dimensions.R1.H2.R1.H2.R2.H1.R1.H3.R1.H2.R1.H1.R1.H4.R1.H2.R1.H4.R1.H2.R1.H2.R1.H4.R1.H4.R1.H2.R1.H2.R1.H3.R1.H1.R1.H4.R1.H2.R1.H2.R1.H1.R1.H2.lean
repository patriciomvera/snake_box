import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s30750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144046259834699888) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 1135012670757371948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709622509769) (lf 137998239301646) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 1044913185855504398) (lf 2072701) (lf 2072701))) (node (node (lf 900812293645844612) (lf 963875883843239964) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 94905178124558540946620442) (lf 12886393012) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348688) (lf 1107975678689460260) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 1153052356557783062) (lf 3522845) (lf 3522845))) (node (node (lf 99516339626117) (lf 963869286907691038) (lf 99516339626117) (lf 99516339626117)) (node (lf 98531217821732469624815622) (lf 1008923976489762902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1130537660177088582) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 118753161936944) (lf 3252619) (lf 3252619))) (node (node (lf 1581213) (lf 112162401222732) (lf 1581213) (lf 1581213)) (node (lf 14430150867) (lf 9372026971011221946454) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 972852292208951304) (lf 62129454063665) (lf 62129454063665)) (lf 13087637548))) (node (node (node (lf 1089541) (lf 9371657643955939688476) (lf 1089541) (lf 1089541)) (node (lf 61026049810447) (lf 9298122878036193493036) (lf 61026049810447) (lf 61026049810447)) (node (lf 1810587) (lf 1130494775867523092) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 8560027921910960783380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11610988683) (lf 123155772080156) (lf 11610988683) (lf 11610988683)) (node (lf 9224227824150015983770) (lf 13423247432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 1098969578946330662) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 140748494602276) (lf 3457325) (lf 3457325))) (node (node (lf 100615985488019) (lf 12886196254) (lf 100615985488019) (lf 100615985488019)) (node (lf 44535120453641) (lf 14362869846) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925323) (lf 17181925456) (lf 1925323) (lf 1925323)) (node (lf 3506559) (lf 108857020432452) (lf 3506559) (lf 3506559))) (node (node (lf 1315106069256880132) (lf 918844286421270600) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 134704738771093) (lf 891797947497889800) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 738667309266403340) (lf 2007157) (lf 2007157)) (lf 1597620))) (node (node (node (lf 11074183301) (lf 8855211860285916020764) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 12215238702) (lf 1466419) (lf 1466419)) (node (lf 8389369941) (lf 738675561106538518) (lf 8389369941) (lf 8389369941)) (node (lf 1157564758318907584) (lf 1153049057888632852) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 25840603750407) (lf 900812295054622750) (lf 25840603750407) (lf 25840603750407)) (node (lf 4228243487) (lf 1135024765922148438) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 130852286480432) (lf 7047258149) (lf 7047258149)) (node (lf 3211591) (lf 972867685371740196) (lf 3211591) (lf 3211591))) (node (node (lf 729111) (lf 131951999451166) (lf 729111) (lf 729111)) (node (lf 128106595147913) (lf 7822338331533634011208) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980418733) (lf 140754334695542) (lf 16980418733) (lf 16980418733)) (node (lf 1144021518205829148) (lf 1044943972181082182) (lf 1144021518205829148) (lf 1144021518205829148))) (node (node (lf 1324114368157466630) (lf 17047027838) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 135804250415315) (lf 698136016963354636) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523800679) (lf 8560262104693537964044) (lf 8523800679) (lf 8523800679)) (lf 116561320345684))) (node (node (node (lf 13355786375) (lf 12080873500) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319459988) (lf 112161863598126) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510338135) (lf 1107970730551590934) (lf 6510338135) (lf 6510338135)) (node (lf 3227913) (lf 1071939182068629526) (lf 3227913) (lf 3227913))) (node (node (lf 9530605704) (lf 8855211861385427648542) (lf 9530605704) (lf 9530605704)) (node (lf 565315) (lf 963880283634581576) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 138004682096708) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 972868784883269670) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020038606860) (lf 954857690277511212) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535388872717) (lf 131955623329876) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 747672309497905160) (lf 132507192090799) (lf 132507192090799)) (node (lf 12886278307) (lf 8781695132953935151192) (lf 12886278307) (lf 12886278307))) (node (node (lf 92919941079177) (lf 963869287847215148) (lf 92919941079177) (lf 92919941079177)) (node (lf 53332287348821) (lf 1044920335097200652) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913385) (lf 9076536752677232869390) (lf 7986913385) (lf 7986913385)) (lf 1080976073842098252)))) (node (node (node (node (lf 1138821) (lf 6420178592157042720796) (lf 1138821) (lf 1138821)) (node (lf 11068316686594672508940) (lf 112161729380396) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 123159866687700) (lf 137998239399950) (lf 123159866687700) (lf 123159866687700)) (node (lf 17249050869) (lf 1153040261392826382) (lf 17249050869) (lf 17249050869))) (node (node (lf 13624254603) (lf 7527172387765978988572) (lf 13624254603) (lf 13624254603)) (node (lf 1548443) (lf 123157517598816) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 91269867536422) (lf 17248821471) (lf 17248821471)) (node (lf 3490079) (lf 747687703466000420) (lf 3490079) (lf 3490079))) (node (node (lf 810733704834072708) (lf 1144013272002838558) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1035945575462789314) (lf 1135030263614505056) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789404841) (lf 140754334302278) (lf 132506789404841) (lf 132506789404841)) (node (lf 3187075) (lf 17180426288) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 123157517500512) (lf 303139) (lf 303139)) (node (lf 14430134419) (lf 698136016694919176) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 1153040260990173192) (lf 16175194345) (lf 16175194345)) (lf 918841538044854318))) (node (node (node (lf 4630585349) (lf 918826693429919772) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 100067639148590) (lf 131403384971407) (lf 131403384971407)) (node (lf 1826971) (lf 137998641954836) (lf 1826971) (lf 1826971)) (node (lf 141304359002353) (lf 140747420860436) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11610988677) (lf 9298113862040845713436) (lf 11610988677) (lf 11610988677)) (node (lf 8389107741) (lf 963882482523619404) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 140748629696550) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 1044925280483311652) (lf 3359035) (lf 3359035))) (node (node (lf 118209782145159) (lf 1135012669817847838) (lf 118209782145159) (lf 118209782145159)) (node (lf 48933703852101) (lf 17047224446) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175161549) (lf 1130538760896692312) (lf 16175161549) (lf 16175161549)) (node (lf 107213659275292) (lf 140750776483908) (lf 107213659275292) (lf 107213659275292))) (node (node (lf 125906229469349) (lf 1008916278968844360) (lf 125906229469349) (lf 125906229469349)) (node (lf 1098997070630109332) (lf 972862740790706184) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 134706483601589) (lf 8560027917512914272268) (lf 134706483601589) (lf 134706483601589)) (lf 139651064430718))) (node (node (node (lf 1543577607) (lf 864786796436111388) (lf 1543577607) (lf 1543577607)) (node (lf 12282388627) (lf 1080963977804906542) (lf 12282388627) (lf 12282388627)) (node (lf 8389369885) (lf 85222218039318) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 7305649325995941199894) (lf 3219847) (lf 3219847))) (node (node (lf 1215997190170861578) (lf 1080956280149770270) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12953575599) (lf 1144037462735044704) (lf 12953575599) (lf 12953575599)) (node (lf 1908965) (lf 135250333057072) (lf 1908965) (lf 1908965)) (node (lf 3457357) (lf 1107975676206120996) (lf 3457357) (lf 3457357))) (node (node (lf 729097) (lf 9371900839435329765406) (lf 729097) (lf 729097)) (node (lf 127556839325832) (lf 131954818023496) (lf 127556839325832) (lf 127556839325832)) (node (lf 1135039063198040236) (lf 666607516205088776) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 10603749406) (lf 1153040265150922822) (lf 10603749406) (lf 10603749406))) (node (node (lf 127005338443943) (lf 1135030262674980960) (lf 127005338443943) (lf 127005338443943)) (node (lf 122610110881943) (lf 738675560435449868) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310421687) (lf 6051207674188580175886) (lf 140204310421687) (lf 140204310421687)) (lf 139651064529022))) (node (node (node (lf 11208417415) (lf 1144013271868620828) (lf 11208417415) (lf 11208417415)) (node (lf 105015642742935) (lf 117659421818926) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054815) (lf 90170355744804) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 1044917583901917206) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 819750800296624158) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 963882482657837132) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 138005219033156) (lf 6912794663) (lf 6912794663)) (node (lf 3490145) (lf 7969885243834116915238) (lf 3490145) (lf 3490145))) (node (node (lf 1302559) (lf 100067236446254) (lf 1302559) (lf 1302559)) (node (lf 120960038027404) (lf 131956428636256) (lf 120960038027404) (lf 120960038027404)) (node (lf 140203773485231) (lf 74771354484744) (lf 140203773485231) (lf 140203773485231)) (node (lf 1597608) (lf 1153052360986968152) (lf 1597608) (lf 1597608))) (node (node (lf 92919873962120) (lf 1144013272942362668) (lf 92919873962120) (lf 92919873962120)) (node (lf 6510288983) (lf 1130537656284774412) (lf 6510288983) (lf 6510288983)) (node (lf 974937) (lf 972855590743572494) (lf 974937) (lf 974937)) (lf 14362894422)))) (node (node (node (node (lf 1138823) (lf 7379409283991684235292) (lf 1138823) (lf 1138823)) (node (lf 11611185293) (lf 116559775957036) (lf 11611185293) (lf 11611185293)) (node (lf 778333) (lf 1071941932995690510) (lf 778333) (lf 778333)) (node (lf 14093884496544902529118) (lf 675621313334919188) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1155085) (lf 112160655638556) (lf 1155085) (lf 1155085)) (node (lf 1564827) (lf 1573044) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 91269867634726) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 90164517273636) (lf 3309861) (lf 3309861))) (node (node (lf 7822230220957683957892) (lf 954863187164561438) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1035945575395639430) (lf 963880284305670216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789159081) (lf 138004279394384) (lf 132506789159081) (lf 132506789159081)) (node (lf 3416479) (lf 140750776483888) (lf 3416479) (lf 3416479))) (node (node (lf 1351843) (lf 112163072311372) (lf 1351843) (lf 1351843)) (node (lf 48933972254741) (lf 698140414741495816) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541480) (lf 1152999579327774732) (lf 140753663541480) (lf 140753663541480)) (lf 1080971124630487086))) (node (node (node (lf 2483200005) (lf 1134999475544096796) (lf 2483200005) (lf 2483200005)) (node (lf 1071952929991475342) (lf 12081020974) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056395) (lf 137998642053140) (lf 2056395) (lf 2056395)) (node (lf 141304358904001) (lf 1044916484390289428) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 13758734477) (lf 9371909845535072895004) (lf 13758734477) (lf 13758734477)) (node (lf 16980123837) (lf 14228553812) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 108862053597232) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 140748494766116) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 7822338308443889827870) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 48933166948361) (lf 1144030866470584404) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772262573) (lf 1130534363923857512) (lf 15772262573) (lf 15772262573)) (node (lf 100066498150428) (lf 17180524612) (lf 100066498150428) (lf 100066498150428))) (node (node (lf 8412526040113757855906) (lf 954875282463555660) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 65426915254343) (lf 1071941932593037320) (lf 65426915254343) (lf 65426915254343)) (node (lf 134705544077493) (lf 891789696731480076) (lf 134705544077493) (lf 134705544077493)) (lf 1597622))) (node (node (node (lf 2617368583) (lf 7822203199355556839452) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573477) (lf 12886327342) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101304989) (lf 85222218137622) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 9076536757075279380502) (lf 3350935) (lf 3350935))) (node (node (lf 10671480967) (lf 810742501530239006) (lf 10671480967) (lf 10671480967)) (node (lf 17114325175) (lf 1573046) (lf 17114325175) (lf 17114325175)) (node (lf 1876133) (lf 138001997414468) (lf 1876133) (lf 1876133)) (node (lf 3342673) (lf 8781695104366632828964) (lf 3342673) (lf 3342673))) (node (node (lf 1286299) (lf 9298239963929923944478) (lf 1286299) (lf 1286299)) (node (lf 7181279307) (lf 139651667968076) (lf 7181279307) (lf 7181279307)) (node (lf 1135039062795190444) (lf 1153002877594271752) (lf 1135039062795190444) (lf 1135039062795190444)) (node (lf 1135014319085289502) (lf 1044953867785797712) (lf 1135014319085289502) (lf 1135014319085289502))) (node (node (lf 100617059360903) (lf 95669054717996) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804116066455) (lf 137998104920076) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 6125057700878335901710) (lf 140204310192311) (lf 140204310192311)) (lf 13423370312))) (node (node (node (lf 1122313) (lf 12215091228) (lf 1122313) (lf 1122313)) (node (lf 1107989974220161190) (lf 139649654702126) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587351) (lf 90170356006948) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 1153030366324899862) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 7822203200455068467230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55531042086981) (lf 14362787926) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 138001997496390) (lf 15638257831) (lf 15638257831)) (node (lf 3211625) (lf 1044926379995037734) (lf 3211625) (lf 3211625))) (node (node (lf 10671546511) (lf 1135002774884286510) (lf 10671546511) (lf 10671546511)) (node (lf 62128917192777) (lf 139654083887216) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 74772159954952) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 123158389915744) (lf 1153052362060709992) (lf 123158389915744) (lf 123158389915744))) (node (node (lf 127554691563656) (lf 963870387358842924) (lf 127554691563656) (lf 127554691563656)) (node (lf 6510288981) (lf 698140415144149006) (lf 6510288981) (lf 6510288981)) (node (lf 860249) (lf 972855590743736334) (lf 860249) (lf 860249)) (lf 16913031292)))) (node (node (node (node (lf 1204363) (lf 7895918118056491204636) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 138550008840236) (lf 26941189316623) (lf 26941189316623)) (node (lf 1827037) (lf 698140415546802196) (lf 1827037) (lf 1827037)) (node (lf 141304358953183) (lf 6125057704176870785044) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 42334217805837) (lf 9298077833243826683932) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056371) (lf 131954281709680) (lf 2056371) (lf 2056371)) (node (lf 843811) (lf 1044926383417786406) (lf 843811) (lf 843811)) (node (lf 3227943) (lf 1044925280483147812) (lf 3227943) (lf 3227943))) (node (node (lf 5838659603) (lf 1135007172259708958) (lf 5838659603) (lf 5838659603)) (node (lf 57729259987013) (lf 1080976073640771660) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 138005084799056) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359103) (lf 1071975465952673840) (lf 3359103) (lf 3359103))) (node (node (lf 1351717) (lf 123158188589152) (lf 1351717) (lf 1351717)) (node (lf 102762974726248130400518164) (lf 85221278351368) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 7969669056758351577100) (lf 16577880275) (lf 16577880275)) (lf 12886376611))) (node (node (node (lf 10000343173) (lf 864785696924467228) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688749) (lf 1135006073821823022) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510321749) (lf 1130531059751780372) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 972858889278717972) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 112711552966797) (lf 9372080982320913285148) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992669) (lf 16912908412) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 118757658394672) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 8781541981979301953572) (lf 3227973) (lf 3227973))) (node (node (lf 188437) (lf 9371864810638310735902) (lf 188437) (lf 188437)) (node (lf 57729796874249) (lf 1135030264285593696) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980517069) (lf 1108016360619688046) (lf 16980517069) (lf 16980517069)) (node (lf 10469531676) (lf 140753058463812) (lf 10469531676) (lf 10469531676))) (node (node (lf 1368103) (lf 1144026466813460556) (lf 1368103) (lf 1368103)) (node (lf 65426780905495) (lf 1107970729612066824) (lf 65426780905495) (lf 65426780905495)) (node (lf 1103514964915290292) (lf 8560181039900245147660) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 1572899))) (node (node (node (lf 4765048839) (lf 9371729701549977747484) (lf 4765048839) (lf 4765048839)) (node (lf 1098981675319574692) (lf 1135012670891589678) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980353229) (lf 1130531059885998102) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 747680006884605974) (lf 3514795) (lf 3514795))) (node (node (lf 9597722761) (lf 7527046288075924013086) (lf 9597722761) (lf 9597722761)) (node (lf 9371810785588483047582) (lf 131954281726064) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986815079) (lf 138003205521476) (lf 7986815079) (lf 7986815079)) (node (lf 3359063) (lf 972868784883105830) (lf 3359063) (lf 3359063))) (node (node (lf 1286173) (lf 105564660367404) (lf 1286173) (lf 1286173)) (node (lf 15772246155) (lf 9371909871923351961676) (lf 15772246155) (lf 15772246155)) (node (lf 69826438291503) (lf 8781325793804024987656) (lf 69826438291503) (lf 69826438291503)) (node (lf 95668787241006) (lf 140751984590928) (lf 95668787241006) (lf 95668787241006))) (node (node (lf 8486322024707362447522) (lf 105565197271084) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9076770979996205891734) (lf 1130512367516958732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280234678) (lf 738668409583337486) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 13691543628))) (node (node (node (lf 110512261111943) (lf 1135007172125491228) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076653868811560468630) (lf 9298122879135705120814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1044925283906158628) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 8781623039076013375510) (lf 3391773) (lf 3391773))) (node (node (lf 1946329093) (lf 9371729702649489375262) (lf 1946329093) (lf 1946329093)) (node (lf 97926681115941660810297348) (lf 17047142526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 1130531063107223622) (lf 16577781959) (lf 16577781959)) (node (lf 3244399) (lf 1153040263003439142) (lf 3244399) (lf 3244399))) (node (node (lf 12953313437) (lf 116560313516116) (lf 12953313437) (lf 12953313437)) (node (lf 1513271053890756680) (lf 9371954912317672259668) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974385) (lf 891787498379329544) (lf 1974385) (lf 1974385)) (lf 139651064332414)) (node (node (lf 11611234443) (lf 918839888643194924) (lf 11611234443) (lf 11611234443)) (node (lf 794713) (lf 1130494775464869902) (lf 794713) (lf 794713)) (node (lf 2072827) (lf 7969885230639977381902) (lf 2072827) (lf 2072827)) (lf 1135023667417153620))))) (node (node (node (node (node (lf 90119) (lf 1144052856904466556) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 1144019870012129324) (lf 1417261) (lf 1417261)) (node (lf 123709622493385) (lf 891797947900542990) (lf 123709622493385) (lf 123709622493385)) (node (lf 1711436586065756252) (lf 140747018469390) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1006739467) (lf 1080969474155085852) (lf 1006739467) (lf 1006739467)) (node (lf 1564861) (lf 112162401321036) (lf 1564861) (lf 1564861)) (node (lf 1585320401457315920) (lf 140748495478820) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359007) (lf 747687701318516772) (lf 3359007) (lf 3359007))) (node (node (lf 117108525670533) (lf 1008905283181477918) (lf 117108525670533) (lf 117108525670533)) (node (lf 12027736550504384708614) (lf 1080981570527821910) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161865) (lf 1107994370387132486) (lf 7584161865) (lf 7584161865)) (node (lf 3408249) (lf 127550328700976) (lf 3408249) (lf 3408249))) (node (node (lf 1843357) (lf 1491112) (lf 1843357) (lf 1843357)) (node (lf 16309199059) (lf 9372081014206750490710) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662138960) (lf 1044909887320621064) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 100067235446819))) (node (node (node (lf 872488965) (lf 98967322066972) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 9371909854331165917228) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827027) (lf 85222083657748) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 9076536755975767752724) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 13758472331) (lf 131951865233436) (lf 13758472331) (lf 13758472331)) (node (lf 1548349) (lf 1144024268595511368) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1130537658029604902) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 891802890871013412) (lf 3178801) (lf 3178801))) (node (node (lf 118209782145171) (lf 954868684722700318) (lf 118209782145171) (lf 118209782145171)) (node (lf 57730333745223) (lf 15033958496) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925291) (lf 1130531064315183192) (lf 1925291) (lf 1925291)) (node (lf 3539327) (lf 972886377069330500) (lf 3539327) (lf 3539327))) (node (node (lf 99517413531813) (lf 13423149128) (lf 99517413531813) (lf 99517413531813)) (node (lf 1098999269854716114) (lf 1130512367248523272) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8389566549) (lf 7305649320498383061004) (lf 8389566549) (lf 8389566549)) (lf 123157383241824))) (node (node (node (lf 738671712145571973) (lf 9371720694350722990108) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12282405043) (lf 954863188238303278) (lf 12282405043) (lf 12282405043)) (node (lf 6241820701) (lf 747682760361295894) (lf 6241820701) (lf 6241820701)) (node (lf 1157563658807279808) (lf 6125057705276382412822) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 9961448981879698046982) (lf 11275583518) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8523341871) (lf 1144031965176905814) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 138004682096688) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 1044925280483409956) (lf 3227975) (lf 3227975))) (node (node (lf 172041) (lf 138549069316126) (lf 172041) (lf 172041)) (node (lf 128107668906121) (lf 8855355999663247949896) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369609389) (lf 639585918440816648) (lf 15369609389) (lf 15369609389)) (node (lf 107213659291678) (lf 140750776565830) (lf 107213659291678) (lf 107213659291678))) (node (node (lf 10847144907794593103878) (lf 1008922876038611028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311441748119) (lf 698139315498287116) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 1153040261258608652) (lf 8523800663) (lf 8523800663)) (lf 123158390112352))) (node (node (node (lf 10134610055) (lf 963869286773473308) (lf 10134610055) (lf 10134610055)) (node (lf 100617327796375) (lf 8855355985369596788782) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523620447) (lf 1130538756467507222) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 140747555078166) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 9297933719155262193694) (lf 1204243) (lf 1204243)) (node (lf 581699) (lf 1080973873946427464) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 134150821412932) (lf 7449927719) (lf 7449927719)) (node (lf 3375457) (lf 1044926379994939430) (lf 3375457) (lf 3375457))) (node (node (lf 10537312397) (lf 1135001675372658732) (lf 10537312397) (lf 10537312397)) (node (lf 12248998395249496195084) (lf 139652204838996) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735783) (lf 747672310303211528) (lf 140203907735783) (lf 140203907735783)) (node (lf 109964250382408) (lf 9003056061838852423768) (lf 109964250382408) (lf 109964250382408))) (node (node (lf 128104447402149) (lf 1008905284121002028) (lf 128104447402149) (lf 128104447402149)) (node (lf 5973401685) (lf 1130531059214909452) (lf 5973401685) (lf 5973401685)) (node (lf 974965) (lf 1153011674090078222) (lf 974965) (lf 974965)) (lf 1144026468625399884)))) (node (node (node (node (lf 1204357) (lf 810734804814512156) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 8855355984270085161004) (lf 11611234469) (lf 11611234469)) (node (lf 119311374647496) (lf 972862741193359374) (lf 119311374647496) (lf 119311374647496)) (node (lf 17249050845) (lf 1153049057485979662) (lf 17249050845) (lf 17249050845))) (node (node (lf 11476787339) (lf 109961632350236) (lf 11476787339) (lf 11476787339)) (node (lf 2056381) (lf 138550680387708) (lf 2056381) (lf 2056381)) (node (lf 15101305049) (lf 137999849914406) (lf 15101305049) (lf 15101305049)) (node (lf 3178789) (lf 7969741127546529169444) (lf 3178789) (lf 3178789))) (node (node (lf 954848892909928580) (lf 105565331374110) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 963880284776317062) (lf 1135039059707527280) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608430249) (lf 118757658394704) (lf 128108608430249) (lf 128108608430249)) (node (lf 3219847) (lf 108857020432432) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 131953610522736) (lf 319523) (lf 319523)) (node (lf 8929188018558074372242) (lf 1130481580922486792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248952559) (lf 1153049057083326472) (lf 17248952559) (lf 17248952559)) (lf 11677319203))) (node (node (node (lf 1409392645) (lf 11275567132) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 105565197287470) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728715) (lf 891797948303196180) (lf 1728715) (lf 1728715)) (node (lf 141304359002337) (lf 891794094777991188) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 13758472325) (lf 9371900838335818137628) (lf 13758472325) (lf 13758472325)) (node (lf 12953559221) (lf 1008918478797406284) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 140754334040102) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 1071946878650187812) (lf 3391803) (lf 3391803))) (node (node (lf 819742003734659206) (lf 1144019869072605214) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 57729796874309) (lf 963886881375436884) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175161517) (lf 140751985139800) (lf 16175161517) (lf 16175161517)) (node (lf 783715955829489692) (lf 118753162035268) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 99517413499013) (lf 1080973873006903368) (lf 99517413499013) (lf 99517413499013)) (node (lf 1098999269653364884) (lf 1130522262853320712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 9076536751577721241612) (lf 139104664461525) (lf 139104664461525)) (lf 109963377926216))) (node (node (node (lf 2617319431) (lf 7379481341585722294300) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 1135007173333450798) (lf 16308953267) (lf 16308953267)) (node (lf 15101305045) (lf 137998776172566) (lf 15101305045) (lf 15101305045)) (node (lf 3227907) (lf 738672807629848598) (lf 3227907) (lf 3227907))) (node (node (lf 1215997190170861574) (lf 1134999475678314526) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 17114341567) (lf 1144052855897833596) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 138005219033136) (lf 16443580645) (lf 16443580645)) (node (lf 3178833) (lf 140748494864420) (lf 3178833) (lf 3178833))) (node (node (lf 1261056275651919880) (lf 8855401012569777553438) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1044953874296258696) (lf 8265105225299742343240) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992568731861164) (lf 7305577260705321746440) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 13087522846) (lf 8781695123058330501190) (lf 13087522846) (lf 13087522846))) (node (node (lf 100616656707719) (lf 1144037461929738336) (lf 100616656707719) (lf 100616656707719)) (node (lf 135804250415303) (lf 747682759690207244) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 6124994650483552600078) (lf 135805995245751) (lf 135805995245751)) (lf 918844280247222307))) (node (node (node (lf 13355901063) (lf 105565331357724) (lf 13355901063) (lf 13355901063)) (node (lf 135802505322663) (lf 123156980039726) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523603999) (lf 90170355908644) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 140747555242006) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 864786796570329118) (lf 14161191059) (lf 14161191059)) (node (lf 1663171) (lf 1135019268498227276) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 17181139012) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 8560181054193896308774) (lf 3514795) (lf 3514795))) (node (node (lf 10551960965571011592206) (lf 900815594260594734) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 891787497708060680) (lf 140203773452463) (lf 140203773452463)) (node (lf 116561320149076) (lf 9076897081329353392216) (lf 116561320149076) (lf 116561320149076))) (node (node (lf 127554691580068) (lf 105565331488812) (lf 127554691580068) (lf 127554691580068)) (node (lf 5973401673) (lf 1107970729880502284) (lf 5973401673) (lf 5973401673)) (node (lf 7852597337) (lf 140747018207246) (lf 7852597337) (lf 7852597337)) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 7526983236581629083676) (lf 1204359) (lf 1204359)) (node (lf 846771849111306380) (lf 117659287601196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 761939) (lf 1130534357884059662) (lf 761939) (lf 761939)) (node (lf 14093884496544902398014) (lf 7969669061156398088212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 24740957888523) (lf 7822338307344378200092) (lf 24740957888523) (lf 24740957888523)) (node (lf 2056383) (lf 116561118920788) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 137999850012710) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 891802890870849572) (lf 3326245) (lf 3326245))) (node (node (lf 954862087519248516) (lf 963870386419318814) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1646665) (lf 13691781196) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 130852286480464) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473789) (lf 118753162035248) (lf 3473789) (lf 3473789))) (node (node (lf 1368227) (lf 1573032) (lf 1368227) (lf 1368227)) (node (lf 64327135043605) (lf 738675560167014408) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 6051198665889813790732) (lf 16577896691) (lf 16577896691)) (lf 1135014320159031342))) (node (node (node (lf 4630683653) (lf 1144006674798854172) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 963869287981432878) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1663131) (lf 972862741596012564) (lf 1663131) (lf 1663131)) (node (lf 141304224686305) (lf 140747421024276) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 95118293049477) (lf 9371954881531346681884) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685058221) (lf 14362771542) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 138001997414448) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 891802891542118436) (lf 3547567) (lf 3547567))) (node (node (lf 963870386419851398) (lf 7896125284738862252062) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 57729259970569) (lf 1080981571198910550) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980517093) (lf 1130537662458789992) (lf 16980517093) (lf 16980517093)) (node (lf 900805692213190684) (lf 1044953867785797700) (lf 900805692213190684) (lf 900805692213190684))) (node (node (lf 8412490009117514285188) (lf 963882481718313036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48934106488855) (lf 1130534357481406472) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980628) (lf 972854491232108556) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 117660831891542))) (node (node (node (lf 4764852231) (lf 7895990175650529263644) (lf 4764852231) (lf 4764852231)) (node (lf 103915996881045) (lf 954868685796442158) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804045) (lf 137998776270870) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 1153011674626949142) (lf 3416479) (lf 3416479))) (node (node (lf 11745222791) (lf 819749700784979998) (lf 11745222791) (lf 11745222791)) (node (lf 12819226783) (lf 116561118937172) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 10402529348) (lf 16443547813) (lf 16443547813)) (node (lf 3391829) (lf 9076843009546522525732) (lf 3391829) (lf 3391829))) (node (node (lf 1302683) (lf 9372026940224896368670) (lf 1302683) (lf 1302683)) (node (lf 5167996939) (lf 7896161338824648720460) (lf 5167996939) (lf 5167996939)) (node (lf 1957999) (lf 675614714117668872) (lf 1957999) (lf 1957999)) (node (lf 1144021518340046878) (lf 1071975465952673872) (lf 1144021518340046878) (lf 1144021518340046878))) (node (node (lf 127005875364007) (lf 7895990184446622285868) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798002144061571270) (lf 85221546950668) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805189939383) (lf 738668407435853838) (lf 135805189939383) (lf 135805189939383)) (lf 963880277192015907))) (node (node (node (lf 1188989884648439812) (lf 954863187030343708) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1107989974220161174) (lf 9371900848231422787630) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14967038111) (lf 137999715794980) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 972859988790345750) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 7895990176750040891422) (lf 1220629) (lf 1220629)) (node (lf 46734412128261) (lf 15033876576) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 972886381565771846) (lf 16577847527) (lf 16577847527)) (node (lf 3309929) (lf 140748629082150) (lf 3309929) (lf 3309929))) (node (node (lf 14966579351) (lf 12886376616) (lf 14966579351) (lf 14966579351)) (node (lf 1513262256791060552) (lf 139654889193596) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1144046262788374702) (lf 972852292208853000) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 131952670957680) (lf 9076897090125446414440) (lf 131952670957680) (lf 131952670957680))) (node (node (lf 1400875) (lf 1080963977670688812) (lf 1400875) (lf 1400875)) (node (lf 6510288981) (lf 1130485979371716622) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862825560) (lf 1044913185855406094) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 8264852999531353325596) (lf 1335443) (lf 1335443)) (node (lf 61026184060967) (lf 139649520484396) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810643) (lf 1130485979774369812) (lf 1810643) (lf 1810643)) (node (lf 141304358887647) (lf 738671705970737172) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 9887797112474035109892) (lf 9371864809538799108124) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1400987) (lf 138551351476348) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 1130531060959739942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 1071946878650023972) (lf 3309863) (lf 3309863))) (node (node (lf 2080563207) (lf 1144014371514466334) (lf 2080563207) (lf 2080563207)) (node (lf 40136939708425) (lf 1135019269169315916) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110232232) (lf 135250333057104) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3383707) (lf 140751984590896) (lf 3383707) (lf 3383707))) (node (node (lf 1315075282931302404) (lf 131954281611376) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 134704738771155) (lf 137997836484616) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 1153003977374351372) (lf 16577880243) (lf 16577880243)) (lf 109963243708488))) (node (node (node (lf 11074084997) (lf 7527046286976412385308) (lf 11074084997) (lf 11074084997)) (node (lf 167129056133164) (lf 1144013273076580398) (lf 167129056133164) (lf 167129056133164)) (node (lf 6510321741) (lf 1071941933398343700) (lf 6510321741) (lf 6510321741)) (node (lf 1157564759124345056) (lf 1044916484390387732) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 7527046286980775231620) (lf 783718704742776862) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16980091053) (lf 17047126142) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 138003205521456) (lf 1876069) (lf 1876069)) (node (lf 3293509) (lf 9002902910864219226148) (lf 3293509) (lf 3293509))) (node (node (lf 5972877333) (lf 116558836432926) (lf 5972877333) (lf 5972877333)) (node (lf 57730333745161) (lf 1144046259633373296) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980517037) (lf 1130538762373087342) (lf 16980517037) (lf 16980517037)) (node (lf 13087506460) (lf 140753461166148) (lf 13087506460) (lf 13087506460))) (node (node (lf 1324083581831888902) (lf 14228455508) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 103366625961301253300994070) (lf 1130538755527983112) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041811574325428) (lf 1153030365653811212) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 1573027))) (node (node (node (lf 9597689991) (lf 100067639001116) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319574676) (lf 1144019870146347054) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832738461) (lf 1071941933532561430) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 8781397859094644441110) (lf 3383707) (lf 3383707))) (node (node (lf 1171597) (lf 94568603549726) (lf 1171597) (lf 1171597)) (node (lf 17248559295) (lf 138551351492732) (lf 17248559295) (lf 17248559295)) (node (lf 7047274567) (lf 127553751547972) (lf 7047274567) (lf 7047274567)) (node (lf 3424599) (lf 140748628820006) (lf 3424599) (lf 3424599))) (node (node (lf 33537050976269) (lf 900814494748966956) (lf 33537050976269) (lf 33537050976269)) (node (lf 1053954476615417994) (lf 8855446073854818779212) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13503521126143666995246) (lf 9076473698983914684424) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 107214062026798) (lf 1108013059601662032) (lf 107214062026798) (lf 107214062026798))) (node (node (lf 8486285992611741450374) (lf 918833291573428268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9076798002144061472918) (lf 85221547048972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1112522164304265398) (lf 7969732108252646506510) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 13691805772))) (node (node (node (lf 11342520453) (lf 1144014371380248604) (lf 11342520453) (lf 11342520453)) (node (lf 516157) (lf 9371909855430677545006) (lf 516157) (lf 516157)) (node (lf 12986944728738600517712) (lf 1044925281758674980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440925) (lf 9076770944255903072278) (lf 3440925) (lf 3440925))) (node (node (lf 5704491029) (lf 105565197156382) (lf 5704491029) (lf 5704491029)) (node (lf 1630279) (lf 1008922876978135124) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1071965573368102982) (lf 16577781927) (lf 16577781927)) (node (lf 3375473) (lf 1153052357631524902) (lf 3375473) (lf 3375473))) (node (node (lf 1581215) (lf 123157383282784) (lf 1581215) (lf 1581215)) (node (lf 12396716473473078755400) (lf 9372081013107238862932) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 7969885227341442498568) (lf 62129856913489) (lf 62129856913489)) (lf 783720904101576748)) (node (node (lf 15772000427) (lf 12886310956) (lf 15772000427) (lf 15772000427)) (node (lf 729161) (lf 85221681004558) (lf 729161) (lf 729161)) (node (lf 2089211) (lf 8560181040999756775438) (lf 2089211) (lf 2089211)) (lf 1008923977362178134))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 756691609286066204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 7527172396562072010796) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008925627905638600) (lf 1130512367651176462) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 14020088513050675216444) (lf 8560262105793049591822) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9597722763) (lf 1135012669683630108) (lf 9597722763) (lf 9597722763)) (node (lf 1548467) (lf 1491124) (lf 1548467) (lf 1548467)) (node (lf 1585320401323098192) (lf 91269867372582) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408159) (lf 747687702660694052) (lf 3408159) (lf 3408159))) (node (node (lf 117110136348821) (lf 1080962877219536926) (lf 117110136348821) (lf 117110136348821)) (node (lf 127008023060679) (lf 1135024766056366166) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 1130538759688732742) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424633) (lf 130849266237488) (lf 3424633) (lf 3424633))) (node (node (lf 1843393) (lf 116560447733844) (lf 1843393) (lf 1843393)) (node (lf 14295916691) (lf 698134917183275016) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138928) (lf 140746615816200) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 107214598946862))) (node (node (node (lf 1409359877) (lf 105564391833628) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 9298239971626505338924) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827019) (lf 137998641790996) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 747678906567671828) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 112710479093899) (lf 138548935098396) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094009373) (lf 13691682892) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1107976778201088038) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 90165322743844) (lf 3211569) (lf 3211569))) (node (node (lf 100615985488007) (lf 963875883977457694) (lf 100615985488007) (lf 100615985488007)) (node (lf 48933166964745) (lf 16107700336) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 1071975468972752984) (lf 16040943787) (lf 16040943787)) (node (lf 878288799225069596) (lf 1044943972181000260) (lf 878288799225069596) (lf 878288799225069596))) (node (node (lf 95119098552453) (lf 954873083440300104) (lf 95119098552453) (lf 95119098552453)) (node (lf 990910679573217428) (lf 85221278613512) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104664576213) (lf 738667310071709708) (lf 139104664576213) (lf 139104664576213)) (lf 138550546030716))) (node (node (node (lf 1105927) (lf 810743600907665436) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 963870387493060654) (lf 12148170899) (lf 12148170899)) (node (lf 8389369933) (lf 1130494776001740822) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 738672805482364950) (lf 3162371) (lf 3162371))) (node (node (lf 1215988393071165446) (lf 954855490583167006) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8523341855) (lf 1080987067951743072) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 134150821412912) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 1071946878650286116) (lf 3293511) (lf 3293511))) (node (node (lf 5972860937) (lf 139648580960286) (lf 5972860937) (lf 5972860937)) (node (lf 127557845983430) (lf 117661166649416) (lf 127557845983430) (lf 127557845983430)) (node (lf 16980222125) (lf 7969633025762309292040) (lf 16980222125) (lf 16980222125)) (node (lf 878297595452440606) (lf 8560262136579375169606) (lf 878297595452440606) (lf 878297595452440606))) (node (node (lf 100617059377319) (lf 1135024765116842070) (lf 100617059377319) (lf 100617059377319)) (node (lf 122610110881991) (lf 1130484879725854732) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 1153049057351761932) (lf 7986798679) (lf 7986798679)) (lf 131954483134576))) (node (node (node (lf 11208351879) (lf 1008905283047260188) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 9298077843139431333934) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338079) (lf 140747891458070) (lf 6510338079) (lf 6510338079)) (node (lf 3326217) (lf 891795194289618966) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 9371720695450234617886) (lf 1543675923) (lf 1543675923)) (node (lf 614467) (lf 1144024268729729096) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 138005084799044) (lf 7986798663) (lf 7986798663)) (node (lf 3408225) (lf 140748628983846) (lf 3408225) (lf 3408225))) (node (node (lf 121506572181645) (lf 1144008874627416108) (lf 121506572181645) (lf 121506572181645)) (node (lf 12249052440094493409292) (lf 131955757547606) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507192058031) (lf 7969741112153366380552) (lf 132507192058031) (lf 132507192058031)) (node (lf 112161461657676) (lf 9076843038133824847960) (lf 112161461657676) (lf 112161461657676))) (node (node (lf 128104447402121) (lf 1080962878159061036) (lf 128104447402121) (lf 128104447402121)) (node (lf 5973401685) (lf 1071941932861472780) (lf 5973401685) (lf 5973401685)) (node (lf 7986815065) (lf 7969741115451901263886) (lf 7986815065) (lf 7986815065)) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 819742004069253148) (lf 1335429) (lf 1335429)) (node (lf 11611234445) (lf 9298077842039919706156) (lf 11611234445) (lf 11611234445)) (node (lf 123159866687688) (lf 1044920335231418382) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345000124) (lf 1153052356020912142) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13624270987) (lf 7822320292945868685340) (lf 13624270987) (lf 13624270987)) (node (lf 1564851) (lf 139650192015486) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 891803996086911014) (lf 17248821469) (lf 17248821469)) (node (lf 3195173) (lf 8560036937906308562980) (lf 3195173) (lf 3195173))) (node (node (lf 954862087519248530) (lf 918834390145531934) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1035937878814244998) (lf 1144052856032051324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388457) (lf 138003205521488) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375485) (lf 972886377069330480) (lf 3375485) (lf 3375485))) (node (node (lf 352291) (lf 138550680289404) (lf 352291) (lf 352291)) (node (lf 1744981) (lf 698139315229851656) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 1153056753664835592) (lf 141303419363561) (lf 141303419363561)) (lf 11678277678))) (node (node (node (lf 2483134469) (lf 963862689703706652) (lf 2483134469) (lf 2483134469)) (node (lf 855780147877691534) (lf 900818893198131246) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2056403) (lf 1130512368053829652) (lf 2056403) (lf 2056403)) (node (lf 141304359002305) (lf 81369229721620) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11611119757) (lf 8855401011470265925660) (lf 11611119757) (lf 11611119757)) (node (lf 12953559213) (lf 1135019268364009548) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 10402431024) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 1098968476817063972) (lf 3506491) (lf 3506491))) (node (node (lf 963857191810515078) (lf 109961766567966) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 44535120437257) (lf 1080980471687282772) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980467917) (lf 140754334449752) (lf 16980467917) (lf 16980467917)) (node (lf 878297595318222876) (lf 127550328799300) (lf 878297595318222876) (lf 878297595318222876))) (node (node (lf 125906229502117) (lf 1135017068535447624) (lf 125906229502117) (lf 125906229502117)) (node (lf 1098999269854716052) (lf 1044920334828765192) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 139104664461493) (lf 1153011673955860492) (lf 139104664461493) (lf 139104664461493)) (lf 109964250497096))) (node (node (node (lf 4764803079) (lf 7527055294175667142684) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 1144014372588208174) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101305037) (lf 891797948437413910) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 7969732112650693017622) (lf 3293443) (lf 3293443))) (node (node (lf 10671480971) (lf 1144006674933071902) (lf 10671480971) (lf 10671480971)) (node (lf 12819292335) (lf 109964049170504) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 17181138992) (lf 15638241445) (lf 15638241445)) (node (lf 3211601) (lf 8560262117887677497380) (lf 3211601) (lf 3211601))) (node (node (lf 237595) (lf 9298122870339612098590) (lf 237595) (lf 237595)) (node (lf 1044953874296258696) (lf 131955086458956) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1135039063197843628) (lf 666607517010395144) (lf 1135039063197843628) (lf 1135039063197843628)) (node (lf 1008913529518686238) (lf 1153049061244076102) (lf 1008913529518686238) (lf 1008913529518686238))) (node (node (lf 127005875314855) (lf 819750801236148268) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311441649815) (lf 1130494775330652172) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323415) (lf 675618012652552206) (lf 140204310323415) (lf 140204310323415)) (lf 918844288233209928))) (node (node (node (lf 13356032135) (lf 900819991501799452) (lf 13356032135) (lf 13356032135)) (node (lf 135801968320663) (lf 131953073193006) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321431) (lf 891802896575283236) (lf 15101321431) (lf 15101321431)) (node (lf 3293453) (lf 891795194960723990) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 7527055295275178770462) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 1144026467752984652) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 17181925444) (lf 16577798375) (lf 16577798375)) (node (lf 3309923) (lf 1153030367398641702) (lf 3309923) (lf 3309923))) (node (node (lf 10551960982613777399830) (lf 918829992770109486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 62127843418185) (lf 139653010145376) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 1044909887320358920) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 117660831776854) (lf 1153055659521900632) (lf 117660831776854) (lf 117660831776854))) (node (node (lf 1044928033423917192) (lf 918834391085056044) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 729175) (lf 1130538755796418572) (lf 729175) (lf 729175)) (node (lf 958569) (lf 891790796243107854) (lf 958569) (lf 958569)) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 86871887822876) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 761931) (lf 1107970730014720014) (lf 761931) (lf 761931)) (node (lf 14093884496544365527102) (lf 8781325800401094754324) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 24740957888517) (lf 7896125283639350624284) (lf 24740957888517) (lf 24740957888517)) (node (lf 1466539) (lf 117660630548566) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 972868789379727398) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 90165322580004) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 1008906382693105694) (lf 1237015) (lf 1237015)) (node (lf 44535120453701) (lf 954875284074168396) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461608) (lf 138004682096720) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506557) (lf 17180524592) (lf 3506557) (lf 3506557))) (node (node (lf 1400995) (lf 116561118822484) (lf 1400995) (lf 1400995)) (node (lf 102762089264516544363790356) (lf 747682759421771784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 1153002877862707212) (lf 16443662547) (lf 16443662547)) (lf 1144021519413788718))) (node (node (node (lf 4630814725) (lf 810742501396021276) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 1008905284255219758) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956932425629850) (lf 1130522263658627092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224686273) (lf 891794095449096212) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 112710479093893) (lf 9298239962830412316700) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685058205) (lf 15033860192) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 10402529328) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 7969885242734605287460) (lf 3178821) (lf 3178821))) (node (node (lf 7896026205551422750854) (lf 8855355976573503766558) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57730333810761) (lf 1135024766727454806) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175112397) (lf 1108013062084804712) (lf 16175112397) (lf 16175112397)) (node (lf 900827138327379996) (lf 1071975465952673860) (lf 900827138327379996) (lf 900827138327379996))) (node (node (lf 8412526037914533249156) (lf 1080976072030158924) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 65426915254295) (lf 1098963530357309448) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980596) (lf 140746884153356) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 138550680248444))) (node (node (node (lf 2617434119) (lf 8855220867485170778140) (lf 2617434119) (lf 2617434119)) (node (lf 134702322458773) (lf 963875885051199534) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 1130522263792844822) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 747680004737122326) (lf 3449251) (lf 3449251))) (node (node (lf 11745353871) (lf 864785697058684958) (lf 11745353871) (lf 11745353871)) (node (lf 17114325167) (lf 117660630564950) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 16844980292) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 1153049058962374692) (lf 3424597) (lf 3424597))) (node (node (lf 1269907) (lf 9372080983420424912926) (lf 1269907) (lf 1269907)) (node (lf 15772262603) (lf 9371900864724097204300) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 675614716265152520) (lf 69826572574767) (lf 69826572574767)) (node (lf 94569275613228) (lf 1098997064119550032) (lf 94569275613228) (lf 94569275613228))) (node (node (lf 127005338427527) (lf 9297942734051098345516) (lf 127005338427527) (lf 127005338427527)) (node (lf 8191327264458147414166) (lf 137998105083916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280365782) (lf 738668408778031118) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 1135017070347386952))) (node (node (node (lf 11342520455) (lf 963870386285101084) (lf 11342520455) (lf 11342520455)) (node (lf 1107986125593821334) (lf 8265105211006091182126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114587295) (lf 972867689868099620) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 1044917583902015510) (lf 3424537) (lf 3424537))) (node (node (lf 1946329107) (lf 8855220868584682405918) (lf 1946329107) (lf 1946329107)) (node (lf 97926090784102505085681668) (lf 16107618416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 1130522267014070342) (lf 16040911047) (lf 16040911047)) (node (lf 3342697) (lf 8560262118987189125158) (lf 3342697) (lf 3342697))) (node (node (lf 8191210140077751713934) (lf 109963243749448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1513271052884082760) (lf 8265105231896812109908) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1144046262788341934) (lf 1044909887320522760) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 138549740724348)) (node (node (lf 3154485291) (lf 1135007173199233068) (lf 3154485291) (lf 3154485291)) (node (lf 729173) (lf 738675560569667598) (lf 729173) (lf 729173)) (node (lf 1024123) (lf 140747018371086) (lf 1024123) (lf 1024123)) (lf 1008922877850550356)))) (node (node (node (node (lf 1597587) (lf 8855148809891132719132) (lf 1597587) (lf 1597587)) (node (lf 34637904994319) (lf 9298113870836938735660) (lf 34637904994319) (lf 34637904994319)) (node (lf 1810635) (lf 738675560972320788) (lf 1810635) (lf 1810635)) (node (lf 140204310388959) (lf 7305649324896429572116) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 9887797121270128132100) (lf 116558702215196) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056363) (lf 139650863104126) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 1071947981182058534) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 1098968476816900132) (lf 3326247) (lf 3326247))) (node (node (lf 5838725143) (lf 900825489194156062) (lf 5838725143) (lf 5838725143)) (node (lf 48933703852103) (lf 1144026468424073292) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992018976014504) (lf 138005219033168) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3408255) (lf 140753058463792) (lf 3408255) (lf 3408255))) (node (node (lf 1315106069726666786) (lf 138551351378044) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 134705007239381) (lf 85221278515208) (lf 134705007239381) (lf 134705007239381)) (node (lf 16309182643) (lf 6125057699778824273932) (lf 16309182643) (lf 16309182643)) (lf 112163273736268))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (node (lf 1369155862660497452) (lf 105565331505198) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8389402717) (lf 1130534358286712852) (lf 8389402717) (lf 8389402717)) (node (lf 1157564759124345024) (lf 140747421122580) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1171471) (lf 100066833711134) (lf 1171471) (lf 1171471)) (node (lf 16980091037) (lf 1008923976355545174) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 127553751547952) (lf 7852597349) (lf 7852597349)) (node (lf 3342661) (lf 9076689887159191650340) (lf 3342661) (lf 3342661))) (node (node (lf 188425) (lf 117658348077086) (lf 188425) (lf 188425)) (node (lf 128107668906183) (lf 1144052856703139964) (lf 128107668906183) (lf 128107668906183)) (node (lf 16174915757) (lf 1130538762775740532) (lf 16174915757) (lf 16174915757)) (node (lf 1080971123422527516) (lf 140753998102596) (lf 1080971123422527516) (lf 1080971123422527516))) (node (node (lf 1324114368627269666) (lf 14362673238) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 103367511432038939215151126) (lf 140747891343368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 972854491232206860) (lf 2023543) (lf 2023543)) (lf 1572931))) (node (node (node (lf 10134560903) (lf 105565197139996) (lf 10134560903) (lf 10134560903)) (node (lf 1098977826827436180) (lf 7527172397661583638574) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353181) (lf 1130534358420930582) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 1153012774138593302) (lf 3178761) (lf 3178761))) (node (node (lf 1171593) (lf 7822194193255813709854) (lf 1171593) (lf 1171593)) (node (lf 17248559293) (lf 139650863120510) (lf 17248559293) (lf 17248559293)) (node (lf 7047274535) (lf 138004279394372) (lf 7047274535) (lf 7047274535)) (node (lf 3359067) (lf 891803990382641190) (lf 3359067) (lf 3359067))) (node (node (lf 10478164980977407000588) (lf 918828893258481708) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1679437) (lf 9372081008709192351820) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541540398) (lf 1153003977105915912) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 12080971939) (lf 140753058463824) (lf 12080971939) (lf 12080971939))) (node (node (lf 8486322021408760414342) (lf 12081004588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798001593970114710) (lf 137998105182220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050110474928310) (lf 8560027918612425900046) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 954875284275494988))) (node (node (node (lf 13490004101) (lf 918839887569453084) (lf 13490004101) (lf 13490004101)) (node (lf 1007677) (lf 9372026949020989390894) (lf 1007677) (lf 1007677)) (node (lf 12986944728738600517712) (lf 1071946881670430756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473693) (lf 1153040261929697302) (lf 3473693) (lf 3473693))) (node (node (lf 99516339626131) (lf 918833290633904158) (lf 99516339626131) (lf 99516339626131)) (node (lf 12027664485213765386246) (lf 1135023666544738388) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 1130534361642156102) (lf 15503777959) (lf 15503777959)) (node (lf 3457393) (lf 108856349327408) (lf 3457393) (lf 3457393))) (node (node (lf 1843359) (lf 12886393000) (lf 1843359) (lf 1843359)) (node (lf 1728595) (lf 9371954913417183887446) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 8560181037701221892104) (lf 62129856913457) (lf 62129856913457)) (lf 878297596391964716)) (node (node (lf 11745452171) (lf 954868685662224428) (lf 11745452171) (lf 11745452171)) (node (lf 123709622509781) (lf 137998239137806) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056435) (lf 1153030365788028942) (lf 2056435) (lf 2056435)) (lf 1144037463741677664))))) (node (node (node (node (node (lf 1106053) (lf 6346391615862070296604) (lf 1106053) (lf 1106053)) (node (lf 11068316686594672508964) (lf 109962706092076) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1008925627905638600) (lf 85221681266702) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1711436586065559612) (lf 8781623034677966864398) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 11476770955) (lf 1144019868938387484) (lf 11476770955) (lf 11476770955)) (node (lf 1548459) (lf 117659959459926) (lf 1548459) (lf 1548459)) (node (lf 15101321433) (lf 137999849750566) (lf 15101321433) (lf 15101321433)) (node (lf 3440927) (lf 7305658340891777351716) (lf 3440927) (lf 3440927))) (node (node (lf 117110136283269) (lf 1135006072748081182) (lf 117110136283269) (lf 117110136283269)) (node (lf 118210990497927) (lf 1144031965311123542) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 140750777180230) (lf 132506789404873) (lf 132506789404873)) (node (lf 3449251) (lf 134148203774000) (lf 3449251) (lf 3449251))) (node (node (lf 123158188507292) (lf 117659959361622) (lf 123158188507292) (lf 123158188507292)) (node (lf 16309215443) (lf 1130480481410842632) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792661942320) (lf 8560262102494514708488) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 918829992434565166))) (node (node (node (lf 2483101701) (lf 900812294920405020) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 9372080991117006307372) (lf 131403384971431) (lf 131403384971431)) (node (lf 2056415) (lf 85222083821588) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 747678907372978196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537246853) (lf 139648446742556) (lf 10537246853) (lf 10537246853)) (node (lf 8389107757) (lf 954875283268862028) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1130538757541249062) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 972867685371641892) (lf 3244337) (lf 3244337))) (node (node (lf 118209782210711) (lf 1080969474289303582) (lf 118209782210711) (lf 118209782210711)) (node (lf 57729259986953) (lf 16913006716) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517099) (lf 1130537661385048152) (lf 16980517099) (lf 16980517099)) (node (lf 92369916755996) (lf 1071965570347876420) (lf 92369916755996) (lf 92369916755996))) (node (node (lf 99517145063557) (lf 963880282695057480) (lf 99517145063557) (lf 99517145063557)) (node (lf 9003002018649834406036) (lf 137997836746760) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 7969732107153134878732) (lf 139104664576181) (lf 139104664576181)) (lf 139650057658494))) (node (node (node (lf 1006706695) (lf 819750800162406428) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 1008906383766847534) (lf 16308936883) (lf 16308936883)) (node (lf 6241755165) (lf 85222217875478) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 738672806824542230) (lf 3195139) (lf 3195139))) (node (node (lf 1215997189164187654) (lf 1008898686111711262) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12953575607) (lf 1135030263480287328) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 138005084799024) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 1098968476817162276) (lf 3342663) (lf 3342663))) (node (node (lf 729109) (lf 9298113863140357341214) (lf 729109) (lf 729109)) (node (lf 118760746303624) (lf 123158724870216) (lf 118760746303624) (lf 118760746303624)) (node (lf 1135039063198040268) (lf 5534689829625983565832) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 98966986539038) (lf 8781623065464292442182) (lf 98966986539038) (lf 98966986539038))) (node (node (lf 96218610196615) (lf 1144031964371599446) (lf 96218610196615) (lf 96218610196615)) (node (lf 135804653084887) (lf 698140415009931276) (lf 135804653084887) (lf 135804653084887)) (node (lf 140204310421719) (lf 6051198666989325418510) (lf 140204310421719) (lf 140204310421719)) (lf 138551552901244))) (node (node (node (lf 13355835527) (lf 1135006072613863452) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418967) (lf 116559910174766) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523604055) (lf 747687708499165220) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 82468741349398) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 810743601041883166) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 13691699276) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 135250333057092) (lf 7986798631) (lf 7986798631)) (node (lf 3473761) (lf 891803991053746214) (lf 3473761) (lf 3473761))) (node (node (lf 8117414155484147122316) (lf 98967724818478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13758980237) (lf 138552827412566) (lf 13758980237) (lf 13758980237)) (node (lf 140203907735727) (lf 1153012773199069192) (lf 140203907735727) (lf 140203907735727)) (node (lf 112163273637964) (lf 1153049062452035672) (lf 112163273637964) (lf 112163273637964))) (node (node (lf 128104447385737) (lf 1135006073687605292) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510288983) (lf 1130534357749841932) (lf 6510288983) (lf 6510288983)) (node (lf 974953) (lf 1153012773601722382) (lf 974953) (lf 974953)) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 864778000342958108) (lf 1597573) (lf 1597573)) (node (lf 12684992677) (lf 9371864818334892130348) (lf 12684992677) (lf 12684992677)) (node (lf 123159866671304) (lf 1130531059349127182) (lf 123159866671304) (lf 123159866671304)) (node (lf 2089087) (lf 675621311187435540) (lf 2089087) (lf 2089087))) (node (node (lf 7453250302387237781643) (lf 9298059818845317169180) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564843) (lf 112163072409676) (lf 1564843) (lf 1564843)) (node (lf 17248821465) (lf 1130512369261789222) (lf 17248821465) (lf 17248821465)) (node (lf 3227941) (lf 1153012775078117412) (lf 3227941) (lf 3227941))) (node (node (lf 954862087049461892) (lf 12215107614) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8486466154191170060422) (lf 13423345736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 127553751547984) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391869) (lf 1044943972181000240) (lf 3391869) (lf 3391869))) (node (node (lf 417827) (lf 139650191917182) (lf 417827) (lf 417827)) (node (lf 64327403610181) (lf 1130484879457419272) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248952553) (lf 6051171644292049518604) (lf 17248952553) (lf 17248952553)) (lf 13087653934))) (node (node (node (lf 4630618117) (lf 1008898685977493532) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 918833291707645998) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728667) (lf 85222083919892) (lf 1728667) (lf 1728667)) (node (lf 141304358904033) (lf 972858889278619668) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 13758603405) (lf 9298122869240100470812) (lf 13758603405) (lf 13758603405)) (node (lf 12953559197) (lf 1144026467618766924) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 16844881968) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 1107975676206022692) (lf 3522875) (lf 3522875))) (node (node (lf 963870386419851410) (lf 112160789856286) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 57730333745221) (lf 1135023667215827028) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980467885) (lf 1071984265065775208) (lf 16980467885) (lf 16980467885)) (node (lf 98966986522652) (lf 130849266335812) (lf 98966986522652) (lf 98966986522652))) (node (node (lf 125906229436549) (lf 13691584588) (lf 125906229436549) (lf 125906229436549)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 140746883989516) (lf 139104664330421) (lf 139104664330421)) (lf 1490979))) (node (node (node (lf 1543626759) (lf 95667980976156) (lf 1543626759) (lf 1543626759)) (node (lf 99517816152213) (lf 918839888777412654) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980386013) (lf 1130512368188047382) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 8560027923010472411158) (lf 3326211) (lf 3326211))) (node (node (lf 11745222795) (lf 6420241643651337650206) (lf 11745222795) (lf 11745222795)) (node (lf 12819292319) (lf 112163072426060) (lf 12819292319) (lf 12819292319)) (node (lf 2007269) (lf 108862053597252) (lf 2007269) (lf 2007269)) (node (lf 3244369) (lf 9076770951952484466724) (lf 3244369) (lf 3244369))) (node (node (lf 253979) (lf 9371909846634584522782) (lf 253979) (lf 253979)) (node (lf 127557845983368) (lf 138552156323916) (lf 127557845983368) (lf 127557845983368)) (node (lf 1135035764260307116) (lf 7969660047360073564168) (lf 1135035764260307116) (lf 1135035764260307116)) (node (lf 1080971123556745246) (lf 1153056757825585222) (lf 1080971123556745246) (lf 1080971123556745246))) (node (node (lf 127004935774343) (lf 864786797509853228) (lf 127004935774343) (lf 127004935774343)) (node (lf 135804250415255) (lf 85221546786828) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310323383) (lf 8781325797102559870990) (lf 140204310323383) (lf 140204310323383)) (lf 13423108168))) (node (node (node (lf 7305658333200028598407) (lf 918834390011314204) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855784546461073558) (lf 138550143057966) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17114603743) (lf 1130512369127571492) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 8560181045397803286550) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 95668115193886) (lf 14161207443) (lf 14161207443)) (node (lf 46734412161093) (lf 14228570196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 108862053679174) (lf 15638257863) (lf 15638257863)) (node (lf 3178857) (lf 972868784883367974) (lf 3178857) (lf 3178857))) (node (node (lf 10551960982613777399822) (lf 11678318638) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 62128917192781) (lf 138554572243056) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 891787497708224520) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 123156577935456) (lf 1153056759033544792) (lf 123156577935456) (lf 123156577935456))) (node (node (lf 127554691580040) (lf 12215222316) (lf 127554691580040) (lf 127554691580040)) (node (lf 53332287332425) (lf 140754333827084) (lf 53332287332425) (lf 53332287332425)) (node (lf 958553) (lf 78070694838286) (lf 958553) (lf 958553)) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 7822131141761518780444) (lf 1597575) (lf 1597575)) (node (lf 26941189349391) (lf 131952938975276) (lf 26941189349391) (lf 26941189349391)) (node (lf 104576584825608356753915930) (lf 1130538755930636302) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953199) (lf 1153003977911222292) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 42333143932933) (lf 8855355975473992138780) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466523) (lf 123158188687456) (lf 1466523) (lf 1466523)) (node (lf 827427) (lf 1130522264866586662) (lf 827427) (lf 827427)) (node (lf 3211559) (lf 972867685371478052) (lf 3211559) (lf 3211559))) (node (node (lf 2080563219) (lf 1080963976731164702) (lf 2080563219) (lf 2080563219)) (node (lf 48933166964805) (lf 963882483328925772) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855486620552901755048) (lf 134150821412944) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539325) (lf 1044953867785797680) (lf 3539325) (lf 3539325))) (node (node (lf 1466531) (lf 117660630450262) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632852) (lf 1130494775062216712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 6051207673089068548108) (lf 16443662515) (lf 16443662515)) (lf 12215287971))) (node (node (node (lf 9463472261) (lf 819749700650762268) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 1080962878293278766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 1044920335634071572) (lf 1810525) (lf 1810525)) (node (lf 141304224555201) (lf 8560181044298291658772) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 112711552835717) (lf 9372026939125384740892) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980091061) (lf 16107602032) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 16844980272) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 8560181053094384680996) (lf 3195205) (lf 3195205))) (node (node (lf 1543675913) (lf 9298077834343338311710) (lf 1543675913) (lf 1543675913)) (node (lf 48933703852041) (lf 1144031965982212182) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175112365) (lf 1130538761970434152) (lf 16175112365) (lf 16175112365)) (node (lf 918841536836894748) (lf 140751984590916) (lf 918841536836894748) (lf 918841536836894748))) (node (node (lf 8412526040113556504708) (lf 1135019267558703180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 65427317907527) (lf 1130537656016338952) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135041812513849524) (lf 7969885229540465754124) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 139651064447102))) (node (node (node (lf 4764917767) (lf 9297942725255005323292) (lf 4764917767) (lf 4764917767)) (node (lf 846776247694688404) (lf 1080969475363045422) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832803997) (lf 1044920335768289302) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 747680006079299606) (lf 3482023) (lf 3482023))) (node (node (lf 783713206178758790) (lf 7379472335485979164702) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 17114325151) (lf 123158188703840) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 118757658394692) (lf 7449944167) (lf 7449944167)) (node (lf 3539285) (lf 1153056755543883812) (lf 3539285) (lf 3539285))) (node (node (lf 1269899) (lf 783720904437121068) (lf 1269899) (lf 1269899)) (node (lf 13758980235) (lf 9298122895628379537484) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 7969669054559328321544) (lf 69826438324271) (lf 69826438324271)) (node (lf 107213927809068) (lf 1108004263508508752) (lf 107213927809068) (lf 107213927809068))) (node (node (lf 127005875298439) (lf 9371729710346070769708) (lf 127005875298439) (lf 127005875298439)) (node (lf 9076798002144061571222) (lf 891797947766325260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050111280365750) (lf 7305649321597894688782) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 1144024269602144328))) (node (node (node (lf 13490004103) (lf 1080963976596946972) (lf 13490004103) (lf 13490004103)) (node (lf 1107989974220062870) (lf 8855401021365870575662) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1144037465621446814) (lf 1044925280483049499) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3375389) (lf 140747555340310) (lf 3375389) (lf 3375389))) (node (node (lf 46731190509587) (lf 9297942726354516951070) (lf 46731190509587) (lf 46731190509587)) (node (lf 97926681079912863791333380) (lf 16912924796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1044943975603830854) (lf 16040911015) (lf 16040911015)) (node (lf 3162479) (lf 8781623047872106397734) (lf 3162479) (lf 3162479))) (node (node (lf 1302685) (lf 112162267005004) (lf 1302685) (lf 1302685)) (node (lf 1513271053890756684) (lf 8855401042256591503444) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1144045712696983726) (lf 140746615717896) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 139649252352126)) (node (node (lf 11745468587) (lf 1144014372453990444) (lf 11745468587) (lf 11745468587)) (node (lf 6510288969) (lf 747682759824424974) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 891790796914212878) (lf 1040507) (lf 1040507)) (lf 1080980471888609364)))) (node (node (node (node (lf 7158066364012550996100) (lf 9297870667660967264284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 9371900847131911159852) (lf 61026184060943) (lf 61026184060943)) (node (lf 2056413) (lf 747682760227078164) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 738671708118220820) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10537246859) (lf 117658213859356) (lf 10537246859) (lf 10537246859)) (node (lf 2056347) (lf 918844287226576968) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 1130534359494672422) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 1107975676205858852) (lf 3391789) (lf 3391789))) (node (node (lf 5838659591) (lf 918839887703670814) (lf 5838659591) (lf 5838659591)) (node (lf 57729796874311) (lf 14228652116) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958123) (lf 17181139024) (lf 1958123) (lf 1958123)) (node (lf 3441023) (lf 140753461166128) (lf 3441023) (lf 3441023))) (node (node (lf 10773348923200854310916) (lf 139650863005822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121510599237781) (lf 137997836648456) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056519836713138) (lf 738667307924226060) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1474595))) (node (node (node (lf 11074117765) (lf 7895981168451274506268) (lf 11074117765) (lf 11074117765)) (node (lf 167133284016174) (lf 900819992709759022) (lf 167133284016174) (lf 167133284016174)) (node (lf 6510321693) (lf 1130538756333289492) (lf 6510321693) (lf 6510321693)) (node (lf 1157564759124213952) (lf 1153040261795479572) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 25840603750411) (lf 105564391850014) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564735) (lf 1080981570393604182) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 138004279394352) (lf 7047258181) (lf 7047258181)) (node (lf 3162439) (lf 1153030367264423972) (lf 3162439) (lf 3162439))) (node (node (lf 5972877321) (lf 123155906297886) (lf 5972877321) (lf 5972877321)) (node (lf 119310502125705) (lf 112163608428616) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980418765) (lf 140753864188020) (lf 16980418765) (lf 16980418765)) (node (lf 1135014318951071772) (lf 972886377069412422) (lf 1135014318951071772) (lf 1135014318951071772))) (node (node (lf 10847144907794593103878) (lf 15033761888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311441748167) (lf 140754333794312) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800691) (lf 140746884251660) (lf 8523800691) (lf 8523800691)) (lf 1597632))) (node (node (node (lf 11208302727) (lf 918833290499686428) (lf 11208302727) (lf 11208302727)) (node (lf 9002857884217955877012) (lf 109962840309806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 1130537656955863062) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 972859988790083606) (lf 3211529) (lf 3211529))) (node (node (lf 1155209) (lf 7895981169550786134046) (lf 1155209) (lf 1155209)) (node (lf 140750441922748) (lf 13423263816) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 130852286480452) (lf 7986864231) (lf 7986864231)) (node (lf 3391835) (lf 91264834371622) (lf 3391835) (lf 3391835))) (node (node (lf 10478164998020038606868) (lf 11544100908) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 42336231399437) (lf 123159530176596) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735787) (lf 738665111048454152) (lf 140203907735787) (lf 140203907735787)) (node (lf 13087719592) (lf 140753998102608) (lf 13087719592) (lf 13087719592))) (node (node (lf 8486322024707295297670) (lf 954862088592457772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1777753) (lf 972862741059141644) (lf 1777753) (lf 1777753)) (node (lf 9372058511608756486326) (lf 8781388847497343172622) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1008918479804039244))) (node (node (node (lf 13490266249) (lf 12886179868) (lf 13490266249) (lf 13490266249)) (node (lf 1007679) (lf 9372080992216517935150) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348696) (lf 1098968479434702884) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490077) (lf 1153049058022850582) (lf 3490077) (lf 3490077))) (node (node (lf 117110136283283) (lf 12080889886) (lf 117110136283283) (lf 117110136283283)) (node (lf 12027736542807803314182) (lf 1144030865799495764) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 1098987171132375110) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 5369266224) (lf 3482023) (lf 3482023))) (node (node (lf 15101075615) (lf 109963377967176) (lf 15101075615) (lf 15101075615)) (node (lf 5839167571) (lf 9298239994716249522262) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 1153030365385375752) (lf 62129856716849) (lf 62129856716849)) (lf 11543085091)) (node (node (lf 15772016811) (lf 963875884916981804) (lf 15772016811) (lf 15772016811)) (node (lf 119311441764553) (lf 85221681168398) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056427) (lf 972855590743834638) (lf 2056427) (lf 2056427)) (lf 1135039060579942512))))))
set_option maxRecDepth 524288 in
private def p30750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc70f8da50272392c06e8e951bb2428c323c6471d1141160f28e89208a3a52850d06f1fba0c02822d0451c96037c8508da4a08b13a402c82e320de1a7406f80dd0d6236946ec86c70106411408e8300a15b40a4855c0c7215319cc36150a7885610941e950a1a142191e274805903160b8c10c8083037e411434b869d02d21c2c35886470d8e0c041d79033025a387c071802b0009429674480dd1d2a376410c897f12d640dc16682950459428e27884c90a31428606e8dd88d4706fc11f86958d461a5284fc287045942561d09094a13b419c84dcfdd210141ce1a3851aa08313bc1749040873f122c1cf840ea0830cf482044ad895612b400f505d85c6412c8378fdda0ba1b12211c2e909da0cf47ee42f79d860bdc21190728b2f165c150426b8c1218f2132c26504d60a82839ceb320e642662499016a12f162484750959d8e130c752509383260772848c13f1d810bde761842305ed41fe0c5804b20fd423e28f8570a11b1624275857085ef3b0c17b8eb2a11716242b842f7809a41cc03986630dc21a6c17b906f1d110bde02681491d8241cc039865f0e161adc83982e30992421c75282f905ee0e341ae908b1d92178c7638ecb0c12414e8298546a117422c09e81431c96387c1e78fd6a11709b482f50898b2618242d950878b1e3b2a842c6790d09420e0ff82a0a03b407435b4423a0fa108a840c18b20ff139c0e0507d89de0ba419e830ca0f70e3417c8ea4a0f341cc83bc0730cc61b8434d906ea0eb01cc839c0291d4941c610c81bea0df062c27481c0a0db1b1482e81bea0d7058c834c03d1fed419e17184e507620c02832c48f0819416e82d840ca0c73e9c360506180d6417e09e8e4aa0bb1b8434d505b891e3b2a1e1c3c9078610d282cd0090ddd415e10d81bea0ab1524829c4af0b65108e0a48ec087b7175c2b484b887b30f6421183daa0a301b47e0504f87020f5a826c02700463692825c4e507720c02824c6e10cc5411e02e808084ef13e4030830e84eb09d414682769ff706247fd45518b66091c2a84fa583163e92822c18b043206fc06190438d3219ce3808672a0830f34187503f8016001c095503d800e04b27d2c4dd00aa0702184c2e906110986033830c84bb0984142825c8b7701b47d245b787960c22099ca9b054e2762097c133002604ba2a8c5bb094216da2a6c551093e153281dc7130d431bfc350503984da07aa81bc2cd04dd40d625b801ea067039c09646f58d621bd22eec10504b517662ec84a90bb91c1614087050e191c8e1648fb88d5f1c8c14086b30d5d40c61c1859ea05f06540fc801ea02f013480b502d802a12e2815c4e920530b8c17f4f6b8bda17c47b5502785c60164180502584860a82811c19309ee12e2810c5750cb9407e07783c30715403e190900e8d1b01cc346901d8e16197a353c7010d4d406e28281bf202b15d437746a38e121a8a807d00f202a01ca80cd0090d95405e17182ff00e61afc80ac7090cb9404e19c831f17451c1e0fb822c8dab1c1c36a5011897217f42cc8434a01f062c34a81c08e1f13ac28a47058e361aa2329c70f0ca61b9423f46558caa1c12806c43d0c05402e17082f6a0131c2435f5007884210cc1b4419f8312067a802c22d0ae1400e27585129ffb17f47fe500185c212fc19582f69fff19ac3474ffd8b2a10d27fdc4c1006206827fcc5af0c193fde073810a9feb11d416b86249fe7114c1b44ff18bf611c42e886229fdf16ac2d284b8882b17dc2e1861086cb0a9c303436386c610541b24fed859618927f5c3bd0db61a1a089c5f90c1a164c26784b8821b043400581128c93001432486469fd3120430a8fe7890a1b8a33ac7070ce93f9616a86269fc713040cf4fe185a218827efc3a108113f761e5830e9fb7092c1504fd9848609c27adcfd91ea217a47ad4fd98be2179c7ab4fd781ce04c2313c5fb0c4d3f560fb82129fa71bbc37bc7090ded30466098c1108691aee37086ba9fa31c2c3464fcf8b26176a7e6c4ef1f913f2e07386938082095408746518ca21a4a047c157011d0c2e174830a9f930ba41864fc185d23f027ddc1a5003d1a0e7dd86829f8f154c119465b8cb61a0a7e2c4d10a95180e2fa86029f87147c2b64fc189fa0c327dfc4fb03b9077e0c981de9f7b039c0954fbb8e361b8a7dcc1f704653ede22983a49f6b0ba41884fb39f4212027d8c2e909fa0c427d7c19309fa077a7d6c381075519ae380866a9f57164c2d94fa9889a0da27d3c70b0d6d3e9627e81dc8db31c6c36c4fa38cf21b9234fc7110d3d196e32d86e309013e867ba86e48db7195436d4f9f8d761b8434846218bf618827cec6b70e161bc27cdc51f0a911bee37d85869f3313cc7ca85d69f2f07dc117451d89da144a28dc51b093a14727cac4a9095e15b27c9c49d093e15b238cc4830e291bee38c871b0df51bf608383ac8caf195c37e4f81854a3e027c8c4850e193e3e13c8295046d3e360ca819705413e2e143822e9ef317d47bc46798e2219e27c4c1a30566084a7c3c2eb05da10d27c2c3e306fe0e5a7c1c37f07793e0622486069eff090c7bec1f705660a827bdc14d0892057a7bcc4490c091a2e34585758e121a522b9c573094e15d27bbc0e7003d0e9e1c083a69eeb1c4438746898e361a0a33fc7210cb31bac34444858e361c62241c6590cfd104624284110905) (ReplayFast.packedGroup 6 0x192282ed05d1d9a179c767505d8bd217c4769409f813e007a82dc6471c36371c70c90599fda13a410c900ea0973e542ea501b9f2a31ca807c6c70d3a06fa7fcc4f703b53f8e7f18eb5062a3a9a7f1c329063a3a8a7c0d0af037d387e23c840c9abf3a4c2c08eb68e3713f4187471189de0c3a385c4e7201d1c267c38e1e87b713cc1ed470189ba406a37fc4e11abd1bf602c90a08ddb01a482c46eb808e3b12374c04b20e11b8602c905c8dbf0b8c825418983123f8a1b2c5f506c91b762fc8ff8882b119c20a46cf88a61bf20afc14d02bd05be0a7816e833b06240ce419b8312066a0d0c189034105860a6816082bb05340ae42f585c20bd20b6c14f02d905ae0a7816a8377062c0dd430185c60c020dfc18b037d06f60c581bc8c2717dc30946118bee1842359c5f51f0118162fa860485fb0b8c17e430385c60c0a303c5f50c0d18562fb86148d031acc34046b18dd61ba2327c6b10c9d199635886648c9b1b8432646c58dc21b12336c6e10cd91b2637f86c88d571c44355464b8e22192a20bc71b082d1ab638086ce8cd31c2c33446458e12191224dc6ed0935105e36e84168d571b7c20b42818d5a0a02325c6ab0501001632580048c8b1914002464d8c9a0012327c64f0009415630484cf20a940c62578548a057014c85a501f80b241ba130c2e904c13fd62fe90309fe30bb480f4fed80b240aa7dfc5fb1fd903c60aa80f08b3f17f42cf4201832a080230fc5fb0c3d188e2fd86228c4b17ec31241db8326076a0ecc19303b10d6e175835a82cf05440b341b7832206da0dac191036906c60c881b0836706440d9460d8bf21832187c2e9061d09360cb824c87170bb41c5417582a605d27bcc2a91ef13ebe0348fbe85ef13e417b4ec185a23fc2759c5fb1fe937660368fae8c8f014c02c8dd085ff0a5414782708387070c75982ff00a637620e1c3110c8e070c760833f20b5417e2bc856ca0af19bc35a4dd9a0ae376282dc3cd20b53b2e24a855a838717c40e14ec780c23f22752c083018d3a260308e4b89ea3f2213bc33f05d20f2c13b42ff83863acc75282fe92cf147c2a342ff8c8e070c75984db12ce3a2417f906e92cf070c2f889671d81191e7258ec70c8d3b2683190289d4b0c647524ec7838617c476081c30bda179c7638ec91d960e841e14f7f859a3dfa82cc0e720b11a76358869c92cf179c76484fb079e09b44b3505984da04c282bc0dd062131ce2798c72a037062c10d857d20350bfe171869d0d621b1c17f4fbf832609b47df504da0b2141274ac3b915c116de27c85b68da71c443694e1f9ffa10d4077838a86230c4474a42f985c20be20e0c18b0381357e0c590b5044641b2639c6170ba9259e0e185ed0bb6164c76343c3899e4222188cd5f02920c421cfc18b20ad0c461cf8ec11abe31cc1cf82e90786357c09e81431c96387c03580e7206604c416781710622376427c84fd09ea09c47448235048608644b34ec589ba41c2639c3cd20bd31c60338fb48d7f12fc26b857d0a090e7e1cf8ec08c330e34204439f873e3a246af8eb3009a070c19384db05c604f47258619079e0ebc764909b060118660e185010692416a1cfc1931d66357c02681c3064e136c1718619075e0c0435f8709027a050c32e8e4b1c3e01a41cf83ff20d6413403946199d66070c6af8327078614041a486188d6f147c30b856c8c33064c0e18c7318e21d8c2f685e71d8e3b24765859309f6175430c86171d8a15f44d5862f099e101425c839b073a0f2629084348787070c28081f0873f039c1e4804d18e631c41cf83c31f0e1adc010904d0112007a83ac6f30cc71b843318072a0c301b47d846b78386136c171832720b60ebc18086c10e161adc83d90908deb199437a8504a0831bd43324ec380d64102186c4ef05d241d217bc2e900d60f4418741c383863b0c27782f706260ba48308061061941d6189830ca0c3357c0e1906103860bdc1898fcd1d853fa62318fe883873acc0e190751abe017c74484e900ba392c02282e31d8641bc34e86b10d8e421c2769078a10f3b0c26482f706263b0c8438512a0eb41d475950b182d204b2337c7090cdd1be638086f88d2b1a5411e46a383161a8a0e1c1c31d65077601c80808387077483a8d5f1d123a5427481c2a0f33b241dc8302a0eb41d417b41dd9d8642c40ee8ec920f2132c2f18ec6a163392c76182f7062604f46af81e52162020283ccec309e20bdc18990790a314246765848f081d1aa638d86a90501077676184f103260bdc13681dd20f307946af907586363a9217bcec305ee41e40338dd900c2357c0358e4b00da3a24022801721223a5419e84ef20ea198c370869b20e2139c2db8ec8a0f30bdc83c8ec2a0e3062c83850a58b261752851d0ab216941e683c805d1c96428c02f805d068601d485250a18766428283ccd5f1d66011482f806920f23a2284ac4c90a3e16242a5507ba12a41ea85ac4e1205142ce2578570a1430b8c27490a0a16300e4323c1391c3d0bde17b8d5f1d86191c6d2c2e909de0d0418645bb832616ea0e1c18b01be03746d28dd90106086402881c3215f410c06343ad8742103a1d4c3a908360eb284ec0592139428e0a08ec0a08b0ab4109464785ee357c7618eb3208a428c1a18ec10282392c06f8da501ba3a546ec8647032613c40ee826d0bd23b22851c0810072)) (q (ReplayFast.packedGroup 6 0x19cc35680df1d0a367480a8083005e0dd404e8239018d0316189805d01be36740298e85202a00bc85a8169206638641c880c505ea12647644d5f8186014c0ad83131fda1b1c34e84e920e2030c0ad83131abe391474880df1fda1b040c5805305c641e46cf8083005e045c324491d81be24726afcfed0d82062c02982e300ba037c83c8d9f02d2020c819812d1c36038c83640c382b60c4c0e180c31d063a1c1a08e8d01be3a142c090151b3a1cce1ba86719fc6378a061c1c302b601dc3388d5f1d460d0c75a8e93043201440c5831301be030c0a08e488187368c1b0802f01060b843998e1d07220bd435a866f0c8a3a6c0614733a06605a43994d5f9d260c4c75b8d5f21a63b142ba86ef201e4164769467180a20c4c19f834101be19c46d38ecd1d2e020c26e90d08ce30144848867109ba160476290d10aea020c377900f1b4119c610c80511d5236a4041802f06c2031c3388fa72016124c86850919d323a446cf8de306c21ae435685e50bd61c441ba508988f2061a832c3a3021d417627584c90b12145282cc5f11d6d3b4e753833f1d453ac61c882f49d430b441504e9f80ba40ca74ec4f51f690316170808306c2031435a82f4818b19bc32280c51d37038c8584e8f80fe056a56fc44b07491f4e02890588e371bbc807464b9d8a160432547118af6160474d8e9f1d3a371c75043799b8e3ac20adc1c302b61c4456f805f06f2372438d808100721f4a38dc05f0e36375c0f28ddd1ba6136c2c08e8f0de23e9c06f8d8f1bc63752747d00f1ba90de63888adf06f207944d14e4f818e415c17a4e4d9c92391c6cb805301060d84588d0af018d247674c8e9120ba367a1bcc1c302b61c4456f8379009e017c38d908901be3934206818502fa2c4408e891c9c9b05046d38ecd09b640a43608fa71bc63a9a70fc0ff01e1378e0178ed29b8f164c63943799c9e017c38d8e4909b6014c81486c30d5a393472285811c3e0de256fc71102b6371c56f909b1bae37442748dc900aa407c34d86c506020ecc6f14adf82b62b7c72181411d1e3a2a56fc15b0e22371c832909b21223fb4363869d09d2014c0df821902822b7c74b50c589860be2848cfed0d8619cc0298e450432031c04180df1b2d41960ad90911b8d3a3e8328e8ea123426c72490899d7e41948664ed183823f741804dc78e2207ac4d149a781064342460c9a7023a2302388c71103863b4484d90888fa704e46e347118e22056c0e187d300be1c6c86b81e503ba431483290910272387286bc7d300be1c6c86a47d383861c4485d87d3062a3a1438890bb15bd001600280c695bf41940ad8e53009e3afc274901f0d361b141818ea1023a2b7a86ac2a30385434e26e84e91d6d434610c8f808e231c440e150cf8d8a047418150cd82823ad2726ce4d0be2393a865c58d0a25432627690a4a18f124c80550c59c920c5472340058ce60012831d0630601430e22990c1874a42fe2158368a0bb00bc76984db1d912d161d98b449fc71ab435c47119fc60184388905d1d4e0cac76650bd8b0226aa85dc0610615426e0308710a0df11d40ba4f8f86ae023a637cc6d18de10d2203c2cd1f1d0ede326869a82b7070c02e815b0016008401b8039076e426c096816920de101c85c8dc7028e378e6ed90651bc542e60299079216a3ebc27881db042a032c33886731f4e1b0c814849309ca3abc6d590b786c2402a85ac0531b3a3a1480a8083018a42be33886731f4e1b0c850d00b092640a2203d06f02b6002c02e812d02d2426c1db8711007200dc01081c31bae368c7518e1d01060d840be873309e2076c10a840705ea1ad433780c8880f0e341c884071d691cce6eb8da31d261ccc743509b80ba0edc38881c31fc641940e18ebf21230c5475847338106014410c8732a113375c18a8dd4a10f3e9c6e986f10b02403a1dbd06f03860edc4d1507b935226841b789aaa0f3014c7f686c30ce6031406580830432367a837c07b02b540566ce83611d093e767ce900e8c97405480742a38c960a8a82ec33506523aa282dd00f097e00cc3788fa705f1410e26d90289d8b0144762503989ba06fa807c4bf0a093b5e27a830e9da337741958dd49c43136c2c0902920320de256fc051043206fc82180ca843b16042bf8ed082b7070c0ad8adf043936b67f68c779fba407a56fd04720de017418581e50fa6191c8328de320ca037c0f28e8f0432407c34c86731d4a36b23e9c40d091e3afa10ec1c302b60174185808101be079456f87d3168a08741f48147168e416c0be90328fa70c2c3e94adf83861f4c18e86471bb63a5c6d38e8b0432020c2748f808fa7375c7438e931b46014410c808318ee40cc0b487338186410c0dd415b80ba020402e8adf0fa62b7c399805d06160edc56f8e2101be056a769c3612001056e0ad848b081938867108733a0721ccc0974e219d6e179c75e4adf876e2b7c0f54c7b9d6e17c475a4adf95be09b482e4c779d6a051c70e47d3a0661cce0be840c876f0edc325c31f062a3aa21dbc05d06160a8e75b832b1d4508763238ddb1d2e41647454217a01e3fb20adc15b0bce10342478ed682b70b8c08a8e991bba31dc63d8ed31b52388402984e5010600ac81486c30d8e19cc06380c5042e08740b4812d01c6193c0c787d3076e05b4342864b0546056c0b38732a0df4194750506d8056) (ReplayFast.packedGroup 6 0x11fa883c0b502cd4416215842507ad440e0b791018d0611fa87fc46308ca24aa87ecf2d1b060c6c7a050fb838a08c287cc52106b508d615e860c836f134c0db4231846a0a3c11850f7838a09d287ac62f21e7159c87650f1859a0714877c2ff045d43b616a862483b313ec0ec50eb8aaa43a6162846b0c29439e26881b2a12303cc8484445888a181a872c59907151bee11c86fa9f8f02f47e341b189a206c2871c1c5045d43861438283050a0714117861704e108260fa823904110d96222836487c703cc1ca43bd86fe0f8c1de50df83a240da86ec5c90b9e436e29b852b097142be23390aea0371c5c80d50b5889e0aec237862b05a2188c312852f2169433605490cca1b3068c12b50d789e2144a869c5550c294336050801ea197068c0f450c58486096a85cc4f703b142de2b382d5045e019411950b589e6044a859c4850c2942c60e880d304591b5e34086d6a15f170c30950ab842613440da50a98552112430350a18c12426e0d18258a123168412d508780ca007a37dc5550df541e638a86b108f51bee37d8614a0771acc81d8206a0db0b1430990678cfe05ba82cc4f30ba9415e27c8308a09b3ff42dc504b8882168c302501b8b463de280ac2c904650e6e1cd84349ff313e47634fd386b610d27d8c2131f3b07ec2a34f77822a16f41394ed5838a08b2769c06b06153b462638d9e9d9f1334766c03b036505961a0909a822300f4088815102ca10d2764c0631eed3af627481be9d771a346cf4eb987421a4a758c0270d1a3a42757c04900e53ab626e84c10b021412755c46f0c453aa60338e4a9d4f0e4c8624ea5875e3b42751c6630d350876032821c9d3712a48594e99807e06ca74bc69b0626198a749c04109a609540da4e918982367a747c0731d1b197c745cfd103413a1e353823c878b136c193802709820f12742c52504013a0e257849f0b71393e26084d70afa24746cf4e4d8046011c03946f5804601ca1e2c6f500e50efe1e283bf086939261ae900a9c8f41ac1c6871105f1368e26b857b1b453916039865f1fa208140cd439f89c60e7a721c4cb0a2508fe2bf823e9c4701ac7e64e1d86ba386e263900a9b93138c0118dc89c3313140d04de1898e42da6eec4e10046405a6edc24304e5375e17c8dd58d7a19940394dd180ce3f326e4c2231b5701cc81081be9b53138480b4da789fa076a6d2c581063e1412322c6450cce02726d1d04d2051368602889a69b3f00b4102819e9b2f00cc0d04d93868600ec0f390469b1f01540e04b11807602024c3c05f010124767e886f10a091be601a84c70df21c4635e865103411be61c882f88d8313ac865466fa126076c0da8f7f0365192e0308da489bf09d44c3449589ba192a1d9c6172035085e27480590436085a1bcc0331d6108761158ff882b73e746f140c589f609b47e740c3818a030c6e4815b0282376a0adc0c502b637541a18ddd03861b046eb831309b6037c10e8d8e818703143608dd70186056c0e18e8f1f5e37841bc85e91bb50de67d78de109ca037c6c78313068637746ea821da10e378a063c6e308fd031606180c503ca017c06f84f103b608540ad834106860c4c0e1849500a608741bc80c71b4e020c1b0802f1621031e02f81e509e2076c10a80df06f2031c0a08d96818f014c041802f018e393433983b30d860bf21bcc05306f2374485482fc843b125402981c3018603140f2805f01be13c40ed821502b60d0c1898faf043a369c767808309ca42b210ec0530cde08748198169019242e4339802f0d86419c6d5421d89be014c041802f018e087433983910d86419c711466f80a6368475780832156419a26fc1471b25125606180c502b60d0475181e5062641740f2805f01be368c0e18361010613c40ed82151d721254724804f018e19bc36583750afe3a4a24ac1e501be368c01783611f5e3af426f8e930afe0dd436686cb1f4e1bdc24a900a86f33a9c1d98e46841b08342918086843b020c1b08e4e818b070c0ad8313018a0de47548053043a156c06f8da88d570b1c16f455b805e0d842ad461988fe1aac372455b86ea1b343658fa72012428210ec1c302b60c4c061805f018a367c1bc8e991d52014c10e84f71daa123c03f80df03b636a410a8083005e0d8406390570c320bd21bcc05309b640a436190090df21bbc388891d201e14141bc8eab092b12542ad4379a01e141425e85e71d5a0de475747118b021c426efc0532056087c8554d9f818a367c0ad4c7b8486095a2aec4fb03b503160ad8c7b067e0f7c0628ed3097e030c18981c30aba3a4a6e9c24b1fe931ee3608c7a9ba3391c6d0804f1d49032e0ff84b88193032c00180c88e233a6474884db0bce17b481487110e37402438d4d9f85f60d122adc21f0ab5367625385468d83030c02f8fb08abb16042f385ed1d7a3aec75f84fb0b26371c2ea855d1d71021e04382008abb183c26b821f0aba3f4c28240c5818a3adc1a18eb4818b0cfc1a08ecc8187030c6e881c302b63a3c3608dd71ba60c4c6ce8dd51fda1b0c356837506c203126cec5810afe377482e8dde9abf13cc82546c19ba60c4c1a08ddd1baa13742c0900f0de23e9c6f180c581be363a061c15b0626070c06180531abe3a0c0628e8b06863a3426d86c1205103160e18d5f1d06030c029815b0626031472183b305fa1b0636086c30cd2))) (q (q (ReplayFast.packedGroup 6 0x17c428080231d622d0461983490b02342c6778cd31a3e136c02684bf091e01cc32f865d1f4e402417c9171071a0ebc2024b41886610840ab81551d620da4268819122f6008c09a8b410be20ba400f8b430a3e152c2a38203034a34e4726865f0cc23e9c353918b229616046698d1f1d4e182468b514ba29604d285ec215226134e62808d0b069e42f25a1c43308423ac41b4813522f62d042f885011a7216048c38cd7069e0d845a15187826a17c48bd8eb11a7216048c74d399a16344c669857d1a713ac609a917b0be2461c75891911d22393c8c68691231241242c08e4d1a25464609a81c30b02464463e84d702b631aa8c8c135038617c463a917b230e3ac4726865f1f4e378c6355187804631025a0c13522f617c42bc918700462d046198c411d6314042198429084210bc6378eb11c9e012c0238cfb191a300c0f8821c878b333c1e28c6a9867008c280843308420da41a48c3320eb333c620c4db202d30ce0118c3319de136c0269074986706440aa815706c21f344d0801f034e2a7a5a0d17b026a17c48c38501086605540a88421085e055c1748c411a16463463a8191003e335c1b4834f00820d841d28c33111203ec5a0518d9d62393c02580471a4a32548a28c0a988304d42f8917b230e15e48c4918d199a04f4620518d826a45ec2f89187231a15e48c7c2e902aa055c0c8801f008234e46138ccd026e312269cc2e91a721bc47d3918b1bc604dc6668c509a731afc80784d509b245e469c518d8af2462417480230a3e162c27a8e4d0cbe41247d386f319060644268918b097233ac6f1900f1d4e136468b85931a35462e0aa81570322007c0208c2f1bc6309a726c0231c9a01cc0258049199a310c8a28bf0a31308147488eb10d1e011c02486a7047a0854666913117e1461e2bc8bdf23062f0c5e484c1004e3a348c2c073009246125e1d18305d205540ab8191003e01045e18137230b33345e3518397ae136c0268bd3005241d683a900ea3032f245eb83c5809a0f126efc0831bbd45ee5ce85f117522e1409a8ba50b0245ec0ad517f8b1613cc35b517d80a642b28bdc4d509b2136c5dc8ba122f30f2c7da51778b162ef28bac58b0a9145ce5f58c811d62393c02580471a7232948a28c14a2e30134180516782aa0544020810a9b93147c8114d039a06341c1e18cfe826b372465e85f11b9232f409a8cad065632d2666c15502a60f3409641359b9232f48b3916f00422f3c09a803b195a31a465a87111bc504d66e48cbd22ce008465c8b99026a3334039516f897e32b28b5c1ab0425333632f8fa7004232b425f82f9071a45ac2f68cc50786333209ac15502a6013402580491962321462383cd026a09b48b5c5e7199140d60aa8157096a40d28b3cdc9197a0a6c0aa828902ae459c00f8191032612942598213190a13748b54e8b9d161bc28b5ccb5179e10cc2108cad06d20cac0ad85790a95459e65a8dc9197a2f3c2198421094612c4656836922b615e42a38ccd0c1217b4662515b9bc61ae4356836106560dd26e4cbcf08660554210815709923724256915b003e0ba46568cb1196a0da41b083150f9a45ac65c8343173201348b7851122cd45be25884c905360a242a58213195a0ba465883150a2a078c6d68c84a2d732b425884c9084210bc1ef8ccd0b1e151c3048cc507460e3c3ee515b83220a2414d82130966372425684c922d6456c288916da00e152a8adc4c922b545ae5e7819105120a6c10981510eaa1c9c04c90070ec912b60aa8157095945a626491678ab645962bc8514a2af0a6c148815702a613ac278912f845e035a757c391136137266e48eaf1732052465c4eaf995a372465c803918460e442178421074a2f3c65a900706c201ec4d84dc9995a2f3c14d82911d5e13ac27884ef198232141178cb11b922e641a18cb5200e0d8418a807b1341372602c815702a60c6c6e4912e9d5f32b40108bcf05360a248ab803900822e641098c6922c2330465a832d1bba378465886bd1d8619947578c46a2c70c4c19e8ddd1961458626484330842162428f915f86d2152a8abccad09922f3c8ab85890a3e457c1a18cb5200e010c1b0854b035606944bb5157984632b45e78cc122c200ec5cc8cb5065a37748ab8cb0a2c31324021834322b7456c289515f899245762c48512a2b7163c666515989e214628abcec3026e311a8aac1431845454e041809ca2a300e401d8289052e095c4ed514f809a055c0a980d704562f2c8a6c4e92251452e11e8215226203828a4c31306723aa467b51478642334a695c1491a5545160ab81530456035a8a1c07101c1450606e8232a27f050c615513d829230ca881c465220544ee025839ea273050c61d4c1181ae304289bc4f103b544d63c0801ea26744cc10f8219193944ce2198429084210bc5fb821b182144c60ab815301ad44be06b8bfaa25b322410c8bfea24f05540ab9126a25701fc2888348a253055c0a980d7042a36aa893c1b30322128c00f51258a0207ba891c14917bd1df60aa81570efa1dec00f5121823a05aa36ec455056e1b7288fc1c703923ed288ec09902c114a629485350971446e17682e907a9446626783a2a22f06540c9822c836f09540db511583fa08ca889c5330a4e12e2888c5a70b5a12e2887c46108c62cda886c4a9093a16e2885c34f068e13bc7da51099f46) (ReplayFast.packedGroup 6 0x2f5c667836101ba0ba4646829b052208b460182190f110c36049815502ae0c3467782e90c92064401d801e8c9332445ed8093026a0a6c14482910426070c10280dd045a301c10c895700f61df2186cc9101260c345ed8649026919a60aa81570eaa1d5c00f464989d201640ab815301ae269c60344058b16347a186c29b05220b8e06e822c81270a6c148815702a619243e68093174a0c34677804d229604d45ed82e30386391418d8cd285c704d4202830d05c6024c27884c903c614542c78d1e8c93192428f8135080a0c34171858909d615c40498ba519de01348a5829b052219a4116914d192119a628f8135080a0c34171858909d615c411580e08c930c3409a840505c60c4c3e5409d89d2405a049c09d22960274186809317ae0c8480b84e117ca453c0704093813a024c1ae8135080a0c341718361199e0c8437a8135080a0c34171809306c219a404e8ccf06421b342c486488d9b0a2414d8213032205540ab87ef003e06ac55b466986ba132409a829b02aa0a240ab85790afe0dbc66f8ceb0a3e13ac84a856d0a8e084c315819120ba1fb47dd409d81262e141b08b9c812704d4202830d05c610cc2108093170a22245c98369173a25dc37b4003862a00bc1ba855b0d9a000c334809c92ef42540ab815503221f6c85e46f797420c54017815702a62ec42bf84e11bbe125c5c486cd0d96035c7d386f7042a3b2c805488985120a6c0cc821301262e1409a8205200e28223e6d12f01c11f2e26487ca81270c340498321065a333a3e5c5892005024e186809317ae01348a58bd30f3b01cc32f8fa701ed024e09a8405061a0b8c219829b0512108401180930332282c1098369199e1bd684a86499bba337a049c135080a0c34171843305360a242148421085e024c1098c6f1bba1bd2049c093004604d4202830d05c610cc21083690f3a1f2c0f18c8d009601cc32f865d0cd215d48a9839f0c911f2e0ab8155032225743b3801f035625da374ccdf0dd22ffa3cec04d086610841b48093004604d4202830d05c601cc6ee865f0cc219a435391530f9619260f1819102aa055c3249095034a068c3ce801e8f9704d4202830d05c613240ab815301c2455c06b821522ca08f2374c21d19111926219829b08520a44210842f02ae054c1178c10892f15fc1ba40938dd219742ba865f026a08141018023080a0c341718649092e024a37ad16118f9125e6ee8fa70406008c219842106d2425466f80f7a132402a049cfa7040a080c2198151084231b41b48ccf212a0b848058cfb092e130c1cf8cff191a345c0f18c2b1052024c07b4649826a1014186864905c51ba609a82050406101418682e30dea1926026804b191a31b40f19127008244fa171c43302aa0544210815717c22eb46878cf700460c84171804d0dd2298c1028c7903220da41a48cdb11121f2c3e68093003e010461b80f70cbe01ca07bcfa70c9203dc17a4a6397c22eb46878cf70dd20c8421981550842055c5318c7903220da41a48a050f9a007c0d58a9e94c71ba402683210046055c0a98ddd00e63aec697865f092619a48a98c0d2252035c1158c988dd30d8466d430d826a10143748bad061a336c0ab815505d2064c00f802117c2343c5058c79008229760a18c3694170cb46f046e9861a0a6c14484c90dd2147c2c4905d03c6084c8b649b5936a335c1968d0a936b0cc419b8cd28dd33f3419e86e9136a163c69549b58dd23f3419e91230dd23f3419e89b50292342a4dac6e91f9a0cf4219842106d20c347ff813505360a241b081491a4a15fc4da81e3042631d41028a0a8dd33f3419e843308420da4264830d09fa0a6c1448ba906f22ef42f78515176a078c30482130a990de62c78bbc861b1ba41868379174a2e1437484ef09920ba42198155084210bc0ab8a5d0a3e16245318191003e0da45ce8041230a152c1b08b8d067a06945d483a51d5d298e3748a5d0b12147c264843305360a24210821322bd29761bc8b95174a1ba409a829b052208bc5d8821b0afe2e945c2843308420da45ce836112da29742888a62992b051464a4379826a1ba426482e908660a6c0aa82890842055c1bc8bcb009646241b4914b00e619742ba839f23062f92810c07320420e7a8c4c37917b60cb45e943798dd20c341bc5187828630ba8c2c4c90536055414481570a3e16242a58517042606940c8801e86f304d437484c905d210cc14d8155051210840ab836906f2460e28f85890a96084c0c890bd803e069482e437980460ba40aa8157217a064400f80412306012c039865f0cba3e9c2ba839f1a26337c61d836106f241f46925183a17a055c0aa82e90322007c0208c1f026e05146218ec3192942f601190bd192232246338de19da23e7c6f050bd8046012c039865f0cba3f442ba839f18fa3b4466f46e9880a04d45f08bad1a1e326466d804b00460d8419680730cbe19747d385752016124c37481bf217a30328bdcbcb193a32346ef8bf6a2f312b42895173845e44c28a5c02300522f4a7ffc14919ad3ac616f81869c9b367c69ccfff0139345e02081b6986715d43748c0c97bf13ac2b64bc383c614525a1cba106322e72202c40516832d045d2832b17392d06199833919a5101609a917b0be210145ef8bdb0b02460c5e18bc90982009c8c290490de6141426a84d922f245ca202c13522f6)) (q (ReplayFast.packedGroup 6 0x2f2c5f583270dc12e16049914300c62e145f2c02317c92e1604980451416450c032858b1a0e30bc5c29077193130be254858b0af2147c049804508520a4419384db00e6412437985770a0a188c25e85931a7d30462148291052e10bc2cf86090c452f9609e8bc697b712fc8054bd38a3e185c2c5856e9793071c2b84bc18c92151a54fca9f064e2e161908d0e953f33dc19c8cee94c72fd48158c7c9417024c0388a049413138c1cf81bf04462fea502c06701c1269e7d9860692ef45ec6424961807e134410881b292bf01dc3f0495d81b2024a4abc2231481247614484210a9a152c267860c911305540ab84b10966007a3f0c0df01251f662148115085e0f74148829b045a2fec6588c851982332411183b914d11f3627985708f1b0c4c039478982aa055c0c9806d003d1e1e01e80ba8d1b131c01a868d033d1df611184e31f011dee2ba81ba8edb034c049476388d605ba3abc06722611d0e19091488e670104893472980ca035a37eccb51a260e7c64846f78552181a366c06d1b4d1ade18f8e208d2b46045f04669864237722adcb990ab619a45d8857f1749192635b81128ab71924049855b171201940318291052e09bc3348b9517320a6c1488bb1045e086c1bc8a488cd319243e583130cd119c610d8695073d19a632480930ab62e240318b9100ca2e540338ba117321b8410b8bb9176213b42c4851f01a615c2324c0930ab62e240338ba100ca2e542748b8517322eb45d28581063e056c5ce455b817a0382256c35f082d125e2648516880b0c9437e430d806a131c3668ed0826b0144868409381260c3424b84ad026a343c0f2905c826b024c1868193095a334c0aa81570a02156c09a803b003e0ba4677831905d205540a881530e521d0c3b18345080a1dac1ff812d0eda04746284405871a03ec8b38c2e826b12b409a84970ab6024c669851f086610841b4829b051210bc10986490cd2257401c807d12b61014177854b12c2133c1d5455b81260c340c984ad19a612fc5ed84970a3e10cc2108369026a0a6c0aa828902ae078410981c31b3e3f44378807b003e0ba42518cef0a960c6426d8579201d12b6049830d032604d40aa8157095a156c0f281e10ce20ba43ab46718ce2336c63c8cf706c200bc10284c7033e0c54366cf9f201519c62198429084210bc2c086e90ce2378c0ad86bd09b619447488c6e8ce3333c63584db1d22130448e455b8ce21b342ad86e9863e0cac667455b8d9a19c4186849709ee076c10a84ad0aa606e42ad8ccf0dd2136c37ac053010642b22adc15702aa0c340c9855b003e04d43388581092e12b4219842106d20a240a8829102a60d846f187e10d72162c356837b08f23ac22adc1350ce2160404984ad05360a2401d82130ab60d8439943758d5a0dd2366c30d0126064c24b84f702aa055c1748787003d156e01d855b00fa256a338c30d08661084049819306d2125c82e8135095a0a6c0aa828902ae336c1b0867105d2007c01d821318f208148a8467199b605540ab8cf7062a1f6c3388b3e895b125c25686cd20ba2f82366c30d095a024c0c9815502ae1b3401d86f48d9b064c5e9832b02aa055c36686f58ed2007a366c03905120a5c12b807d12e912b6049830d03262f4c09a81e503c22f845e4807b006a12fc0aa8157003e0ba45eb84db1d16369224bc093061a04d437a84ad03c21b3424b8bc917c22f945e9803509820cac3bd4497826a024c18686f5095a078436682890536084c219842106d21bdc3be855b0656125a3bec093061a064c256828905360784109807b0ef91bde63c8cdb040a0d8450446cd97b6334c6898d0f0386393c19783191a1633bc13b85e71a351a3e743868e895b024c186829b05221bdc01d84ad0d991bde09a8093061a1bd437b829b0512084c4af478780fa3f223bec15502ae44d237bc2030efa1bdc324477d8076449a37bc55b0dee0cac5f0820518f11bde0c986f68ef73a2c35f46f782aa055c3b489a30ce301f400f4497840a0d8463c8c7d0ce2125a37ac093061a0a6c14881e509e21b368a081da8c932f6c10281c28ab71bd45e9400386c2000a186c6cd05361bdc1868135052208b43be855b2266191c324872b1d221a4435d8de322591cae606821919311926633821917e9191e28f908c8ab71df4148829b045a0a2437b821302a2156c3bd872b0132401c3c3455b861a0a4414d822d0ab6024c21981550842055c1b486490c8e007a3bec291053608b42ad8093026a2f5c5e58bc104320ba40aa81570c8e12b400f87891f91191e03d896e8ab7024c09a829b02aa0a440ab855b0d9a08b43238bcb178208644b7878d0eaf01ec00f464785220a6c366822d0866156c14486f704260c34049813508421df41b4875706c21f34323820500fa2812323cc670c8e2fd42748083043242b23e6c15502ae1f6400f478980fe1d623bec3150eaf31ac5ff8c89040a08644e8475585360a448b9455b8d9a156a37ac20518d5156e258828905361bdc10984a3086610841b4854b0af20c3409a8291045a1bd43c79133212a156a37bc30d012604d4219829b02aa0a442108157032200ec1b484ad003e1924366822d0dea1e3c899908f0af216242adc6f719322fdc644831f00a6156a37bc4e904322ffc18a815b18191bd65e58bc104321e3a366c0dd012519261748093026a) (ReplayFast.packedGroup 6 0x2224039865d0aea402480f8c850326007c06d8bfb205633043b482fd0b1215c41d78ed50bb5209e0c48cb1084632b401487ab99921e7627290168cc700943318cad005232d40c48cb108460134264843305360a242108093179e0da400b801500e6458c1b0865f0cba33047d385750a3e13ac84a900b097245a410984c303c63314642859321023322331c18900e20d1a211c3211969062621181891959108e211806705d202dc3c48c85009600943ce8cb9067a1f2c6608a090d361db4331479d884601ac3d5442385d202dc3c4802502aa055c00f876d195a06242118cb90f3a1eae09f8c468f3b32e4656819118d2131c04986f91c8e308a211c291052e108c761833d04f21eaa0c4c32d196902de0038093007a45540038093007a062405b86eb227e050c0038093007a00846d48c3a8e03197c32e8fd1201240a424984e1033e31f2379c0db012502de01286f309e2001c049800f0992147c2c480b720451bce3798189000e024c006800f004a13243808c89191a0c6c01087439b523272379c189000e024c006800f004a132437586f30e03147c2c484eb097202de05b851f001a003c324c289084215b43248c108de7008402580730cba15d4804839f1fda33ea375c6eb06360cb467746eba28e333a34ac4c905120a5c2c982570b7102de2a380b70a9106260a18188897b163c82a43c5898e365a0c4c025000e024c01e8189227907b60038fcc8313001c83e402580e200945a0802519b60cb46874025804a32f466d8029078a326425e8cf7031213a402580730e8630cc32e4189804a0f1464c804b03da01c40c4869518f112f601283c51932012c0f68cbd19b600a40a88157097a001c0338189181a01cc63c865f0cba08447d38575017641c41ae90c6897b0ba401281ed02aa055c25e8c790983064401f801e897b07b41e280251932012c25e43c5804a07b426082e9078a1e22260ccdb005205440ab8cf7009a130463c8211007e02ec1ae879c8983013425ec189078b00f452e418999b60126263802902a2055c039868d0cbe080c7d38e490175009602480250052334a012c049004a062425e804500ce32d41e28c90897b06240248c91009632d426e9129078b301c75186ea836f012c380418983da00941748789007a461c024c02503da06dc0c48007007a00fc1e288270b0212f48a284c100921afc89c4049800e1bcc82480730092050c60c8ccd227913066358c270982337c26b8505123b1bc47e88ffa897b00fc48e8c6b17fe130425e491d8b02001c01f803d123a054c35e8fa70cca1bc4039900f008e012426c8bf1182a09b481f491d897e160417c891d0cbe01cc023804907ea2fc46668c0a923b12fc7e8891d0de64124039804703422fd248ecfd1097e24740d08c1c923b403c26c86bf1fa212fc1748ea7034231f46408c7f0a3e164c2679022904f07b40db8189007e31a48b780db17f612f60238e8e878b07b40c4803d000e06dc01283c500e6012c0248c1f1886333464a43c583da062401f81b720921bcc1e284c11d190f166358c6918ce12fc2c084dd0a0906260db802505d205540ab878903120d741e284bd00e6197c32e8fa70aea256c8008c6b19120644375801f00ce2ffa25ec15502ae0114025801f0322319a1e2c1ed036e062401282e90f1212f41ae865f20923e9c379895b20023ab46444189804a0ba43c481b703da05440ab80bb04060f140c48691209212f6039804b008e036c5fb43c582ae054405d821105d21e246348c670b02012c26e80730cba41242ba86f30dd640e480783c4836f009417481ed00e2008401480270f1206da1e2cbff042a1d5a0dbc69518d500960f684bd0a3e209c48e8021005200946698581078a309c10881b70bda338a48ec91d188233ba48ec91d1416197c039804d153f011c06d8c02941710cc0a88429084210bc0ab8fa71fa241d4800835d0176080c1088189188231ba48ec03f007a247432f8073009a44fa48ecfd1123a31ac26081a0923b3f4425f8c41034231b2413c15102ae32c402684db0eda01cc32f90491f4e3f44379882712b602ec01e916f195a308c28282f91d4e15e41c68cc520aa24724adc35d196a40046564827840608440c48c68897b07b40a88827097a310467d8ccf0d7e12fc37886f31f4e412417c8073071a0124626814320d230aa25ec001004200a40128cdf0afa333c1e28c27042206dc67184bd1b46334a413ccb109b632c480b876d805232b23a1c04b000e0084894469583de25820f6c0931416450c03281ed153e1a545e58c8d1bba327234ac093228601940f68a0b153e1a540318be509ba024c02280730cba15d481c87430436405c65847438126018c385c13d18b51a560498045197a2f8464c8d2f004640820f6c1ed0a3e024c8a1806300ca282c34a876d0e1633dc64c8c570dc21f3469a470b9416450c34a8093008a1c2c34d9049229601ca385ca0b228607b43b6851f0126018c03287cd0e1632347d28c4c8e17024c8a1806300ca011438546958e86343c1938cee83db147c049914300c601945058045178e07b40698b8483db15e4049914300ca282c00a801700e2054429484b909a214dc1a48a9f03da1a54413895b013226825e3c4f30e1633dc5eb8c8d189a33bc01183391d463e92385cbc7004604f46218c510e1631825e3cbe1178e)))) (q (q (q (ReplayFast.packedGroup 6 0xfc5c98b9900422ec448e86be804300542ad802505d2011404e8789015605540368193219a0c4c5ce833d175a12fc010803d171a00fc5c98049176a133c28f91770a9502765ce833d175a2e645d2858106262e5426e8495201e2e2437780670aea027427a87571f6a08541e681bf00aa2e4204ec0670ea9011600a855b01b600540128045175a3b0c5cc82e905360a4414b8b890f962ec4119821f1f9a16dc0368046808b2d0400a855b004a01145d680db03da2e245cc82e905360a443c48b95045a086452f4045802a156c5d28b9d173200941748581008a1e245ca80db092a2e22022c4bf000e0a2437886bf0a0a2ec426c8ed707962ee2012c0f7002a0274012855b16862e7425f8ba109b62e645d28da50de21bbc804804505133f4425f8021007e06845c940458512011481440f781ee1f82144c15502ae1f3c3e8801e81ef009404e828919de1ba407b4289813a009407b8319063e334a07bc075134500960128015175a32f414d82910fc2017c02d822d0e5601d44b7409d92be00941a440498e223a9a012c015004a0d0c1bc8015004a0d0c5cc809d0092147c27580f7002a0d0c088c0db0ab5027600a802506862e745d28b990ab60c4c264815102ae064c278823d013a04442c98289176215fc3f784b905ea16cc34a852d0a5e1e1a17ac3ff074203145c6813917210a262c98bbd18e60ffc1e14111972600d4263829f086605541448429052e10bc12c8bb51c321a4435d82f91d4e0e340888b8c813b0d0c00a8b9d0ab608f45c98313099202745de860905ea1af432880d9078a080c5c683a109790bd601a84c71c360be41ae838d20a502765dc85e317690096264802521ae1f2c04e40b781be07a204ec0250992005414d8291052e08bc04e80b705ea016c8998075092e13b4138896885eb005402440d9806a131c0cf40b7802a1324012809d012602dc01b8048816f00942649178813b0a6c148822f173232c46428663013a024c01b9178813b32c402c8cc102a6016c02e8bfb1412311c111869b219e23ba012c01505360a4414b8589004a13c42768509045e0274049855b00b6017413c896922661f64623409d804a13c42c48015016d00962c4858f002a009406c8755013a32c465a8cc1190a32b45fd8059062a1bfa04ec09d012506260aa81570eb21d6c00f40d9977a024c14d829101b2079411981da804b162400a829b0522009405b805f00ca2e645d08ba517622e745c48233062a087c52f40b7813a037c5cc409d81be01265d08ba517622e745ca8315042d009626480150ab601d428c4015802a1bac0388025140a024a012c0db05d202dc3c4802505360a441168311002a0c4c0128e2305d202dc3c4818922660a4414d822d002a0c4c14b89b50b6e011e13c8a40802b011c04e8025002a0bd411e8c6d016e333c54f804885eb02740238015016e05440ab8c8d00960dd41088ccf017600a41ae80730cbe19747d3857505ea402c840838d0986340a1bac047013a32340258189002a0094636802700e619742ba839f19f6147c2c484eb01b603de14d82912009011e00a80db05d202dc3c480f70096011c5fb40f785220ba405b8789053608b40c4815702aa0dd400f81911112005401284ef211603da1bac015004a0ba405b878903120a6c0a8829102ae01140358067045a0c4489980f7042202ec1ae8423005201cc32f865d1f4e15d417a900b06ea0e3424984bd037e32a2211c13d18910dd6014900b0926130c0df8ca0862313bc84b40f7862203dc66986fd00523a8a188c15102ae31f466f80270d1a01cc101865f01763e9c70e40f782a2055c2bf80f7040602ec1ae8311073e0dd434c431198ce32240138dd51c3503de3388c670d1a322200ac071012628140c4809d0126401c0228015002e0094264807117ae008c039865d0aea03840328c8d073e33ec28f858909d60c4204ec09d22960274013802901ee31aa188c56d0a8e1b7c25c40f7804a02740148189047a32243e980db17fd027607b8423009a02dc012809d047a036c039865d2012298c02680730cbe3e9c0a88157202e1c04270820301760d7470d8cde847b078c4b040f788460094264851f0b1203dc2a380b10a9103de01284eb0b12147c211804d016e132414d81510522055c32480730cbe3e9c2b8821501b608b4811823d01760d7407b804d00e61974804901705fa13941d78ce718e633aa11ec04d084601cc33086a70312080c1088545047a0bec038874306221f443ed8c83068e0dbc24787ec8e870134039865f1fa242640cf470b802e40b2324c4eb0b12147c25a84b70c911b7e28f82890842304430b81128847024c01284230e16018c03284eb0a3e162402680730cba40242ba85710ada085475e8c430dbe329430b8ca88e1713ac28f858905360a44802905d09d6162428f8bc90125108e02680730cba15d404981890e86108c034901709c21c2a3a1c09300ca0272331c4e109d23272211c2fb12ee44cc75e409d813a1d0a0c4c0250992062466084eb0cc645720c4c76d031232c42118da88cc706246588423004a32b4014866309da1eaa331ccad104e198c00a8017005206246588423009a00942648289084201cc80b865f092613847d3900b19820d7428f85891781198e01288270cc632b401480b7031232c4211804d053605541488157206a) (ReplayFast.packedGroup 6 0x3eda374c3130dd132e60fe80a51f1d32d626684cb04b932c62a98cad817a08c2654c4af094e176a652c3ff07023eda650c4cf0a9106be0d7825c993b43b43108471193313ec2ed4c7d8c2e31f264ac195032608ba648c1d121be018c1184c8d88e2189a644d0e9058a11ac8334c8584ae1c240d94c8389a21522640c5ff210531fe30b82a118fb089c1384c7987020ffc63ac453074531ce2648c6f8a2a31b6253854898d70494090801e98d301a411648c18bfa2302633c233045a13dc8494c6181163a125bac3f516e92ef622c852d17792d1622d82b51689316e2d785dc98af16840798f84981b1c2474c8256975b11ac1628689090a2eb2384c25709a6096a0b9c1730e111e1e121878683e70964150819903e6081a3adc1050bba0974123875a87cb11a41f28c0c98a309642688a04989b0a9c82541df83d607c402f81de98931c8432c83c4988f049c6034c4381fe096a620c0fb17e930ee239812702e930de2e88dda98670b2c31882de985f10b420f83a487b30c141ec4c2b88ea3e1a211c4690845309e22180fb02bd2fee0cc8bfa977b17e40f68eb308ea13cc5de4c2381f63e1260fc4ab096215b201bc2b3035600da60ec4f10a2930661548f7a982b168412c4c1189e207c2606c37f084519fe162846b0cfe43a2605c3191af1301e121826e92bb0aa44ae4be581222f925cac2a908922e525a1cb43037d300e28484b897ff0a54109477d88ae1df25fdc0f304ad2fde27685d697eb0aa47bd868120352fc61c5843497d70b0c857424f849e0a825f2c483037d2f8673e813d1b1100de01b821297af08cc11684f717a7017c849496b85aa25aa5e7c2d31ef91f3e22b87ce92bb3dec7bc80f312b92f2e12280e704ad2f262e88626978f16f42ad496b8ad615a44b54bc189a2097a5decf8702252ee63048207033209625dac60904b52ec62dd83d88cff19fc0b64bad8ab63ddc0b64ba9832e25da5d0c5671d652e760e98f96973343a47e38762972b181c38c81be972717fc0fd82a0972307d4103495f8172257a5c6c5a103352e2612086a8970b05541228f7c969711241548b4302bd2d16080910696871c647bc467d8d4219f25a0c06903b52c062d9825a953f03f4080801e94c70a5411745dd856a177252fc2b3052a093c1094a5d852a0a1c14d80ca94170a541438258922b2c0408e89149413091c2cf4a0584b2096c4dac041036525de122801e92d70acc7be8f8d048e12e24afc45b02cd25762d0825e8f57173c3d5491d845e2474119495b85aa17ec2e785c901973e3406582a0923b019484948c1848e0a82444c2e90689209e250849d0bb516662cc84b88fc30d3c1a280611f691f6604582008fa711d416b86268f9f04140b347cb8ad612e23d5c5c909711e261c183a28f0f0b3c150477d8566041405c81668edb06a40f8475b835212e23abc1a303e115862b0856509711bee16186fa8eab0aa481d47438bee3fa21bcc2c906f103de18c80f68e5701443be471b80a6428a388c4db1b49056e195815a8e030b0c869428988c20a2237fc46922411bf6235906c83370acc84d40318062066a37cc05120e11bae15285b68ab711ac2ad41bf855206fa374c0351c351b7e2798bd28d2b016475e468d80663a9a062c3cf0189198e2f38f6a846b117411a466183ce3b3a32fc2c50d121214235855b02da16f408a83d68c9310ec1b784808b6f111c88e41038206059a2adc2c50c25136615484490cf23dd40af90911ef1110622080fb0552057a260c1c5206d12f623782d10c4512562268490886718c47df442f88c210fc23f44239fd605b21e2c469023a05b21bccf8b05bd0dd623285f709023fa437185530d121c8c05e816e862311fc17acfe70c250a261f08f82847b0b3476a41ed88ea0b5c3114085845e08cc0429086837f11240b0418985aa159c310411185ae41ba07bc4db005212fc1fa83ed20c60be204ec4ed0a3101b602e8fd680930fec1fc83ed169500960aa8157098100862679052802b0a6c1488015004200945cc8ba900922e245d28b9d065201b45ca822d0432297c00a8025173201245c4806d172a0864148829b045a02745d082e90042055414b815701ee04440c8801f00d609bc5204111802a0084012809d17420a44024829b00da08b45cc8b89172a086407b8153022201ac1838b9111de0474534411185220a6c11681e9031103de5cc8b89172a0864148829b045a156c5ce8ba9084210bc01e8b8d074a0e44533406d804200540128ba9174a01b42ad809d17422e7419482e90f1208f401e8b930df22e3204ec06d004a00545d28049171200845d48b990ab60c743e98b95047a2e4c5ce8ba9174a0c7417d8429085e131c01a83470df22e347238b9107aa2d12036c025002a2e940248b8900422ea45cc8bad0b020cd40368ba100a6136c814871b173901b60108015004a2ea45d28bad066a2e640248b8905d201b43c48b95092a2e72036cba9174a2eb419a8b99000e2e741a784951f822e52024c01502220096012805b12b9009601287e100c20084022c04519e633bc1948cce808b011466b831d19a5011618b83151a15009601087e1053610a4148842f02a6018403b805f00ba01d411683d512d623046238c4304322fc2010c021004a01843f04021802a01141898025173a0cf45d682e9013a1e242ad803d171a)) (q (ReplayFast.packedGroup 6 0x17fc2fd82150bce329c10d8d3b0be313d42bb43058aea321c2f38ccb0be232ec13b901f196500ce0f385f90d6a0c1465f85ed198e134c2f38ccb0be232ec6578fab097e0e3417c83a100663092182c6ef03c2079c2b78c9b060a36b467c500f842e34c2182c1e70bfe10c414f8427083e064417483051a6e0ed62688da6860b079c0f082e90bfe17f41498299032216f413883050972134c2f18d32860b326c14e829309ea08bc698821b147e0c1419f8a451a460ed40a38c5900da30e22b7c56f05d217fc21885fd053e109c20f819109a2369c25c84f5201e179c674500f8d7e179c69d456f8bfe17ec83e86df0ade085482c8c8b210e403c279905ea0b34164668900f0b0233c282cc5fd0bf61a5434d86c5204e0ebc84585e720b233a2845c5fb097e403c38885e70af2357c68e456f8ade1b7e26d84dd191d15be2ff85fb211613cc2b78579201e1b7c676508b8bce33a468284bf0e223472843c5e7194d420e2f38d28a0fb41f467e86bf19a141f683e8ce1097e1c4468a507d8d7e085c645502ba01215d47628c9f2056323a345ccf919ba0c6c5d740d989d21be434580d88c6f0ac431b49a786de269a83bd0bf075541d62aa874292d717ec4b54ea7859a3a9a81bc0fb18323e8c81b507185663df45c98570a0df01740ee466d828e38f2249c02d040a454c837866d09261a446cf506f8df2454c836c66b0d3140ee81d8f431e520ca47a450698282357281dd03b1e6e0c547ac503b85f60c7481d5067828239da831c04b00e5409e2749026a0a70ca418e8f28a0773cc418b8f42a07333bc38e503787c210ba81ac44b07453f9e23284811fce156a20ec42b083a0e8a17ac46305e9337e0098cdea05b06040854fb385563ecc16f502182be0a944b146378c6e18321d3c44b07fa0e9a80dccfb0dc90f2688c85470bfe0f22808c587200f195c373500587f21042801c4ef06113ed616290ae9db318b476046af8bee07d4357870087cf11841f3847e9d0f019489b4d6d85860c4264acd6d06660c9c77e40f7809a03da35bc0530d6d0dd61628374810b32540424e858566428226fc11509bd269e21e89a69c0f31044a4474585861d126f4c4631f6a11fa05dd0030175361e6b9832b1b0d37967428de51c0e086c6f44e859d0e3a1476c4605854e1812801c01902153ffe15281608c2311fc37186e5090a19e4308815d10653fee2318465119928061528a009feb004400380ba87e30fc440b4fed8dd627aa7f5c46308ca11844a74fe98cf211027ebc71906c93f1e03490329f83091c2d4859e861f01ac1874f7b89fa12e26b6cf0306363c3a6b5cf771ae63dec6c34d699ada35a418c8d6a9f770a940af42f585ea12027dad0b30dc53ece146828304b13e7e1238ff481d703ac0854f91852a090c48e4a01855228026eccdd903dd3e2e005824501fe32123e7c2b50f9d387e1c28e1e9d77091c75d4f8386663caa3c3c1530f0d12d617684b50956175c1e94f8189b21b92351c21b0d453dde7bb8f3306363d127bdc3191af53dde19383331e453dae268854e81e30ad454f8ba901e13c6616291029def132c26682588d47138c3514edb887a10e45974893887e10ec21c88929daf1364423431188c60c425f8c2450532091c5f84ed585823ab2758c1911d61196e232865b02d53b460d3804299c7338c05d4ecf8156007a70fc2451c3d3b362688ecc9d971194880816a9d8716c412c4ebd887a10fc21d88989d7716a47fa4e47874a09541d1439d8b5228121cdc39d0735310e2d48c42915310f421f8439115138867238e209d63064c0f44eaf8cf21baa69ac2d10b9234d2756c465220205b2753c7ab0c4d3a862fd82431d413a6626b85049d1f168c8064e8d887a10ec58d4e8b856a05444bbcf8d12ee0a82743c21f04323bda742c2231e311a0e254849d0b65106e240868302dd03c60b3801f083603c2727c25b0b262c063848b009c931ac42084e47933a0a9c4ac4e45896a12ac2ed4e21932a412c4ce4b99890a1a240fb82cd1731257e16b895e841302641044e1d85820f1270dc4551fde183270cc7011f2211126f0c1cd03dd37762648f9a8b6b134c2da4bbd827238f22cccf870b3210d24afc1530bf63e345de424d8b36093240dc14d029e206a081c2b912bd02ce22b82b90166040a681c2cd1a0537561118eda808301041094da789f240426d2c49d09a2077a624c2c5189242ba601c2bb054114362868c029b47084c28f8d9789a2151a69fc52f0a821eaa2cec59d0712093267fc2c919fd34d612582709a5f1a242428b989a5743240f74c3b8322064c0f54bdf83de2f7c1184bc985a22f2233ec4ef097116de1678c3a8413082433e85b6880f07142034d25838a08f41188c7d852a31f268dc2cd038a346c32c87210ab643a42de855321dd346e162846b0ec605b405e811518c3318411e4a6382d6045487b84c10c2e298a630c295098108a61148c609a2f07441164d1384920a82687c4cd0369340e3448485175a0a545cc4cff83ee33ec38e8685173133ee154844919ef3dd43034b99858a2e62084c039021133ce24e85b499df19e40af4ce785920b7a671c03f007a095a3e5c5690f95337e003810a99b70adc6284cd79fee3212667c2b7001e4444666c25b00820962664c03903d133160b18c0c998311ac162816c8ec70b143b14cbd820e) (ReplayFast.packedGroup 6 0x40a211fc5ff0bfa17ec27d82170bae0ebc0e2917109c215dc69840f786ba153a062c5ed00aa08fc07b80c51a4e04f462f85e71a7a0f3c10b40c580aa0b8c12a80f7028604f461a8c1b018a179c61f42e38bfa17e42da423f8bda33940a48143027a33646148c4b07423f2a10bc5fd0bf613ec2ea41c189f20f2c2ea417f8a0a410483140738d8e19948314055806601540f7406d80661a2c039405580aa00cc145842705260a642168191099a177c036850909da142c13881c102fe0f4c11f82df159905fe2fd817f15ca2b842e18d4082ff17e42fd863b0c7a05fc09741c1832213342ef81c080db064426685df05c6015401985ff0bfa12e40368cd10052085c170c32d19e1085e2fe85fb042e17541e78404842f323c0258d051d4641fa036c293053201b418d830104e2085c14c829304e217ec17b82e10a221eb2170c299052609c421385fb085a0b841e9823f19550bde3db85c305ed085e6658ca70f5a14441da82171a750c06036831b0bfa17ec2ea83af079e15bc17bcc77204d01b62fe85fb191613a417b8ce90baa0ebc1e7806d203e3f748b842f7991613a414982990b7a41fc138869b0d8a17ec3db804d0b860c041908cd485c70c1402a803303222ebc26685df17460b8c17b8b9e85c72e5c274805917360a7414985fb053213b42758271177608bc5d9908104361a6c17186c5075e0c0a17bc5df17462e5c2ff85fd0bf612e417b8bbb076201b41e785d4876313a402c85fd0bf63a942ea42f797362e5c2ff82930bf60a642de82710be21eb41d8851105ed17c65d18315174d177e2ff85fd05d219f22eec5ff08620a7c213841f19d233441748da68adf052464b4405829233d21dbc4ef03dd0ed62fd8c1e87630a741498553043608bc3c243058066449217bc56d1765062e1998cd080ab0a64149826f0066109c21681ef00aa062c284850b09d613bc1ee82f71776329c6318d05080a34a411f8d4085ef0a74149822f053209bc17b81c1060a3a5462243058bf61b845728ae305c6155462e42f7853a0a4c11785fb1966323c67e821b05c729142e18a4c838301b411f8d0919da0c6c5df418b83220a64149826f006607bc26680550bfe17f425c81ef0382109c21682e907ba0a64149826f05c6062c17b8bbb1a0a0c6c67442f78bf60b82171c299052609bc288823f084e10b417483dd0bf63504170c7b70b861eca11fc5f90bf6123c31d41c185320a4c1378427085a0ba41ee81c1191e325c65383b10f650706174806d084e10b41ee81c118c6315484e8c4e838317ec3db87b30b862eec09f8d2883170a64149826f0f5901b60368bab19ea0c6c66c406d80da2e7c1928cd080db0c5c1988ba280ab17f42fd8bf680670784019831300da070402a8ff903160a64149826f084e17ec21683d50bb1062e13b8299052609bc0c58319189617f42fc85fb0bda175c672849d0b6604e41d08c2883170a64149826f0bfa17e42fd8c4f027230b42f685d71a0212741d085b280ab01b401980550bce341418c8ce880ab0704036803303c20184174803b0bfe0a7421882930bf6064406f80dd045a023c00f80e300aa17c411f405585c20cac6298c9317ba302402a8fa5031600bc04183b6847f322c5ea8c0119c2020c39541c180660c4c0e0823f079a3b4a11fc0330626070417b806d21060704019831305ee01b40f383351eb507060368033037b06f418f832b19a106f6678831919a906ee2f38d1c80db00cc0f081e700da06ec0de8c9b19f2407c34c86a7197e0a4c14c8271038213cc698821b047e34420e0c5fd0bf6175466e83cf062e348a0deccbf19360a7414980dd045a303c10c8a408377079c0f08c9b18b20a4c14e829904de037411685fb197e303c10c8a4d084e05d4474846b058a17e4525828b037634cc2f185a31452184c52185dd1dae1c720ddc5fd0bf216d412a8139187101b60f38cbf03c2326c019831300da06ec10d82191a623aa460741bb81ba0a64149826f053a06ea036c1e100660c4c14e829305320bdc138806d01ba06ee1168a4080db079c65f81e11936086c10c8d31184a303a019c1e700da00cc0dd8cf8806701b40f380330aea078480f8c9a837701b40f380330aea078464d8cbf037a303c10c8051037506f60f381e100da32fc01985751936309469884e3043606f2036c0330aea07841498299060a01b413782e309ba3b140e08d8f0bfa109c2fd842d17e6016c2b78c63076a313c1ea80590bbe0e7c2798c5c8adf3154213842d0b7a42741eb81bd189e086c74e8c5c83833b1426e8fa517e6407c0de8c4f04360cfc7548c5c80db078401983050ade1bc47d381c109aa137403686de838300cc2ba86b503820b8e0f08033060a1a346518c210bfe0a7414985fb09e60b8c2bb4ca3a05641f2610c1e1210d1a360f083b5210d01b614c829303c20ed413882e9007617fc2fe841f085a064425c8c8b09a606a4651868d184201b407383cd20c90ed617485ff08620a7c213841f03220ed235ac6b520be01fc17b505f83c200cc18285752116037482f508b83c2323c029907d81ba2fe235ac1e100660c142ba86b501ba417c647805317f1417e762805918094166649805919e1309603f8ea88d6b0ba414c829303c209c42ff829d0bfa064435a8c25045e36b627a8cbb89a212e2612c07f147d1ad60f08033060a))) (q (q (ReplayFast.packedGroup 6 0x135c0ad425585d2031402d80010bfe17f40c8896109a2062c25c857909aa13d40ad8be683830ba42ff85fd032236b4670404783820ba402d85fd0322011c12a85eb0bca34f40c581b509f2436a12ac2e90bfe10c414f8427083e064469384d10bc2369c69441c180c200ec00081c0847f0ba4062805b000217fc14e85fd0526064466e896109a22f8c07b84b9197e0d8464d84f51a6208bc11bc21b12d9070619f8080837b012c6d541bb8bce1772062c00319e2015468880c5000633c402a8d1105d217fc218829f084e107c0c884d31b4e06ea0dac5ff0bf23daa0c5c5ff0bf2365a04ec05b006600042ff85f9032213344d1809d0a8d000e001805b05f600cc00085ff0bf206444b084d10a8e2f5465789a3013a0d240c58ce11bbe0374600418b8b1633b204ec5ff0bfa141c3b484b8807f17f42fc85b2800700fc02d80330bfe17f42fc800309a2151c2bc81b51a22136c82d838d072616cc68c40038006011c01f80f3000630bc17d8033000202742808345134a0e441c98d26813b00fc0798003185e016c01980010379000e01f805b00660004001809d031606f60de81c1072626943b580010bfe17f42fc819112c213445f184b90a0e151a0dec0f300020a2c20f809106c2059c4d880fb1051062e02d8003013a00fc00084db03160d840ad89b10b020e4c663418b807e000c04e80f300020a2c14c81c10726096c4bc409d8bfa17e426985b2800700fc079805b0066000420f842d0756134c04e800307fe268a001c001000626f42fd85c31381000e2698033000217fc2fc89610a8e153c2bc82030316000c5f6418b8bfa17ec86482170baa32fc64d84f3201d02761c685ff0bf2136c0c5905a807f016c0008237007e01b61b089ae807f000401f8e93085a107c03683a300b6000474981c1013a00044b081bc838300044b08be8813b0704266803300020a4c14c83431b260274139897e846f000401f8e9300da0e3402d80331a32130c11b8ba7009a00a46eb406d800200fc749805b05f600cc2fc806d1a3208fc170834904a90b8626685ff0bf206d42a34255934a168c4d6423f80da016c11bc0010bfe17e44b084d10a8e2f7465b82371a2a162c69042378066377c06e8c08836b163c690406d800200fc02d85ff0bf206d41b0806d099a25842a3858f17dd07060008961099a00cc2ff85f9170e00a42a385891b522f9a036c36100023a4c0368be9037b17b45f141b580b600044d8805b000217e44db85a3007e000402d85f91d2617fc0da8d3309b62584268854717d215e40ad41b580021d9c2ff85fd05260a640c884cd097213c42768271130100fe01f8c310382016c0198001083e10b41d58c2f09a606f40da8c38838300041b08961178906f62fd89a113720ffc4d990c90b8630fa0dac5ff0bf2136c0368bc502b6062e2bc854680db00044b0403f89a217f42fc85b318620bec01980010bfe17f414582990322096c4ba81b5001e00ec01f84b9171e0d245e2866909d630f2023c4d3000217f42fc8e93185e16ca019c047006601b4190831b19a901b65d38315173d00ce023803317460b84668405b80022584218841f06d1011e0e0805b0066017402f831300020a741498299045a06f40368c05191e32cc67c8219099a0274023406d838200cc0de805d00be016c00b80010bfe17f40c882370cc2133410184b9031615e424e81bd05260a74116842706260a64216826f00da0c5466e8c4b195e027427583dd047d062e149829d045a17ec2b9818b05260a7411685fb0ae60a6412a8cbf17fa321c66184ed04f2255a12ac5fb0ae609546498bf9193e15fc10f8a6c84ab17ec2b982551812304c2bf821b14d9095610c896e83170c7c65b8c091926062c68a423f84aa08fc60b425584aa329c64f83b9043e291212ac9571a7608fe1dc84de846f337418a8d1083830c4c11f406d9a2232dc649905909d619c468a406b80d601b467a83151a1901b6194831719e101ae6688cd5063a3362019c313006601ac000806c806700cc02a8cdd00660cec2fe85fb19b2179c0e08ce880d72e7c019c2e90bfe0a7421885fd053e109c149841f05320644019833309a203dc6d384b909ea0954035806700c209e411b8b8b172e255c5d9425580660ccc189832b174e08fe0008b10831715f402886708067000402a8033175e0c4c036c061162101560c884cd0bbd00ce1968d1080030154036831320a201b4000805503c600cc5d1818b19f101b6000823f00da33c211fc05503c601b40c880f709a63444062c5ed1a3101b600080550322031426980f719a2064402a80c509a603dc00081e319f232cc2c0806d006617fc2fc8349047e0d741b0854f04222f6211fc4bf0052402c35c86ad06f611e40a4814319ea0eb461640c589a203140008055032203dc2f68d0081ef17fc2fe82e91ef50316000805503c617fc2fe819119f20ba427e8cba80db000402a81e3006617fc2fe8191175e2e8c17484fd018a12e2000c03300da2e7c0008ba6818b134c2f68bb6800301540f1803300da2ebc25f80c509b62e6c2c0871102b61bc43778b871f4e402426885ff0bf2410c0008bdb042203da062c05503c600cc0368baf05f6404c5d3406d80aa078c062806d06423442036c05503c6031402682fb19ba00a411f805503c601b211fc04d0cba402411f8d3709ca) (ReplayFast.packedGroup 6 0x3c8c1c9803503ce0e7e7a2832b1e7d0e4e01a8313002e003c04042ed85da3cac18c8f5085db0c7c18a8f3285c7392438a42a39eee0c9419d83311e4906ee238843480d70c5c1918d74808b0aac6194035806a0ba40228d731af60c546c0404585d20114190832d1e4501161748f2b06363cfa018c1bb003a00c417482eb05da0114180848f090e122c18a8d071a1210d2022c2e900d60114151406b85d201aa151c2e9072640ea018c2e905d60bb4018903b091a12240358045086900c62478487091633b46758f86803b06ec18984ab09460ba426b801d006206dc19483351e4a144c17484d7003a00c40dd81b706520cd479283df0b1e40ea0dbc2e907be40ec790832f1e82163c1748f21065e3d04028c3130956128c2894031837600d417483df20760c4c251831d062e0c8c79681e703ca070c76f8eff00b200c43608f2e8063180425884a3073e1a5c7e890a90e2a163c24185491832080c0184035836e0ba4284401d89ae06ec18986010956128c174801d05460cb41718315065600d46bf85191af900d619583150962128c17480df01ba15bc01a81e703c237ec6dc8f4d1dd6020c395802f1e960144101917480a3086402891530ef6199a01ac315065615bc06e80df05d2177c01a84c7092607942ee4493862a0cac2ef856f092617922b7c2e91e2215bc78745e585d23bb42b78eea8bbf0ba475b856f1d7d124e18a84928bbb37ec6dc8083040a3932249c0dd01be0ba40f5856f1bfa124c6dd45d781be03746db84931bf116d61998c0a8aef406c208401d803a0a8e85487150d6210443f6401d89ae06ec15486010962128c17482eb003a3ca42bb8f25067235bc06f80dd1b623bf42c090a90e2a120c1518547184e0da422987f685470ba4151858b1e4d0a8e1748ded01063bf479283391ade1cac3f68edd06d607843ed82a30a7a08143c04577803a0ba40dd856f1e51007626b81bb06420c7c00e8d771e72037c0f280dd1b6a3b947848df509d2368200ec1bb063e0c840ac801d001e0bac2bb8d7501be1fb41b587db06d2114c3f2810b01f638c22bbc1bb0adf128c18984ab0a33163c28944df81be36ca26bc1bb0626005c00780810376137c26b45098a0a35bc18e8d708a0b0ca418b8d7889af0c4c25584a305d214146b88d790632135a282c3130956128c1748505062a0cac28c8d7c8a0b0c4c25584a305d235bc18f85191ae9137e0dd83130956128c174877119f61b940db8411065a0c8419c85191e4906de19881b689af146487e42e185c23062149c243056643620e0cfd70dd506ee149842703761fd407d842703760a4c5fa87f4837706ec0e08301891e121c2458d1f1a423e1a0e0c1bb09be07046868d0b09ae3d620e0c2930fa20ba41a3807f060207043b544df8526056400e800f021606ec26f848d0cd9137e2468f5889af12247c342938fa2135c201829289af109c3f644c3855612d612184d8884f406c0dd9004880b02f437f438f9fd21b92180c1bb071e0c041e5d01b20090ec6174912a875b19e43729004871f3cc466a8cd307250c0618087d105d20d1c03f8770860306ec3f6823f891e3cc20ddc7d1076206ec11f8c41071d08fe18081bb188208fa0ddc301188206ec3fa81850f8106ee0dd8301075a0d7430084030f8612c4251854702f61fec00e80170e9a04b4624811d1cd61f0c31887fc875b10041ff83ac860306ec2248cfb0dca310418043b18fa206ec22482e318820e3c11f901b06030f7c18083ff0fc90e3e0dd8403080a1f7211fc7f50fbe114c11f4301871e11fa0ddc2e9068a06ec18082930a220ec2180c2e9068a06ec28883010ee106ee18081bb07961016226823e8797180425884a30a8d06ee30084b1094606ec2a343b5828e30620ddc1bb075b31043fa4393891212347c343018726406c180439385d20d14176845f08ca118c1c783d3072614441d685d10ebd0ec6620876a875b446c17484b5024e1d4a1c9c2e9068a0d1c25584a3072301fc28a438f88c21fa2186c2a9060b3dd4222430188920bee1fc847e85ef1f6c1b787ee85c70d845ca42e18e3242a2149c2ed08960a4c1d2829f8b4203cc5a5429385da40d212ac5fb08de3e1a11fc2eb06d208de0488b9483830e3c1c88b4a83770bac176845307460da42d08091168506de1748337064a3c820dac0df1b7a070c1028f128317147c291823282ff1274253854a82b7132428e40f781061c6a062cc951ad10276153843d0c0d016e1b0830c80ab1314102868f1b3d011e1b78b3e8067113c31b400389ba16040bf400182b6027402a82e9008e031402d8033000217f40c8896109a2062c0da90db01ee13d4001836117c62f9c5e88bcd097e06da001c191013a134402a8003037633720adc09d00b6000414e82930322056c0e084d10aa603dc657822f046e322a0adc09d00aa0ba4023805b006617f40c8802902b613440c581b521b603dc65f84d509ea326c698821b0379056e0238029013a031402d8033097e40047d386f1031609542bc8e98813b011c03880c500b6000c019800119a202741a4896117b20d844d04047813a011c0018cf900063344062805b006600044b0818b036a2f646598579040600bc1b08de30d723e9c33586f122a630140ad821d0d7e33f20adc6df02b5011e062805b000208fc0238b9f12c2062c12a8b870af2)) (q (ReplayFast.packedGroup 6 0x143231ec63d030a18ea378c4c90d911b7e27881e517a51b262c78548837b086c01181bc8d4f0e041fe83a28ce303ec0ae465b802a3dfa30ec2cb1919177630e85d486eb0a541438256814f003c0518ece813f003c053809e85ef003c2688dc8804b003c012809285d3002c81e4255801e34d43e5404786ba0dac0238b488173090c5d6403181aa0b4c7dc400f801e1efa00bc2d10c49003e0c082f70ce206143f6817b0bba1c6424086e3090a02e417486a7001e00c438d87510e020dd436f400f82f617e43a582f70ce206143f6817b0bba1c6424086e3090a02e400780170e021fca007c2f70ce206143f6817b0bba1c6424086e50cf21b8c34482e9055a003c164872303ee199c1ba80bd0cb605bc08a827b0f6e1ea40af8ddb04ca04dc06e8ba4802f12143ca8255002d1a9e17b8671030a1fb40bd85dd0e321204371848501720ba43a087250e020dd4396467185d206143f6843d087e10ec0c087370a8a1cfa2eec1810bba18b435345dd859619c417440b98de2177436488010596060438880b88de317740c287ed087e060439e46c98bba05ec3a782c5030a1fb423282f705d2003c24086e30d1212140b780bd0e461b243c842f78bba0ba40c287ed05ee06042a286a68d931c043f746af88ea12aa34bc3f91ad91a3e1638dda8d1b118c380466f858641d2334cdeb1baa3c7a333c2c91f2d185605682128bbb0604353853b05d112ae3168fbe8947168c3024493858a0f12213c43d0c090c0616186ae85d70b2c31042e98f020ba424987ee85d3109c33384270af20bac18081850fda024417480df02f60d1c1ef873b0d2e10fc152910902c10c063e884930956128c18085130bba1b22180c4270926037c175c2eb06020da22eec1850fda0dc43f744938926109c29c86a68a3302f478c44b1854a309a249c667084f12c4251854b0a9e0ac4213858f0d561ec2213c4b10946152c00784b10946164431a854e8763036c1b4439f8ca6181a1c8c31f067235ba12ac5550f1d003e007839f0fd9005e87487450c29003e007817b0f7d003e00780170aa60fe43a582c51bd210ec3ed400f84aa003c34683b10ef10956007868d0fae005c3f1836b0f92095431a81810e35095600785890ea906de7988f430636361201ac2ab0d55005e333800f0a72005c007868d0aa60bac38d8463006a10fc3a1848104f61b9433c816102be02441b484530a3100d6007868d0e36118c00b85530e7e10f43a1848104f6007667b86e4802f06dc007853908f2005c00e817b0f8d005e21f800f0b12162c29c868d0aa60ba400b88030ea20b146f483df20a622243ea401788f20072007c2eb006a0f7c60f839f0fda003c12a84590cd20da42a28091015e1a5c00b873a84ab124c00781b78cce1cea007c39f0fda0bdc0074017887e11fc372867902c20a943c0400f801e307c2fd8301002e186c1c84017983e003c25884a30a92152c2fd8035002e06dc34782bd046a11c47ef85ec802f003c25884a30a92307c00b87ed002a095200bcc1f001e0c04334801721110e4600a8f86860312c425186f10a9502e639e80310ffd005e2588c1f0596003c25187110a91003e0078181183e003c0db8391006a005c20c847108120ae405c84b10946151c11a83a1015a059a00bc4b1001e02e425185dd0a8d003e60f8035096212ac180800f0cd20b5c0bd857103ee035411681110cde07b43058642801f0c040c38735183e0b5418087ed002e17ec01a83df0aa60ba4213800f0692140420890070b05003e06e82ad03ee003a213c2ad03ee0b543f685fb0956128c28984270d920374007c0df001e08b2213c711084d1cd625884ab0ae119be1e7826d1c89109e39a84270fa909562278254802f307c39e84b1095615c416a80310ffe1c443e2400f8956128c00b800f0126038410981e10cdd0c0618080348ecf4044208475f858a37a23aac2e90ea73cc47a183191eb91d36048815c84130a94104468b8c5a0ac4345471b900600c43a0471988c611943a943918c36177432140358956128c174839100691c46158862d05bd00d601a87d081730bac22d80b906d10e461a3839106891c1e13d8c268de311642a446ef8286384a370c2cb0cf91b7e39680310f251b2617486c921fa0c64193c3271ae11b261748f210b6a3d02362c6c90dcd1afe1f4811d1d59198616a86608d6b3abc372466982a619a2356cfa3184d1a9e249873a8d370b2c330828718651a6637184108d2f11943a5468f82a2116c7c3468d8f7e01143d0468b85960b7a33ec2ab05bd19c615682de8cdb000433746698bf630aa333c2eb08b602bc1b44665815e1f3a330c567046518de15882de8c2707d411c87548be318d436e45ed88b602bc0b345eb857a059a2f2c2d51f2d177e15590c48bbb17e40a8845d1f0d175e121856f858e09ba28cc03101f61fe2249c0310fe111461618de8873f06143df42ed889e11bc3158490836f0544228825480a30b243834035836e00d418984ab0946014428981b705da00d42c78050836f00d418b8329036d0bb6174903a80a30ba40288f25066a3c82028c323063a3cb201ac2e9006a014481d858f05d9014601a805105d90e4e06e8dfe806b0ba401a8f230726124c77481e5073d142606f8db689270ba479184931d6a00d479f8f0d01be175c1b08db689af0b44692449385d2) (q (ReplayFast.packedGroup 6 0x6143de43a79eea19e460c83a71ef11dce23687ec8e770b5439d47698ed2168420e82371fe51b5e36b8c268edf01fc3ab410f85564092020c1630082043a3b5c5a90325067e3448485033d1da62298b4b1ef203cc38a8be521811d96296819289570b2c158845909551d8606a82308eb707843f1401b80361ec2255c01b09551d6600d87948eab006c3cb475180361e6a3a7c01b0f4512ee00d84ba8e83006c3db41138036044a39dc01b0e75027e00d809e814f006c053425580360952007c01b001d1cfe00d878081e3006c07845998036166239bc01b0ed51cd600d87688e5b006c3ad472780361d52392c01b0ea11c6e00d874e8e03006c3a046a580361cfa2cbc01b0e6d158600d85608a53006c39a44e3803614a225cc01b0e590f6e00d87248517006c38d41bd80360f6a0cac01b0e01064e00d84b8803f006c00f4191841606ca062c5970c1902de27181bc8037031400d8193032202dc3f840c58f32006c0ca828b1f12064c0c880b680371c9c2fc87610036031435285450a760afc1658759030a1d943b987770ede10ec1b790748e4f1d843ba87f1012206045ca87268fe306540c8904500351fbe14884290c4900b6041802c8fdb0e041fe83d683b342e40ec861e89a706ac3bd426980be00ec269866c84c709a413182a0800b013c04180048fd30c8480b47e58016001c09847e38076261a3efc46113791f7609c815e8f630b340fb822d03a217e415d87b10e4a055468947b1857617e416681f7002a3f6c3d847db815a1f3a125c2cd052a092c11d47d785a231f23c2c3e10f09082e000820a8f2711543c94671888619c23eac153179d16d619585b48f4b08e43d2456f889615ba3e8c5891bb910c616a84308f970b1c7ec46a788961a9a14ec28f05391f163e2887681130d9c04447c9856a33123e0c2d519391eee14b8bf08f6b0a347c847a789923692006c00d199d1e961538b908e8b091c621429d853a1d123d1c4711fca14b43db479b88e21edc311479788e21e5615882cb09551d9e125859e895718b43e084aa8e8f10f421f88310302267239dc62b0f291cc62598e0d04323bea397c5f918051c1616a82a08c2b0ae430a419f8ec6087c874402d805a34e40cf46a585921a92364c2cf188d0e9e2d083a68bff11bc87a45eb8ec632c4874456f88da0ff424844b788ca0fe421e847e874f03cc1d344a587e61e3a145c01b0f75065e22e85ea803715bc14582c70506065c0c8825904ae12942d7800d003640b2252c0f30b42129425b87b50b6604142ff456f85160b1c3cb44b38aa619a410f821b1bcd0abe0fa870485170a2c06285f90f4a0314145818502f617ec3d187a70e8e10f41fc82c51d5a1e5c08a856e85170abc062828b0bf212cc25286c905bd0abe61d80c5051617e40cb81910eea060412c8257053e1c9a062c2af032a065c15880c4855f00547c6873b0e620abc155872f0f4a01fc0bd818508921e6c3a387a307ee11943aec65321511cee0c9819103d21cc6155875c8d4b06540cb82ad018915be0c981970add17fe5a587308a9f153c2ff8e35065a38aa2ffc31b064238b22a7cd4b1a920c546a6450588ca11ac5b644bb8e823f82218c5670c4d107e2778c7080cb07147ec405182aa055c00f86f3222d00fe01f82ab00a2019414b82570346196c4c142a3854635540a18e10854704e409e8d4c80cb019416481f705562304028821104ba133c06d823b84661cec116419d98922c32032c03f1efe0b247be81f705563e2410981ab00ca1dec0678c6680cb0aac0fb82c91182019406987aa80cb1c8c032866680a307dc01f82ab0592014452f80c5802a0a82028c03f002a3dfc16481f700a2127426480db045a03140ce8bd30b760d2c4bf806b854635ac282806b1add067602884c9033903160fb82c9055601442a180db045a132424e84bb007e00547bf803d170a021416f858b0422154c1018215018a067606f8756818b123c1ef8bd30b760d24062823b0d4a3f440ce90d520f6070a062c0c5135626844d4836f0ecd0146164803f002a07dc15588c1007a2e14042851f0e22036c028403f85560a64000825705920b7c2fc85fb030a1f2401f810701fe18ec3e585ff053a10c420f85f90a9e162c04283688f97000414e82130b16021201fc2ab0f920a64000803f04b11f2614c80010f8f133c12c47c583022b623e1c4cb1f551f0608986228f7f11843c747b78b9a171c25c47b387d210ba107cf85041e0f123d5c1f70f551ec60fb87ad9f721eae11682f704251ea6238861e8f430adc306479588de113c31181130c490f9608e83e4841f1b54343420b8416083c150407389d201cc8b847938b5e3eb2089c4f30a3e044a3c8c06706151e3e21c847e8f0b0dfc23083ba81131484044835a801f003c7644781801e3a9a3bdc00f175103c600780f08ef3003c4bb4771801e3a2a3b5c00f1c351da60078a9e8eb7003c69f4755801e31aa3a8c00f0f951d3e007875a8e97003c4b540cb801e032a3a2c00f14b91d0600787aa8e7f003c86e473d801e256a042c00f01091cee0078dc88e6f003c86d4561801e158239ac00f222514a600785288e5b003c8884725801e433238dc00f21690f6e00783da8e33003c8174711801e408a380c00f1fdd044e00781128973003c25c401f801e007a1cfc43d08c60e7a286c00f1d62) (ReplayFast.packedGroup 6 0x114c3ca419189a20642129c6310e61093e129824e84d30f843df410f858e043a0f0c1e104d10c1627985dc80cb0b34032405185220142001c33900050bce1908da8846b036c5a140c185e60304589836b161d034647586971255030606080d1060a08d21ccc14102d90c165898b27124212dc3728f7506ca2a444fd80ad0f9e3a3c58f423596262c9c490887f024f12dc15483050dc903460bb82f308e603047468b1308f22c9c43f81c113f614ac31f80d081832c4c179836b1526049c87f849b165224845288b0f2112178429382bd058a10ec1fc8b5322063ab423f83110aae156406080bf022a045c37285bd0b7e1b4c11a83ff07b21cda11ac2350f722c7c17883988bc32ca4162843b07f22d4c8818ead08fe0c442ab8559043e030405f81170dca1b4c59485bf0876178422b8a908bc31ee458f82f107323c1c2c785e11e050e662d0813907312dd637589fa824f049c5894b5387f237a25a4c2b709721832093ca93169103465288b2905862b441fc82cf024e16dc6b68de901a22a442de85530b2209e4288913696932944594843b15a20fe4167812716a635b2549ca9309370bcc239cb2506de2c4a17ac6eb14050bce52882f308762c4a179c473169243fc24086e317520bcc17a819f08f218fc78a42f596922ca2179cba9058211cc5a490ff09021b8c344841b01822dd459482f50e8615642ab819f02da045c05f86e50cf216fc5488b130f7214ec4fd86eb10fe115c58f8eff05e30bcc178849a96eb2d245ba4ba988e624825d3cec115cd2e960728004974707e40fd835a96932d245284b9f95b60d944f54b49973e3a342398b9709021b8c3448ad10ba20b4449082c102da04545a44b9f973e294204bc4650876120437286790dc61a243388c27012e09ec20d816d022e00125cfc47108e62e7c5688ec1179218a42a98b13172e10ec24086e70cae2c942c389fa973f11c429d8ad117920b442e88b9e8203054416885d108e22f242fd82431d42040407e90710e3213dc0948278973f2a444c98b9b9fb207348474b9788ca24825c8ce031de6086478a49d98dd627625c7cfed10d52e2e0bb8ebc970f07044274b7783da171c2e6888888e705dc239887f07f215dc593447382ee11cc5894b75964a19bc594447394a211cc21d8ad1059e049c59482c305ea2d4e2de8b499bb62a42239c473152718a43b7cec115a1160e07d8a9288e711cc43f8b25200a08243738a9113f6195c3b785830aa62f24568476f8a02140c4c9876f161d161e11c858696871cd40cb470b855a090c0878b930e3204a43858dda806f00ec01b4b3f8cc63d8a01bc03906ea00da588c2a9134d1d4627b908e88a3155422847318abe1d42334c7310cd12c3638c8212860713a4181475185961d42305c60b0a5e3f4a571c5d10f9506ee2fd81ba95c311c45e44acd827a39ca54fc1f9011d0e9601c83a48ecf0e1c3b34a63834625ba52fc33d14bd0ede82883b694bf0cfc6ec49a5937a151a1dbc3b708591d9e2e58766885b07bc4d281e8849b0a84216824d07ad133e2678fb094bb07dc15690aa946712746ce4a29859207dc15689bd0316151a466c1a314163e2209bce391b0204dc73948bb919a22ec33788c8937b1344109459d85ca150a216c42d0b3a0a8219dc33b065e35c21c7c38f094926ce81f8ff68f531d043d449b18b6231d24d7c0fb16a91d3e392874e935b31e414f8ca48f3711c43cd49ab887a10fc44249a5899a144a4d1c2c108351c162fd81f70e0926868288eee8837119420d46258f9a18924cec1290246007a10ec21d04f114ae16b852b0a6e1d043a889878b161f4a13cc24304f1150e2a1853103251c2e2e985cb0e150e5e2d18396849f00041274327a1fa16d41938f208b3f0e1c2cf498180320e247e9497f8a8216e24bcc2490e5d25de10984c91f3925d61ad904c92df182412e496d83463e243048a0a83131c040c440e9975a1b8a020c15103ee0104074872e92d70fcc5bb46c587f22dd223ec0ed04590d8e21d83ef05de11f4362836292c310e421d8b5292b7092400f4957887e10ec44a48898a8214bc0c9487787f2102478d459b84160962132c2650b363262414c4a12061200e22f8feb100318c4879464d88ca24f224dc64d09350b962fe8fda800b0b94002464f85ca193a24dc2e509351936172864c8fff071411e80dd03dd1ff62d0860282632e147bf81308ff71ddc60c47f9887e22ba00ec2a70039031e1fc80c68fef071426b80bd14c51fd608a85bd0d1e28ca3f9cd030dc51fc63478fc70f951fae2428bc681db03b43f547eda0963e8425247eb80d204c23eec4f30bf21f348388243195119161218f80889319e47ba82e50552112460c8161088a039401586448d6b1ad432447bd8d0a1c742ad8cc10eeb16f408a868e81730b1c05c474988a6029c86042e58f7a0b940bd87488e73174434742e58eea119439c843f0fd60b9423f827f04fa1b9475686790fb91fae1fc87748fc70ac439b47b7856218b430647b185a2172431347a3870e28223cdc5d108611e6606a81108eeb1dd43f540b583f607e47e940a5814a02d400f47978c2e044a3cac41d06d1186631a803488af0e0422b85af020a0eaa173c2d1186d0b9617382e5029e119430c40cd81a2033400f475988aa1d6239cc73903021ef23c0c5030be51dde07985de8eeb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c537846308760fe423f86e5061a0e620edc5e1012e03042ac81da824f0dbc4a98127116d076e1b7843b16e2076c0bd894083b70fe476a811515ea17440ed45598bc2183c04b80c102f615622f0c047018210ec2f0870b0e6f2dcc57b87318c623b02385c17b0dcf250c1fc8af71daa35b43ba8ab88bc306040bd85570dce0fe42f088da8dcf155c219c17b03020fe4129c5e1128a11c4219853704a5178621d846508fe1b9418688a7008a21822abc18107f2118c21d847f0dca0c3421d846308fe1b9439b8d6d0b7a3b5408a88710d1e2182240c4631289025e060818107f2025c02380c102f6104439886e483b3241c3ca8444812f025c21d846509021b947ba8047018207640c0836b919e292a0ecc0c1008e076404b85e10876119424086e51eea06042e88ae10182018c1b585568bc311e431d8181006a21121ccc181109d025e1fc809685032bdc1b289ee812f076402380c1012e060421d846509021b9457b822199f621c204bc09708ca10ec24086e30d120b040b681150ba22b843a88274812f05a423c863b012d07661fc80c1008e060420886e50e6e0fe40ec846504420a040c086311d821b9a140c43b09021b940c085e0844307644b4843b08ca120437184850ab616f43448cc1022a0764372868f030220420ecc1d908ca10ec24086e30d120b041cc41d988760b0420d80bd044211c4318843304a62e4476087a703b10886110843b0fc6060423284810dc61b9455d870b00690886232843b09021b8c34482c102da045420d84850fc6156c87482c70b7a08840c0868f0501211621d8465108a12024c1cb6f06ca285a4b4ca4b0302104437288d79eea233e8548846908b1b94408cf7500c51f8e20886e51eea2bdc854818110e11e56154880a8f270d944ee42818bee053c35886e3175a09041408ab905522182385c2c70c620aac385473782f61cc64a18cfb10291c2e1218bad114e13645b945e194fe33ec42c40978876025c2f046e788221b944238cfb14951a8e41090a912a91776034812a8b0f1e543df455785962b8c6ed852b89ee2d02259c8cb215220121f0c0e100de0f6a0d7c5b1020e06ba1b5c2cb17350b6e0ab8ce30125018e42290a91471011e1fc80c1008e18d4031852b05b60dac1f081810c6a12cc5728035154512ce0bd8635087611e423182c308fe37a437186e50aa619e42c8853b0a4e155c20787e309e212cc05e910311ae1bac40845579e36067c49643e1947e00d451642db8182060416d80c1008e14ac31a817b0a76178420886e50cf21b8c1f0819f1e290f8646d86eb10290b6e0608181008e104437286790a760f82104cf1b0d463be2023c3f9008d03de158879511d2239c16385af048602de12c80150415022e43d86eb13ed011e031852b018210ec023808b02f6025c05b84110dc6121434488f5149233042ad8775146d02de05b82c70bb902de20886e30bba02dc47740978cde155a045c0630a56030407b817b0302178402384110dce195c5b8808b0d2e08242c38a1a8117011c15885f9011629341638a3b0b5e090c2a085df199a005407f870a81172dc421d88a70116024420886e50cf2057407987931575022e045809681ef011c20886e50cf215cc21d8479081e3d647a982db030205ec5b880f701221cc439b45078a0e16423dfc8e50dd620823cac43b08c6120437286790f1619bc46786b510111e2e47086eb10391a5e53e88f913ae216423286b480c703040c080c1087614ac031817b0ab218d42f0853b08c60ac41fc847f0dca19e41f082c31bd2154c2c885110a0e149c29480150d2e0d0c4c182c705ca1f6404380e08e5312e450446979e36087c10d8e091d0e3be22acc36f087603045b88a6d12820fe41618ead15ea35b408a85bd03b71a3c55b40738302228a031c52b0182018c2ac83f9018206040bd83130a5610ec1d784111eb21b8c37283ff090a19e42f086970aa6164429d8343067a14442838d851e863cc401480731de63a1c0ed8ff501c11a5e6f490e904f60b0c4048c2711e1178657c8035157515661fc82b102f615642abcaf5058e155a2acc43b0d5617722abc79515e90f8642786eb13a108262aa88a70412286a07bc6350bc21044371808b11de29c405bcbad048628c2045c555114e0824045409788221b9c32b843b0cde161c045ca1b157625b44e0406387f214ac1f080c10c6a15cc18982b10bf2025c1ff8d0b1ea6060416d8f1301ee037406d8d811b7a04f40a180b71ce638e477780631f7a1ca4045826281ef104437286790dc615cc2ab80f70f16156204bc52b018218d41f085e1058e104437286790dc61a2431a843b03021e5404b80bd0f7e23bc3b1869708351efe33789a312891e5620886e316e225045d68243156d1e2e7a98f13043e37fa2acc8f514fa2eb41218a36812f104437286790876156407080910e62025a39bca730ce22162398c66f16c619c44534559887601fc2ac809794ce23bc427878b012d156633789c081ef10ec7a98f131bfe15f410f8f510ab20c4c1a080df1e7e03dc6de469784f621646138a728bc310ec57a85dd948219bc57c455788221b9433c843b1ea63c4c6ff821f0aae15660708d810122050c0ae884e8aaf01fc4b4452b818211c431682cb0c46171c7df84f30a5211c431682cb0c463efc24dc4f3211d0f860bd80c087b3) (ReplayFast.packedGroup 6 0x1f5c094809101263a82373c85f155e3b6467d8aac83b7236425882a503b5178602380b3125e060457383f908c6224421f8a0c83b7057c49880c781e616bc2ef401d830205ec059801d008e2004373401d803a02cc0ed401d82f618d402380b30bc23af448680c713da2bac00e84b6818f07dc75e8463059234bc06345e18c6a3af42318a390bc20bea51cc8fd0c6a3af42318a3787f228363f9847e93b7283441d84b513b5178637286e31a06178449b4a2da1522a6a504c37d082d162e2c58b4893e7069c0f849e980fe0382059c0b3008e05ec2e8c0d50b6e2b4204fc45d057a054416a84710bf617445708ea10ad207f4113898104f204a404f8b428adb071411e823103fe0bfc2e9856c8bd712143448cc10bd604545d84597859a4092283c5650a0d0ae62a382b903ee02b44de43e387c6065a093c2cd02a20ae40fb80ad137a0b942cb8561173902ce09380b312411ca615e82cd02a2090c4e88c8113d214a41c385cb0e5127a612182cd0ba609c24f3c0cf01a6007a4e0c0d3038e08c24adc95b019e034c078495b846244540e380f08167049c0598ad0916b1b947ba8adb138222d2059c12712b50106059804092b7119417180470dc6340c4ad49e588ba05fc5a4495b965217444c980651521010615e85f9059a05440568f7f0082065a059c2cd02a207dc00d872f0166033c069895a93a317e40a882bd059a090c15081fd1902074c0e884b90e6a43123d6c2cd02a20ae40fb80ad05ca1eb24e0c6e515023dd43e780ad173d268e0e88230916b3a3c569485b86de40121d6c2cd03ee3b0457086430ad60aec00a82e511110bd617a8886824f060409342638dd6279a045c6e50cf2022a093c127008e216c1318815116a0eb44d1894315ea0dbc80286e50cf21a2c3df49a3916a268c345803f1211268e45a8919075b20c44a18ed912a61efc1b783ac916b118c21d883107f211fc37286790dd6236a41ac9510d6a238a418c03f11fd098e42d8127008e098c41a89a310623b6445342db8252048c16d483188ca0b2445c88b51d82192437186890fee20c24d1c8790d1621ea41ac263008e268c3718d0310e1098e232885b024e011c21d89c1106a098c4e883f908fe1b9433c868b0115274623289f50d6a2c2a131c4650876098c2fc82b11db20fe423f86e50cf21bac129824313a2043c0ab8ce3012604a486f49d184863b640fe81ff12ca130403281290246174c16dc00d003d098e232843b07f211fc37286790dd6289c4f385fb15c21ce457182ab048601a411382db04c520d602389d113ca1a2c41a49e5808e274401f8a8a93a300fc55c8ed91575270616489a30dc61b9434484851a5e19e4660855b03ee1bac08a85bd13ba1a3c4f749a388ca0b8a42dc12710b6268c40f82b10c6a1aac40649a390b6011c4008127134622e415886350d5621ea4d1c46510b6049c21d82fb008e0b243718d2f050e268c4b4887893471fcc023485b808e2004093885b128a118c45b82e30dca19e437588d111c618d401a88d291a31bac46848b78a7600fc483485b808e2004093846510b622dc17186e50cf2022c467c6eb04a6186451348b7808e049c400885b08ca0b244678d2f116e0a1c21d82fb0dca19e437589f512d318d467348cf88ca10ec06348b79a06011a42dc465059207dc17186e31a5e1d4241ac03f15191d4629d803f15950b8e21d82fa84a71bac4f44127808e094c09383f90ea2208c41a881d100e0dbc17148358bf60b2425b86e51eea0d9441b88351d822b8412182ab002a31fa411c3f903822044470836f0aed204615481c108ca12dc4d386e513ca130c4f947518ea21b9467d87a70ea20ab43728cfb007e11943a886e30d120b2442d82df0fee208a093c4790c02094c31d804707f2049c37186e51eea20441b290a9108a201a408ccfb0f2a202c01a880c824f10ec23f841108c6049a129c04704a62006238880084a7011c1fc82531021211625b86e30dca3dd41b288451085213e1fc843b03821f8c47288d108c63e0423f481187f210ec40888a708c611fc37186e51eea0d9440388459a0620da408c1c111b61f8e80d84b684a7094c37186e519f61e543d3c03f10151e560fb82c91a5e00fc434475187f2104425b836f1281094e21d847f08c6094a39bc17911351c2e0bd89448ab319e425844a5887e10dc75e875511350b8e171809c8183129404bcfa3096101ce15387ec808f011c5308097008e03042ac80c1008e025c039817b008e24ba039c2c116a20fe47568ae7022a17440394097812e011c0608a610e1610fc0c088908e170b0c5a685558aaa2d4a373c55907f224e42328aed08fe1b943738557006a2aba373caaf0556060412184d9113517861558181048613644094559886e156421f83988aaf18d43188b5c812f025c02380c1169e18d40edc55715cd025e0238a61012e030402381da8ab306043aa8ebc8aaf00d455243998302226a0edcb510c622e9a04bc0c102f60304023892f058610f41fc8d6d1d5a2b9c2de811500e71a3c552404783b6011c1cc809706de03045b781c100e50e660ed804701820e645378181170d0e661cc80c103b6011c1fc8737087607041b287150d6211fc232817b0867060440a43998182011c0bd843b0aae1b9a0edc09706de076c53681db008e03041cc8a6f086627421ccc0c103b6)) (q (ReplayFast.packedGroup 6 0x16bc7fb456584860b1c2eb827309f617542d3819b117514de4a9809f14f911ce7f5843b129e2e0445886490d6a1b945118f7521522c1c5618b83058e00fc1218a7b05820fe475681150bae09cc27d85d50b4e066c4e340f78082007423c80f7030e11cc568887f059e10ec23183e908fe1b9433c86e3090a1bac29b80d50c6e27ea29bc43b164a0dbc3378a5088e7118c21d8b3311020dbc324866f0d6a1b9452a89ff1eea03548548b3500362b5207bc17b08e610ec06888150876118c1f4847f0dca19e406886eb01ee20c446d40f78876118c1f4847f0dca3dd406886e3090a19e429b90a906de19bc47b80f7215e1c1c47845378cf21e2c482803f17d623d2239c17b08c610ec23988ad10320dbc324866f0dc6214c681887488e705ec231853707f211ca29bc17b08c614dc2b286490d6a1fcc46f803f120115960bd8463087628dc4a5453788c610ec29b836f0c9219bc37188f30d123f9c3fa8cc08a6f10ec4a58a7707f23b546b681150b7a1a3c55f413198d204c2261cacb14fe00fc5134473922610ec23f86e3090a0b1488190e9160621d405e855306de19bc35a8a450e4627c217acb0516062c4443a42bfa152246211acb2706ca27ea093c07701c1010602081770876007402082f50302443c1fc847f0dca3dd4371868902a211cc09382351256280c35f86ff06ca0afc56e80bd167a117415e8a9d0486274464082310aca162a11ac43b07f211fc3728f750dc612140a880d111aa242c20a83650aa624a42fc82bd0986165c4e881fd0462034c11a44c38876034447d4127824e14ec45a44738876443c23f86e3166e24946818ad485eb01040bb843b003a0bd488783f908fe1b8c24280b3164203445f588ea85eb0604020419f86ca2782020c0410876007417a8473221e0fe44438881033e11fc06a86e310d6121420a855321f62092239c17b087611cc4588821098621142db88b889870f9c3ca86e288e73fac21d847309860fa4068847f100e1b947ba83650b6e207a261c819108a22bc43a8635006a218a239c43b113e03443d342f5808210ec00e847302a60b4c06a84c3221e0fe423f86e50cf2186417a8a9d03ee14dc7dc46198876443c1fc847f0dca19e437586e3090a035416981530c3218dc5c784150aa643ec4ac46379f72154c20a45378a6e0acc46085608c332a544ff8537056607dc7dc8ad505ca1582261c17b08e7010423c818708e61ecc30c85b70dca19e4375863704a6289c261808a8c6f33ec3a846198f661b9433c86eb0876034430c88d311a2090c155803509b218d4471461999f622da239c01d1fd610ec23983f908fe2c1c56186e5048600fc1558679109e233a239c01d08e616de158896888e73fac21d847307f211fc37286790dd6237c3f18a2088e70b247f5843b03ee11cc1fc847f0dc634bc48944739fd600fc17186e30dca2e6467d8906833f221c440880f01a30b1435f40b39256296c04f8b36808310ec00e804107f202cc0bd888708e62202059c5b707f23fac23f86e3090a227c6248beb10110106020843b003a03440bd910f07f211fc37186e5090a19e4059853b05e902ce375817b01662fac29d89ce81a310ec7f580d107f211fc371819f149a2c1c04f870b1255067e242880108f22b545228913033e2a1a068cfeb08760fe423f86e50cf21bac06886190c6e296c04f892a8c6f10ec31a80350e16027c51d46198a76288a068cfeb07f211fc37184850c6e31242e18beb01a21864473463788f214ec46f89e113a627fc0cfc5f1033e18d443b430d858e18d431b404188760074020830d0e520fe449788908e533fac1fc847f0dc6121443d884717d621d2186c01d008210ec18683f90e5224be231847f0dc612144978beb02f628f2497c17b15a90c3621d8feb061a0fe423f8a4d0dca2c1c04f8cfb12a90c3621d83f908fe1b8c3728485061a200662486e797d623a2186c30d160911ce2398848808310ec00e80410dce2004448c17b110d200623183f908fe1b8c242817b11022fac42446e788761b9c394c17b166e2cf480d83e68dcf10ec23183f908fe1b9437382c302f633ec52c46e788c60fe423f86e3090a42bc059c17b1641010621d801d008202cc2dbc8b110b2027c41040b381662064404851987da11ce2e18d6c81670b1435f888110a60fe46b68ed50b7a04543478862808300747f5843b008202cc4aa83ad87f21d72059c01d1fd6010421d83f908fe1b941868b8314fe027e16086be808310ec02082fb0dc61b94242804717d633ec47b404799f62532020c43b058a1afc1fc847f06223ab437285bd022a3dd418680410d1e2cd2020d0a9158100762db8177003a02cc48f8acf003a02cc02089f9075a178458d83f90b6e011c23984110dc6340c58e809f151d0eb600e80b3159e011c00e80b30b6e1e6c58e8d030dc612dc58d8729151d01062db801d016601040bb891e808316dc00e80b307f2011c3738acf003a02cc023847900820eb43d68e8d0a322c72373c127159d030643e8b1d13f22c5423180c08b6f011c059801d0dce03542db8ace8dcf422400ec17b0039178625b84a59f42027200ec1810bc202cc573801d07f202cc252892f08ca11fc37280470dce224401f80350cf21294400862d141e0a94258815f018e2d52400c03f006a0aac33c84790c76276c57087391ffe) (ReplayFast.packedGroup 6 0x6040cf41ad85961fdc673419f80820afc21d83e908c211fc3728f75033e06b44118834833f10ec1f4846108fe1b947ba819f050210ec1f4846108fe1b947ba86790dc61a2416580350fee0bd4375836511490bd621d86bf04f6118417a89a712c50bd642088111449067e21d86bf04f6027c1f4846108fe1b9433c819f0836269c37589d4857f0114020423580c6011c020823504c718b43704235808200740c080450c9a0f8c37286791eea08d413186eb06ca22ba131c83f1022288211ac8190dd6237a031c063043b060454841d9887611841f4847f0dca3dd411a419f887611841f4847f0dca3dd44c14063808e10ec00e806302f62a5423083e908fe1b9433c89d910b9018e23c8187008e007402080630d16067a0d6c80706ca207a0cfc43b08c20fa423f86e51eea19e43c982631149018e345864d05c61b9433c8f75033e098c4574047808e06b40318ad0826307dc06a81310221065e2fd82d5170a07dc1598661216e033c00a83db22d61de2031c18102f600fc020868b00c610ec1f4846108fe1b947ba8197057e2032031c17b008200740ec868b00c6252c40c83cb129907661598c32835b011c0d68a8083af28f404f890a835b011c0eb8181043a0104345804102f600740ec843b08c20fa423f86e50cf21b8c34481ad0d7e1bfc13d80bd145202440b087c5134e21e210ec01d150d07660fb82ad059617ec2b386310bca1fbc31082650e09075e0c0804700821a2c00e8af1032e05ec0d6c43b07d2118423f86e51eea07620cbc43b07d2118423f86e51eea027c1b5406388ca0bd2023c0410bf611e40318243008e00fc7bf87d502a2061a023c0630876007402381ad164211841f4847f0dca1b4c0a8824305660104168843b015a05dc3e784b503ae065c0798f850b42166a0ebc43b02ee11ec7ba860704f61afc49041ad808e018c00e8b2108760fa4230847f0dca1b4c33c86e304860acc02082d10bf608740eb81530f0e06b45c981f9095a11cc4ca80f7104911ce12182d108e512b612185af019a097a0ebc041043a10ec1f4846108fe1b9436986790dc60acc168801d095a03dc25a85af0a8214bc3968dd3032643147ec8ddb03ae40ca25ac923013e294a10ec43b07d2118423f86e51eea1b8c12182b30bf608743c381ad03f212d42618885182a180a261c6d30cf203dc2598b2e896b090c066825689673dd433c895c843b10ec23d90a9095906b60d181ac819b041c07f8727019a04420d6c5fb05661e1c0fc82d10486054c5c981ad03561c0439387d3043a0442256c849013e203a23dca59013e24a2239c19b0972173c0e68fd887970dbc1e5415d856612d2023c18100c6011c21d83e908c211fc3728f7504860104345804502f60574239881f0c062e34402447388760fa4230847f0dca3dd436986790dc6090c1598cfb01ee251c25981a30336095c2d880f30e9a3ec20aec43b07d2118423f86e50d7e027c13d815d0837215c4d3885482bb19e412182b319f6057c0798257034625c2023c063008200740c0868b008a05ec02382e308ca11ca023c43b003a1b947ba841b07f2057476a80471031057600e86e51eea090c21d813902ba22bc41687fd0335057633c82b319f605744e280910346133c0cd441b90a642a453c40638876018c20d818108f611841f4847f0dc61a2425687ac88f7007454a441b80c6007420d8a9508760fa4230847f0dca1b8c344847b095b02f406a86ff11f511ee7ba801b145a217220dc0630082007420d817b00821a2c21d83e908c211fc3728f750dc61a240fb82ad18660b440ec86ff017a08b451481d107b6005412487048837106c0bd864c88370ab46198abf08361a2c5604063803a018c0c0843b095a05dc23d44ad83022c82031c4ad152205ec21d846107d211fc3728f7500821a2c21d8063013e0762256c01d156511ee47d809f145503de0a6837f184e19c407d80f688e7216c4a5441b9622218a203c2430346095c62b819a880b02b40d18f8906ea07e439a80750396432a1f1c64916c90d7e2fc865a857b02441af83e284fb1e1c2918fc51415094e2de806481ef0e5413e84ac81671a3c3e582e900d240cc642408b83a6199a020c08b02ee022c02080f703020074887892b16762cdc21d86bf04f6269c59e82bd0bf202cc1f48add06de11ec37186890dfe02f43d6815108f2190454e89e503fe165a07bc08b003a03dc129817708762b54068890a84a703dc0458041003a05dc21d8253080a0344490440586de118c21d8925058a3f9c324866f08361d0c2de86e314aa02f42a9868919820454203899684a7249c0688b3281ef0604045c041003a03dc0458887166e2cec3d9836f0dca3dd454e90a9167a007459b83e908f2190436e84091eb1022e00e88a7087605ec7f5847307d211fc1298405151a00fc045440582f610ec2398a4d013e246a129c43b1fd611cc1f4847f0dca19e43758f750a6e085485484c30562101412987bf0d7e09ec613815f0b16287a202c43b07d211fc371868900361014418453788763fac23983e908fe1b9433c853706de159434b809f0b0d159621d8feb08e60fa423f86e51eea42a433c86eb055a159447c8a3b09861afc13d8c2702be29cc2c5c0f30b5e43122b2c43b0a6e0dbc7f583e908fe1b947ba809f12121a8c12180350aca0ba445d819b14c6))) (q (q (ReplayFast.packedGroup 6 0x12d623a852d0a7e11ec39f81ed0e4a18246e944b39d361ec2256c52d0a7e1d3c3a085a70f45124e2498fd90a5a074c25c41958a7e0b5422c85f90a5a08cc118829505360724065819507060eaa249c52d0e0111ee296853f0e0111ce3cb8622851b0a3411dc295048e08ea21dc60918a1106e3f585ea872f033c00f418f85a23f646ed852b0c4d06360c6818f0d510dfe1bf839687d73ed42e183eb0e3e19543c0441788d6053c2fb8a090cbd0f8e35284bc853f068c7c488cd053e0dd21b2c70109790c261b2830887970b5c75981ed02a615043a58b770fb90ed6380862687330224070436f9e5a3d441988d8286cb1e441b2436b83ee0b344bc436589ea414411842f5869e13bc1a34267800e035a131cf091b5e0d8478a424b822a1dca105c2670e79076e105804183b6010413180ba81831b9413d8cee808303040208acf0302007402080c115d23af41f386e51eea2bac854886e83b703040208a82818f047448640c18416060405d8041003a030406381db049621f417a87b30dca19e421f8365049617ec15b878704860dac4fc82a50962057c58a80f30b5e148c5e0854a86d7092c0a982d100c626421b2c6291d6607b42b185c90a510bd658b824b8bf60adc3c3862d0d5e07b429285cf0e0212e42688a0a83b7030405d80c708ea010454780bb0082007423c862d0eb20fe4204810d1c7e06b642f80fb154d031e0608479018e061c05d81898c5a00d2063c041018e217a0bcc2b10c5a1aaa063c041151e10fc06080bb05a217ec020801d0562031c55483e70dc61b94344867911fa1afc04f86ff04f628bc05e8c27154e1d6422a84290f6e16942d5801b049605fc06540c7887e030405d8041003a062447e8aa9013e28ba060c20b02f63af400e804101820f9c3728f75018e05e444c8813013a027c41d803f109905e612182ab07ce1b94371868908c202ec02084d9126e027c53281ad136d031e75e801d008203041f386e51eea23f435f827b0c0e2ab2060cb57112a03040bd893281832aa4155824309b21b9425b40bb808202ec58e804101762bb400e8041017605e406389390e6e02ec020801d018205e4063893902a60ac42fc82c716b210fc3d986e50cf21b4c55782430f0e076c5aa89af09623e1450785a1033626e2063cb59073210fc3d986bf0dca09ec33c8c2702be2d540638aae82f3007402080bb16b22d7421e83e70dca19e47ba82e3127205e444d86031832168407985df155d0b8e21e83e70dca3dd43718689078a0afe13d8606817702ec105c0411625076e2d7852304b2082c7e2415d8b5e336a05dc17b0082007405d8ae90082312448640bb83020574060804103b602ea15ed0850961076e17181db087e0afa0edc2bd01a20f9c37186e5090a19e434688fd11da00fc0ed42e3926a225c13fc43f01a102ee020801d12ae02ea0aec15d171605740bb801d008203040ae827f07ce1b8c24286e505c62c6c5678f7502a62c64346809d10fa2a3c52789f904863dfc159800109650b8e0bd815d8082057421e8b4e82bb01040ae82f501a20b8a17ac041003a2c5c0c0815d9d7a010417a82bd01a20f9c49b86e51eea23f4359890d02ba236217acebd0082007444a8b570552075c1da827d8d021c5c30341d785520e7a060c04105ea03040bb80c106ca09f400e804103ae0604624891e83af258457481d715510d96020827d087a104c060836502ee24da1b2c01d00822d5c1f4811d058a170c211427d808209f417acb1d0302030213ec0c10082007413e80d102ee0b8e0c0891e84fb060458b40c18082030421f8ebd112621f42f8885e84a7094c33b40c1808209f417182f506ca0adc2fc83e70dc61b94242867902f62c7443e8acf215e2fac121827b149e1f540af858b01810d961f386e51eea05ec43e90a916350d8e0fe801e85eb05ec54742e384fa010400e827f82f62c5a13ec27d008209fc21f889b057f3124409427f857e09f4020827f05c618d401a82f4857f09f40208ebd05c60afc17acaed01a2243215fc0411d7a09fc15e82bf00690b8e58e80d1123d0afe12183e70dca11e431f82ab09b2155c0688936857b226c068881284ff0f9c371868911fa124c557427d803a01045ac8957162e007402080bb92660b141fc83111d5a2ba43ba8aa8807b00f405d42538db20ef211acb7510fd082608e890a83b30bbc71741898a4e18a42998188833f1c24380413188ea03542b38431022208c487d8fae80c70aec031411f85ae11f408840f785ae054c2fd813080c7090c5c98472808f1f342b884f70f9501060238041003a018c0cf811f164205dc21d846107d211fc372867901ee1bac43f40f783b210ec23083e908fe1b9436986790dc620e407b89fd171e1b7431485af056e17ec13e411f833e2b4400e843b0082018c0cf8235057e1174171811f07f224840eb811d041210ec230847f0dc61b6458f828904a6264a104c43b0d7e09fc230847f0dc61a2437f809f023a053c37286d30db212d452b837f05121e141b784170b8a0d4c15e836322f9075e1218c5a823f0fe423c85790a4e18a45a486dd095212742b1840909763da409781d70f8239f408f820885c700740cf8b20857f067c8444235833e011c00e81d9124a27fc59a846506ca1c5435882e2833f05ec0208063008e08d4131819e85030aac355812e833f) (ReplayFast.packedGroup 6 0x7423884ab0b0e166c41e877f07e6013a2cdc5e10b0f007423884ab0b0e162e21f88a48b0f007423884ab058215de1fc849b9d5a045439c8af6820301cc0208179020201140c0849a8ae30a9c30287ed0b42205c3fd89108a6f381c410449b82020fe400e85390a0a250c24d853703ae205229bc53d11c9126e240847f0dca3dd433c86050b4220543fd890e820300740c085370ae204044708951103a02c414f88c888670fe424d41018a6e10cc00e8587128626b41fc81010aed161e29b8571086600744a18c4111ba02c414f88c48ae314dc4a08181003a20542ae8943013a26b41fc8715020239222aec943188224ea29bc9410a6e15722b2c43f08a1157600e84590eaa06041fc8815087e11442abc54511c914de00e84590eaa06044a0801d090214dc26181010df6251229bc48107f2205421f82a508a211fc356894889372544228895480e701cc0ed40ad887e10e444e40738a6e02b429c807302f2126a2a5c4b113f501ce29e8465164e2c7c03989fa8a6f05e44904505887a10fc40f44b3854e2e5c3f64457887e10e440b4449887a1fe21f7c807013a207a171c43d0872251a05fc665030d013e21f82c108ca3ab4881847f009e02fc3728f750d661122056c179008202b4844410186e224b2056c2e316420b9c15a801d0bda02b43e78edb0a0a0ad4594810115a10b9e2a2801c85c7248459082e3164e17844fd42e387f22c9422b846505c61b8c3c78b1e85c70b042328689090a05b43468b29022a0b9c5684281924e08e446a40e987de10f404e837120f1025e29c81da808328c40bc8a51012e0fe4020853903020aac02280e9087e0a04232847f0dc61b947ba82e3058e090c26c8bad14fd0b8e8548a4a850310fc1fc82ab11ee23e4231847f0c8a23a2074c809108e215c42c82c7048603a425b409782f2294423c88ef0502025c31d803508ca0fe40c08847087e11fc52585370dc9025e02085450bf211941fc8181012e16bc29682e3058e090c2ef815d01e6005408787d9041a27a4259843f08fe1b8c3728bad0cf23eec4eb44b390aa21644258bad06e21a62171c46507f2211c21f847f139a1e0c52686e5054a0b1433c815f02c23ab488180f501f2001204bc46507f2025c163824305c610fc23f86e30dca2eb433c89d7096229ca171c46510a22164074878e812f11941fc8847087e11fc4e6809714850a0647781810bf60a0425b86e5002a14dc67d82e30966214a15fc2bf0d7d14de0c088d685030fe402088ef08f229bc22c862d0eaa1b7414084091cfa0474522847b0d1d12ce0238ae080f3142c03c83488953174c0e687ca89371994844442984860e5a0bcc17b02f2294219dc4a919e505e60bd817915210b5e0a1813d1c2d0b3e6ae81391aa105e624d8179059e11e40bd81db0a8a190c21442cf8a7a076a0bcc1db08ea0b5c23c8537067612cc0bc817b0c860b3c759433b8676076a29bc17b15a114ce593887f18822c7a129c253184d14ae0d48ec28a4b11e420783f91e35011e0238525021d126e24d817b02ee21fa294c68d1145149e2588a268a1b3dd437b449b8a1a126c0ed843f02f614e428242c38586155450b450d8176126c286817b0a7a280459383f9073d143624d843f02f6141616185551649126e0bd8b2887e728641f983f7142226b450344738ae213d41e9433b8676261c0f6442983da126c75944058242387a1e5c1070e910de634687c486bf18c42b3837886ab2e245d6433b8b9e172427142cfa11e12747cd42679fe60d5465083d88337066c0e7c1cf06760dba0e7c329066a0cdc6ba419b9b0e36020b5c00904cd02de03e8077003d018e05b817b133205ac29d8ab500c605ac05b83cb15ae068c0a982bb0bf2090c16787871726066c25c81cd0d920bfc86481ea80c705ac05b8ab515ae054c16780630a76190205bc16b156a0d7c0e78405016e2622202c2bb03460b7c7d9828f0b4e3e242028888839f05ac1af80b7156a26240c081a312da25bc0548e85048a073a202c0df1822432a0e7c10b0b5e25b40cd83db048e01d444481cf21950d7e56b80b7880a2ad40b582bb06be060401a842904860b1c05b860908e502de15d85af016d11ce12185df199a3fdc08585d70d1e004c2ae442984863a12202c405030d1086210842908e61fba202cab502d610144cc42b1832614346f0416b856205ac5918635006a2bca1dec2c50b860f921cbc2b717710c36067911485632bcc0b5830d152d05ae0b58b68832b090c77b8515183a13b43e5416b82d605ec5914189856e257c2d7853f032a03540c44195a2fe3e7c3924189895a044415b87d304621bb40ca41798a7e14b423d81930fa613dc7ec416b942a24fc5798b23156a090c0c4818102d6346c681815d0cee20bc25889c282d72c8c55a818902f205aa0f9c03504860ac42d785df199a45fc0738c91072e08c20b5c03504860ac42fc816b16f216bc0ae85df199a019407f8015021e07f400f917f192105ae0c088b3096219dc34486d9139614141218065098216f408a83bd02d62df405e856c83132c8c55a818903020b1c12187bd0cf21a7c0f9823914d507ce15885f911420a942588b5f0b5e00540f9418996da05e63458ad702f2062459144cf88f601920bcca8902f22a5a25ec4bd0ef1130e2d78c78897b11642d7810720ed124e16a85ad0925)) (q (ReplayFast.packedGroup 6 0x40e0fb82b322d502e6505822c810f021c59040a589f61d82043c5d1003901e60fe8f8e80e70e0465e40478dde355a00ec01d00e601040bc804680d3207c4a384b111c5011e0ed83e905560ebc05282c1023a0f1404f8659082610f421f8721084616f403c82c7048602e434787cb218a095c1748069000204b400c81550ef2011c2d786651149011e1218439087e0aac0438539008e06045f588aa810f10dc4548103010d01e61f480a50582047404f8413084616f421c843d03b60ebc09780790a722bf40ce82ab059618c463282eb0c46158c2128ff309c608344604079813e10fc21e81db075e11e40828e1f02961b7431681cb0a8a01e20e5c2c1078a1964390809f087e0de443d414b830221e2082c09f087210f408e83e9075e11e42048e7d15fa18b46248afe814b072c12181db014a14e40a582ab008a041428283e705021b9426c85191041041615581510f9e041463d8001041a043a0e5c1db014a14e402281810a0a0f9c14086e30dca33ec24286e7104102960ed847903ea02940e585450399072e05281f50296076c1d784790396073631d80348397090c22982ab0bf216bc29f8cdb0a5a177c666825901fe1fc40e585d7206600441008015021d072e0e581cd003e00941ab84770b3102960fa83e9122e029448c843d08a2246a052c14b075e04bc70f81db08f2151403c83e91236114421f880c80f31f3c0528b45020a16bc29f852d04ba06cc38d83a9081a297c03c41f5829607d421e83e7040e090c15586e509b2076c0b38f75054e076c3be824305561b9426c8814854f19941f74207840e076c058877d101a0a7c45e420791a610f425283e683eb052c0b381db05560ebc48c81f5040e1fc463d81a31195081e2e785c90a8507d60b389510556238c0fa82390cca207c28287b3054a1b9433c869f02be03cc63d8199040d059e31686dc8297076c1f4814b0a720b8c1f386e30dca12143698167050211845f5853712921fb41bf82a701e6040c47242818a3225520b3c04502970aac0a5816704860a0421e83e70dca13640c082c28503052c0ed818108ae0f9c16184330dc61b94242867917d62524258855682cf244413486e3090a1b9c48d414b83b60fa4155814b087a0f9c37286d31eea02740b3824309b20a040c08817080e2012140c2430c022374403837f02a2116c07980871d41059e0c08911206e20320a5c1db0556243c02382e3128e0f9c37286d30296101c465414b85c60f9c3728679128e238c2588181103d021e0b38b01095e021a023c2cb0bf60aac3168421008e11ec17540bb8fb6061a039c073003a01040bc80ba817f0ad42f640bb812e076c05d809f1356199476d40bb83b624a429e81db08f2235405f82a708c21fb44914073803a01040bc80730176052c4d5809f07ce24a4407850d0dc9052e1f481db0fb6040c76d80f3013e0f9c49489230dca1b4c1bf40bb872e01ce00e804102f201cc84480bb03b6199476d809e8177076c05d866505c502ee1f386e51eea235404e892880e705e423c818700e600741d7804102f20a0416083af08f2190436e840907f2117415b84610176047404f83c50bda02bc29684130d0e1a240798dc3169219d436d86e30296008c26a83bb0fd21042140c4790c821b74140887680e705e423c818702f20074020892100e6076c15b83f905a217b405cc2c1075e027c08e8413084616f46ed8fc71fb101ce0bc801d056e01040ed83af025e11e433285ed015e0fe420480f30582118404f811d078a104c6cc86870d12108c33a86db0dc6052c1dd841100460c843ce401d803a05e403982e7008a3fac04b83ad030202e21d6c181012e0c06224894d075a2062173c04102f201cc00e8301072e24f417383f916ce1f9c02743978a8a076a180c179008201cc00e893d03b60b9c1808a1305560e5c1ef83f112d61da45bf43f1887e2d9c15281f50582053c2fa86b30e1a1c4c38a86a90d42120c12087a517f6057a1cbc43f08ca11fc3728f75013a2d9a180ca1305ce2d9411c83f104720a940fa843f058211940a7847907e61a3422883010e3a1b14120869f072e1b721f9c43f08ca0fe423f8ead0dca04545838679058e090c137868f02be13ec852877687e311e431686dd10ed0b9e0c0889e83af289c0eb88428587208440e83f108a1075e1c78a1e82032dec29388b8803b01cc080801d03020b0c022853901730fe423280b9087a11fc37186e505ce21c40eb8af88173162c232847f0dc62bdc05c8b7285870b0c02040e988ca42a443988370f8a03a4436435588ca22a423f86e50cf22bf44fa84b110f10b0e0c083f305860fe41aa437184fa057a1aac43d08ca11fc37186e509360b9e15582c704862eb426c88a685870fe40c082c305ce0d52161c3f905860d565b78b730aca2292161c01d08ca0b0c2618355087e222c41e88a711460dc437d435585861b74232847f0dca1a7c37182c1029e10a44518b71142e2bd42fb81f5054a0b1c1aa442988a2229c50d8af903ea0a9411c842885871194056847f0dc61b942428679015a11cc29490eb058612c45b0447396c6229c2588a1a87e706041f9847307f210f41608ead022a1ce424dc7af009e21c2239c01d08e212ac16085770a6211cc1ef88a5087e126a239c38108e226c43a084730c3915de00e847109560b04454857687e7) (ReplayFast.packedGroup 6 0x20aa0bbc01d08f2030c256864302d205dc082c2d50c2e171c0824177803a12b47cd861c82eb2d2c1aa88ca82d315ac2e6861c818711e431d853f0c820074061817502d215b425481c501ba144c0f7417584860b240b4817509520714603830d0a5a0b6a0b4c243055610ea0a5c0a70125030e0b484790c7614fc22c801d0296030c28e85130d8213c42778231214e0ec2061c01d08f219040c08169029605dc31d84590556003406a80c301ba01d406f807906d21dec82a825904b61d6c4d982311f324412061c4790c7614fc00e864101aa060416482ab001a0edc0f7806b038e07247e1830d0a5a1dec00f84b90326096c1c4859f13660f542de845f01861b8c242892d0ab62b920bbc00d003a3fec4c2878f0dc61b9433c88bd083620cc2588964829705a423c863b0a7e19040c0801d055600340a5807f054e05d429684b903261e8c12385bd04b20d3c0f18cad02ed05a623c840f0c7614fc22c864103020074163800d02d201fc153852d0972064c123859f002a0f1c2cc85cb0b7a0e6405e817782ee244437e8afe82ef05dc23286fd0f1e1b9443d855913ed05de24081f50f1d05d603f82a71f8505a623c863b0c820aac173814b803a003423c8641059218ec7fd89850f1e1b8c45e814b052a182466d41538e4a1872007c2d50486135c75081c500ca301c0fe800f1c9d04862d18120829734bc4c741258486165c000825880df01d40e3806e81ef03dc00f4121887a194c8064105853a247207bc0a700f1035603d89f281930b5c16740c38f1e11fc21f888c81732d8407d88a2810f1b7c0f380b880b7319c0c58295199901567ff81bf143900360ed801d01aa032407b805b0486003429e8105174215e404383af05a60fa40618f1b0242015473e83af1ede09e41dc90611e91048620280d5024a029c03c83cb0e4d030e00e80d5019203dc02d8105001a021c23083af08f2030c20640f782a63182061c453033a0e0c2d483ab01e63aec2de84a1080a14e429e817701aa2e8416989b5018605d42128ff30122029c0e882310aa61d1c30840c39f5e02e202dc08708c20ebc1fc8177020a003429c88a908fe1b8c36c84790812007406a88770192090c29e8ba10af20b4c02d80f718c2015610a8be104de037c0e98dc31d9a429406180551ed903de2de80d5022a054c14489ba80b7021c1d784790812041400683f91eb221dc00e853d01aa0b4c03280f702420494053807901c2370c76680b701860c2479b903b00b5032600681050a72007429e817701aa2e8404383af02d2085423c85d902963aec0ce83f9081a0c24064414b88c20fe40a540f7875e09e483080f6833b141c271418b86c6319a082c10503b503c6633829503fa1f240784131852a3032088c2950a560a72082c087075e11e4006801d0a7204c40bd863e81db2ef473b40a5854a10fc0af400d803a03540bb800c806301940e28d5f0461003600e80ed001a021c1d782d3014a04440ba81cb18c2176407b86dd0316076c20c82d3006204120c5c3af08f20b0a07bc3af08f210241fc8280814b0074076800d010e0ebc0a980a50dba062c75981ed01ee15a41d788270a91062e0528087075e0074006847901da054c2ec816903160fa40e58215019338247b78f4900a6139406486730d8640ec814418b82a6176475d82d3081a01fc0e58349031605ce285850f0325029600e82d3010e0ebc006847901da054c10687e508120fe40528ff71d6607b42b588270bb6164c7598d2d0faa096c15b8f9a82a7071411e8125024207f40d3801e814b03b404383af07f211e42048d2d003a0b4c10687d503b603b404383af07f211e4204801d08c202940a5c8a9023f07d423f400d82ee0032066d061033a08c2006c01d01aa052c08880ed03da00747598569010e0ebc08f856b0bf61f541698faf045a0a1c0fe80cd19ae00340a981da819b05cc066819e82e7209c1ce85da8297007406a81db003a0b4c0b9803102960a1c13442c387f21034140ce7d1e920ee47b7414b85a600c40a5829504d308cc7c98f9a8297052c628425f999a06bc3b5415380620b4c0a9847908120fe41408d2d048604940908597014e07f407087271d9a00e40a5825e82e703b404383af003a11e436e840907f2076c052c6dd056e17e41d782d3042a1164306852d0396169c25c8f4909aa09a40b981751cfa0ee47b78305014905ce0a9817284d33d24704836720761bd46e140ed81da076a0c4c72507060b0a08fc2950486047a0b8c269085e2272076c01d08f205ec320879902e2007423c817b0c8619040768189010e0ebc00e847902f6190c32080ed099e0b4c10687e502ee0adc7fb8bb481db007406a80ec85d7090c2498cda81db00740bd8087075e11e432081110c860b4c17585af0a7e151466d84b501da0b8a175c4790c82044432182b705a605dc018828105cf090c21d41a7834e33241ba42e3852a091c392822e858f17ec2fc863a85870ecc7e08724854f072428581ee85031f9466b820d852a11f2043c17b010d081e07f801e84030aac67341f58dca19e45778871096227ba098c0d508ea04c433085670862044414a828704621bb427d8fcf04b5072e06a82d320c21d840cec22d1f2a3e4c27a829c80630354169815303ee0acc01880b111821eaa0a5c18b19410416212836901be062c1a484c90a91)))) (q (q (q (ReplayFast.packedGroup 6 0x34039807501c101ce1fc88bf08ca1d1c23f86e51eea3882011c3f9003a01bc23c800d0062061c15a85ed0e6a034c0578159001e0d740398075038e27a4118840f0a4a3e547c981bd1b8638246c48ef91ede020c01184e70df241b404d4073803a01bc23c800d0062061c15a85ed0e6a034c057800f00ab11e4093840f0a4a146c7b388bf130a10e44c5857d0ebe267a018c01d05920aac16f800f801e199423c82c7001a00740c3803100aa01cc12182c9055601e40e28065180e135c295820b010b034c379407984860b24155806f1f1602cc30b85c90b9e32440538093003e06bc065407388f20074007800d0cca061c0188243059218ec0ae81c500ca07cc603405584860b24155806f00aa2b8439c81690ad2097c4ce403187f200c2037c1fd019e0d5c051808e80b7034c11d4031801e1994006801d08f2061c15582c900e604bc70f803100b601bc0c481af010e071c11580f680df0c344e080a7003e041c03d8ed080b711e4006800f0cca061c00e82ab059201cc097803102ce01bc2d8805b081a030c1d4405b801e01bc2d8849d001a01cc00e84790cca061c15582c9025e00c40b38e1f00b6132403c405b81ba01dc02d407988f200343328187003a0b24155834920c231c406080e1045a03cc098406f88f200340078665030e007415582c900e604bc01881671c3e0624186806f081a01e450286cf05c61ed40ea877a80f319942d087df10561d1c23f86e51eea3de44c6406f861a02dc637834900de41841718a0480df0d3c1a48fdf20c20b8c117825703fe320a018ce1f058e18ec2d7803102ba333412d8259002a093c0fe801f01a60334037407388f200340078665030e007416482ab08a60b1c1c0805502d202ac03c8073094206bc295808702220a5c0e3877906ae06ea039c16900e6144a03cc16905920aac06a819d01ba01d406f805100f21de400f8745022101ce0b484ad059231e41ff8ca50b52099c03980ff0e4a0a7404240ab803a11e4006800f0cca061c15582c900aa12b422980ab0b623eb4061c0f3018320ac3a380c10dca11fc23288c2818319e42869020815705a40828ebb02a50156163863b0b5e14b400a803102ba333412d82a101fe07f400f80d300ea071c5ef4031802a14fc14a823b019e034c06d84bc801f0fe4060800d003a00c416a8055048602ac26781c500ca301c1d982e921c23244028800e815711e4060800d0156190c0c088a902be1b9433c87df137620ac1c784b112c502ae02a801d05d600c202ac01d00620b54060800d08f204bc091814b0c860aac0c088a902be1b9433c8f7500aa06a404381c7015603543b680df20aa037403c877b04b102ae006850f196a03cc055817707dd02ae60c83550ab9021e0d481eb03d2132c06e808680ab11e400e800d018200c409781230296190c0c082ab05aa10241638175038e072402a80930316033c06e82250ef20354885851280ab007488f81c9038e0034454815f0dca3dd423c8409012202ac05180df01861dec02a819f0a2603a4035888e833f007488f834d03c609642d08170831707240e389e900f2024c28980d50ef207fc2a44175801a030400e803108f204bc091814b0c860aac16a82e302ea034c06e86f303de32043784175803a00c4091800d018211e4097814b1f3608c20b8c8a906aa181441b40558cf219c402a415f82e2193423f414b85aa0adc316853f030e05445a280af12b61c9446081fd04522d0c4f48129861201ba091c01d00620b5423c80c1081200340918643030204a42dd815f01ba2f5c5e98ecd0d06282a094c00d003a00c423c80c10246190c0c082ab081204a424e814b01ba31c40afd073069a062a0a5c0c1006211e400e800d0246190c155818102520b54116829502e904a6006801d05aa11e420482e3140a1a0c28a87e10315048e16a82c70c5a14fc0c38b45015e02b407880cf01a608943b840f1815e2d1409780f100be0382056c151056e0b541718cdb0542169c0fe87251686034c118403188f218ec3208181003a0b24060800d015a048c0e28065180e00c41748ff701ba34ac2ef412384860aac66d85a7016617540e985d705d2335a059c243055602ca08fc2e9190902b600680c108f219040c08feb015a047a061cf750aba0fba060c479058e007406184ad0c860aac0608ae10e721f5c09181290296165a060c01d018611e4256864302d20b1c00680c102be103c0cf81a78992144a0cfc16903020aac23884ad01aa067406e807501be3b1c03c877b003e0e241e983d51366393a0afc0c1003a030c23c84ad0c86060445482d5058e003403f819d0a1e067c14a82470aa20b8c39281e3202a097405e80f3034e1194881847f04f61b9433c8f7502be181c43c41a78aba20520cfc0c1003a11e416380c3095a190c03f819d0a1e05a415582d5105216cc0658b0122ce09620cec2ab05aa03543b681ef038e01440ce82470ef61c94186419d82d20b5406582a10b8e089c30e40c1803a030c23c84ad0c86060400680c1031722a4415855d08ca11fc3728f7502ef03a41aa40c182ee127c00e80c3095a1bc40bb801d018611e42568643030200340ba824503164154268825d01e6042c03e88a901c220ac05e855d08ca440c060847e8317037c0538307069105d625084790c860604155800d160203cc62885a102ea) (ReplayFast.packedGroup 6 0x2ad206dc005168d0356162846b074e1c74342855b02da16f412540d1890e10d2066ce2d018b38ec18c8e34818707dc6d140c18012001c05180d6815f0f942f1820e814b13244b3409f899a2f0a04ec42d0a35025e26681e70a2d000e01484bf0005022e32786d080ab13ac057404f809e2cfc33185e91ee5013e2d085e30cc617bc7b2404183360294020836f065a3cca020c3391f0500c60028902803b0014591400d96da0016006804f008200140ed801d006226b41548aa107ee0e7a018c041009e118c00e838f156100160028097156500760ed80c3000b00140bd8a90800b23fc0278a910082007402a8cff0082118c1c782a9087e05340ed801d042a00c413e80f301f203d40df800501221b8c386847f013a0f7c86189de80ab2adc1fc804f0116010402a89dc8117076c2a28ab88083010443040058d120012020c00d043900760bc8041003a23fa020c04108ca00740ed80c1087a027c04580d1071e031455989ad15420fdc3ae40c5803a2ac2060c01d03b6022c04f80c1018714e455c40c1803a10fc1608555156d027e00e804f809e2aea045c08b003a2182045c01d0439013e0068a91009e076c060800f150a0b2c04f856b01150306345800d02f623fc4ee85e11571027e0fb82ad002a1672027c04f02f201040ed8181003a12ac2388ab311fe027c21f8860809f00740c081790082218455c83f911fe1e7c02740bf89e209d205dc05d0259025e05d83e908c2025c21e847f0dca3dd400682bf11fd025e05f80970176003448380c110ce060454d40c1823a00341f4843f013e3b2c54d8041017a1a6a05fc0bb017e060400680c2817f02ec1f48461018210f423f86e51eea003485480be818302ec00680c10302030e47d8c491539030605d800d012e241c433827f159502fe4058c4910d102ee0ed853d017605ec1f48461087a11fc3728f750c0200340998606817705ec0ed800d0a722a6a059c5fb05aa028c5c289e70a820a3400a8f7c815f0b3487740ad85560652043c217010d02ae2218c22814b0f7c0e740a38152040a04dc15506d502560208a34810f0a54132407982aa2602039c5fd018901a616282c114b5016e11981d305390156232843f08fe1144371868919821b9433c843f054a02947ff809501ca1a240a780058bee0b140c68004804708d45894005998200143b1400f8bf60b545c282b3001e0054382400f856607dc058806f020626f402d801e801b11e400e800d001e00fc05d800f003a076c0588015056607dc10980010b2e008c2a2803f08ca0fe456d812115a5008e0ed801d001a003c01f81f701623e2445f400f83b60fe40348079096e1b947ba86d3087a01cc02a800f003a008c33280bf01e6021c04d85a306fe18144f5879b13fd026e2b382b502a212dc371868915a61e6c7508b2b03fa1bfc39a80bd1345021e50184a3166101e6039806900aa003c00e80230cca02fc04380f308ca11fc37186e50db21b4c29c8adb167a2cbc3cd8b35023a3e142f1828880e701a402a801d058a01cc21e84b71d5a440c18886e5022a02f42de8f7500462d1433280bf197203f400f807913d62b4c2d1842680e701a402a800f0046199403980878a723b6a039c0bf01fa2d14162801d1d5a440c1888115017a16f465c801f00e601e616681d104f101ce29c8ada80d30154011866500d2003446a84b31245008e02a802280d300340078539128501560c083f900aa1194034843d001e0074155847f0dc61b947ba807300f2090c02280351a06136403788430c0a16842ef8ccd01fe007c0e890df192201742c681ef106501e6034805508ca10f423f82210dc901ce232843d08fe1b947ba86e30a720aac0398243008a340c26c81d7189a22aa039c465087a11fc3728f750a7242a4232843d08fe1b947ba88730b4605c202ac3f900d210f40078539003a0aac006807300f2090c022806f00aa200c23f83010dc61b942428f7509b2201c4108427082a16842a985df199a32441034055803a0034007806f008a090c21e82ab090211fc3728f7509b2201c21385a10bbe333407f899d00a901e6006890e80e7003c0398243008a10f4155800d0a6e118c23f86e50cf23dd426c8571100d01ce006880d18822442034c181001e0aac6198069001e14e400e807300f20fe42c5824308ca0b24155847f0dc61b9468186791172289c0528fff01e602448628c7b0e1216a400085611922024c06581d30bae08c408a80bd1d9501e623288a905f61b8c3728d030cf20402039c00f0a722bda034c00f0a720604006800f055601a4619895480d30034471881f054a1414007801d07f20b24155846308fe246437282430cf201a4052816101e602448628c7b0e1216a400085611922024c64080cb03a608c43e585d701ba174c17482b11909015686f801e806310f4154837080470034844400f83b600740078479001a008c3328201030d008e007801d00de003423c80230062061c15a80af0bda1cd40e880d308f2049c20783f90a4a370c7048ef90106015428d8f6709ba04d202ac1d101a608c4032807509e610b2018c2cd0cf9008e007802307f211e42048d2d001a04bc00e806f0062061c15a85ed0e6a034c057812700f2015403982d50a7e03c4056407981a604a2011c01d00de11e40068031030e0ad42f68735015e008c256801d01a6)) (q (ReplayFast.packedGroup 6 0x19c009804300e600142a285f9091e121c00a852f06b610d47fe838b080201c603880da80e7010c00282bb02ae02840fc82130e5e123c306825100e5029e0618013000a14ec02182bb0bf20a3c14880a7014202344de848f090e183421a8ffd071616e420083bf1f12146c08a40a78186004c0b5800501ae019c0c285450522045406880a705b103460218541000a17e4237862b0a5e191c1ad861f086a1d0487240a7832e045414880d10b4e001429d80430a820a442a281830bf2042c149851b0a2a100425380a6835b2cb407d888281a3001402185410a8a17e42dc8e830b2a0d6c0684139891e1832009c0190026035a023c139008d06960d28fd502d5065e02182bb0c1a123c002418d830a001209fce391c2204fc6a6404180820d3c06d417b9cbe39cc2bf8e7882df036c28d804082db0db406d415f9e663d4418a8f4482bb2a7454a83eb11f5055605981ad00c60db43a94151917e267c1de8994827304e40a0813d1a9d04a60f3851a824f124430683a1081504966c081411aa9048e0d181ab0a36411c08a412188560e2454f801e823f01fc153411782f605f400e41158692072406d410785de036e587818501b503361c083c8819718bc1f140c783020072059c0b30199030e0be8004816702cc71b83151c6102ce18f80b280d701ac73a8e67063239b2059c32b1c55029e1ad838b01a1027608b82f0811f0aac63d408580ce3a72007c197001e02cc16a80a30bf62e144f38fb90ad20ae40fb822d0566023c04281c7007e0614412803f030a02cc59380a30bf60b545c289e70166003c15981971f7208dc061403f807e0072042c01502d901be002816880d70754195831f1cc9019608e890e80a3031c574400b830a002a012d0390ab5002e012814b02f60094018800b004a346c0a8400b838a002c1648d3506be173c02886ab09ae185c06e822f03de07a4266829c80a3071469a8287047a05543ff80dd0a1e0272021c44f0009002e0058025030a43c40a5400b859a009400582df030a0a1413881c50295002e037804305ba002a021c2cd2161002e0c2800500de06040128051001601ac021806480df089c17f4043808608f401281850295010e028800b014e01ac0c280050302009406e822b00de07a402181bd025101be0d887d103dd01ae0c2817b0aa60b3401281f7002a0f6c1728213137a1eac17b8255017a05bc644815080a306040128051052a092400f89e700de08f403583db14b901ae0c2800500cb054c0af812703820572028c051030a05ec2a982cd004a09c41398227022a0a842fd80310cfe0542012c03f055606040c28005004a03cc03587cb00ca021403587cb03a6041c347406b80d609b4091806b038a00940798185000a0604155803f010b089c04285a1024102160e281d104860964399812480d700940c2800502f600d412182ab007e0b3460380850196185c0358dc71d3e0ba412c863b0c2e16342ea81ef094206ca035c617059a301c00283d1079e18ec2c6806b01ba00e411681fd1339032e121817b004a041c042c4f30ba63244819402582f60aac01f82cd004a021427984fb04620374276811e810b0aac121802504b6164c384818d030a001416680cb053a07ec0428d16823f090c2e984fb180e07bc08f4025855631ec0c687cb0d1e07440e98025021e089c083c185000a090c64882ab007e041c0c68c7b04b607ec01287cb21e2043c0f08c0d044a0382083c185000a090c648817b03020aac166830d01e640cc4ce8107199a00e42d081b721e204860948b4b024106de13683d1079e1f0c035c34b00d5048e1218c91059a0c342608123036d06f60de812083f7090c166818d18f6096c3848e4f004a16a406541238bae074c12184c1030a060416682ab0242310409180151c3e320412f801e836f06140028128833f160c42e407180e206dc6bb83151afd03160cf80c51c5a04e473340c586320cac06281391cd901ce306807312fd075e29f876480570aa40eb846b0bee00aa0fac74120ad07ce380827083db001408141db85a20ed20e4c1c9064e16d41c841d788d638620eace751cde0c5473441cf904a26540e5cc41164d072619381c9065a0c546be41c99aea0c8479240b5853602d2047c1f90142023c1ac89a481e303c40c28b18837f11bc14781f703f6189475541bd81e60b820ddc44f0f4106be1b68b12829b05ec00e402b829a00aa0d4c49d18d9067e73a81391c75067672081391cfd011e0238149028e351a038c071036e0c841968f28831b0a64000825682df00fc0184111800a190a035c06b03de04420b6c2b305421de426980a9033500ae15490a905c22e54386802b0d1206340b68ba502dd066e1428bfe82ab0b4439290e280c72a640c28154800b00140314195800a24520c5c0051035062600286b682f300141b94177800a0dea0bac005148d05c60028a8882d300145844167800a2bea0b0c0051671057e00289e282bb00145554159800a2af20aac0051589054e0028ac682a30014564414f800a28520a5c00512f504d600288c6826700144c44131800a2662094c0051391049e0028864824700144e14121800a20ba088c005135104160028376820700145b54101800a2da207fc005114103f60028af281f300144df40f7800a29d207ac00514d503c60028b5a81d3001449f40e5800a) (ReplayFast.packedGroup 6 0xc60a68045006104ee09d8112817f056c05f85128327033c05a805f1add00ae162802a830f11341a1849101be10947d4416183ca45620a9c00502c201140a9404b80963a5c89d415d804e1e32062c15d19cd016602c8302816702cc7958d71018a3c82059c18701b602cc79f41879af2029c6c0417da0a235920bcc3f5163d05de7988d8502123d72033c5a100cd05b60b68b1282df3d6479b80d301a202946c48f670c963d220b5c035030d058e11b829e82bf2f2c2ee415d8506427a0aace0101e237ba0a2c3650abe005a083cb1f020e2c4a09fc0131465042e029810b027740640934139815a04ca09bc16319bd04ae0958137043e086472d41379b96086c6e7412b9caa39841118dcc824f0c4c0bc4125862605da091c31305f10486189900a82270c4c814410b86260bf206dc33101b5042619980da81e30cbc06d40d787f6036a069c32d01b5034619580da819f0cdc06d40c5864a036a060c32301b502e619080da816f0c7c06d40b5863a036a059c31b01b502a618c80da814f0c5c06d40a5862a036a051c33901b5027e19a80da8137140c06d408985a207ca043c2ab04ad020614b80868067115401940798b12029203ac4f1013d01ae0218b4880cf06ec0024063a176400c020405f8652036a028c2a90bea0abc359403ba0a207aa01bc07b00ea007a00dc3db1619004e00980050a76010c15d85f901be019c24784870a8a18342978037003600ec36e806280770014033848f0a8a14ec2fc82bb0086004c06f84870c1a14bc01b801b030a060c01d821300a2036c20580791d72266c03a81a302aa44347e4403b8bf20aec02180050a76004c06f8067090e123c2a2860d0a5e00dc00d8015030a060c5d181bf1ffa222401d805180fe266a01dc0b503ee15cc5d180db081601e41df83c109fe017c38c8039017202ca01bc0150686146c094807b00ea084c38c8ba300f20e6c205401b80ce004c15d8043000a123c30685450a8214bc243801502fa17e401b811300360ff420185a507360e8485d80db0e220d6c0088019025a09d4028401b806e019c00982bb00860014247860d0a82037c0c2853b00360a2c39d81bf1d36084c2dc81a312f9006e01b82bb00860014033848f0c1a004c06e80df030a14ec7e18573221a07dc00d8f8912f900de15d8043000a019c247860d0a8a1504243801301be00540c185f90076084c0cd8ba3016a0e6c7fe85b9006e01f40758256806f0aec021800500ce123c3068541090e004c06f80150bf2151401d821317460e6c7fe85b9111202d406e840b077e0f0427f805f006e048201dc06700260aec0218005091e18342978545090e060c29d85f900760224035856f00f21a4c04d80611f9202040d1910c8137036c0aa81230a060672035c06b000a022406d80670576010c247860d0b4205f40c2840b0dba0572035c08901b60aec021800500ce123c2a285410a5e121c0be828b0c3e1d040fa8127025e0146062806b06da0142044c005002601fc04d40678a8a001403384890026037406f8185008617e404480a300f601d409080b51f122a42051c005013706144c94089800a06144c9809b000a019c244801301ba037c0c281830a76010c10185f900f601fc06d90bb01460fec04480f1165a06b40ec408987f6140c0d78f131ea207940f380888147043407580b51f11026e00980a70072028c06f8067000a122404d81850a7602a405b81f91f12266a05bc01f00ea266a054c013014e00e405185af01be019c00284890136037429d841d153e02dc00f80db217601d41fd85030a36057a053c0a30b5e0ea2051c01300ce0014244809b0306042430483a8813700542fc8019070a182a033c0050026010c248846d00ce01fc06d90bb2075019e0028043092211b4176817d030a019c00281850dba25ca033c151132d00ce2d28788802700cc02180130a76063454885af07460e0c44482f500cd02360928149159901ce09b813f027605146aa403380e6004c01980410a8214ec277841f01c2418428a821103d101ce009804300821504002853b006613bc289818d0a2a05f41768545057617e4236830700e602342978078811b00541ed812b01c206944f3871905b23e2412640738026010401984ef00260014021846d092222243048766806701cc009834701b600140198183011a04340cf854e811b004c1a380410a8214ec03385128113070c6ff8f3f1dde0364795407380260d1c02085410a76144c886806782de019c8654013800a004c02182bb091e038410880a90c1a005424385f901120e6c0c1843501d615047fe85b90a5e064c7f8806704ae09143dd83bf07c1019e27e84f10229004e046807300ce004c00a80cf03ee15140218005057602a405189bd091e14bc4ba860c811b004c06980cf003e026c0468073000a045c2a280430bf214bc03c812f091e0322046c07300ce004c00a80cf022e15140028183008617e408680c101d643e421a4073890e0012033c013019e00142a2853b07fa100c18481150a82144c253835b090e00540218005057617e41cd81388027001400983fd08061e44021800500260aec039801502fa17e406b808d091e121c0334073808604542a080050026100c29d8513094e151415d85f900220d6c2478487002a019e1cd860c8027001402182bb0272030c053807301ae))) (q (q (ReplayFast.packedGroup 6 0x39e00380db1dbe03c40538ef11dce13bc0b280b10016051c71380391fee050472c40db81ce3b7c06d8d6281cf017c0678d6080c7018c82880c080c7001c27881a6806b00d44d0803500c6034407390511de9039e01a806301a6192c0be402d898e08140164063806a41447704035800e03040598063006a3b82031c0630166030400380a5006a3ba2031c0b30182001c777803589e2079424b401f9be237e40528dfe800f044400380f3003e026c2c780a0803f037c0599003000f01040608061003e392c0038590803f0304020806101be14e40748ec700c63fe4215842506ae0f5c07f80351f6e0e94073801e8223001c06b816e8163390c058410389d6069a07cce6b014a39da066c1a709e213ac118866914d1013e05d830a808b15ec2c08f04800f040c07c8007000a01040278609000e00dc022800520a23b1c7fc868306760e04066904f1c8e07ac83740f9800e001407c402d86c200b2087cdb301a23702027c007000a01047fc804e81f342ec0204007806e001427784c90b1e390c07c864b200602c47e68e23000e011c1eb800b01d5040e00280c10b1e040601381a681f3163c28e40c1818203e207ec10101f903ce01a83690b1e109402440b38166064c05980f31ae602946bd40f3816602e40698f22818303cc04f80c081e703cc05a805f1e4903ce79680a71e81030607c80c101e23c82044c09b011103361c080f2811302240664101820202d402f8efc82033c2c0538efe81ff13e4341804e81fb3c3478980a51e0103e607c8f2b1e4602dc79940f981f23cfc0548f5081f302940688f4481ef070c0528eb48003061c00040f5828a0002079cadf000103a67d4800081cb0d9400040cb8196000206ac0d50001031e11f8000818b17fc00040bb8ade0002058c6a7000102b6176800081431254000409b88da000204ac4030001023e20080008113112c00040878c660002040c62f000101be237800080ab18ac00040518c720002024c491000101162468000807f122c00040378912000201ac44d000100c60b68b24804f04fc0bf40219952187a00ec4870001006e374901d02b900460c28000801b138409d400b83060002004cbe1029241a2002c48f0003039400e8001001a00140e680fc80030004099801100020b2c0a68031006a006c57082e90486002400582b3001a001408180150a8e06443e3401b8c36185c0c74011800200c4013801101be04cc2eb86cd02290046005801500020b2c00881ab0322090c09940118012002c159800d000a066c3e38fb080030024000800b0566009c006800503461d5c06f8037119a2f2c70f802080130004018800b0566009c00280b101f23e240d1828f003a1d5c16f8037119a2f2c70f83c30d1e1a0c0ef4001801607e40508f890262004400c800b0566002400d800102ae07e408780a11f1204ca018c03f001700c400e800b01f900c607a800d0202053c11c80c701fe0074013814d03da184c0cc8045006204d403f81f0806303fc17080f3029a062c01880e4808b053c00680c701fe040435987130cae009c002809b01ae3c5c78e8585081a18ec0d4855315c2077c07c4031801a040416080510c2609040cc8086804f009c0248170804f007402480450302009c07f816300dd009e013803101e6060407f82e1009201ba018c031008a078c0a680490556057c0f284c909e20034002808704ba011c2a883ff1c85009e018804503c6053402482ab02be07940ca80270546015470781431aa50156018804503ca003408080050afe1f446ac81431c29009e0c080ff0092001407980270b420152013c031008a078c0a680490556057c079818101fe09640a68049032a00c40408089004e178c2f78e7a811301240028055969605a2013c409071a003401884f1034e0cf40a68049032a01140f28055004e178c6ad4055806205340248195008a078c2f18e50804f131401381a10d22412435d878d02460134732404981ca0074022818101fe00c40f1808f01e6090c15582590b422d2c0f64045815a0072018c03101d2037c26480dd00920034002870f0a2a129c276805501122b840ed84bb0832109408882dd06d201144bb408984620034002863b003a19a43e5809480ab003407484c90092145427684a701ba1c3c118851b0686001402a814b0c76054a02ac231001a04040a68195025e05ec09583ed01ed012607481e700fe1324018800d029a0014289815b09d6012431d80c500aa0bfc30a816b012a0374334404989920034074807f0a2613ac253815b029a052c206804902b204e405d808882b30034080814d032a04bc0bd403181d200340028031099201fc0d48512818b0034002863b003a037406281538cd205d20a5c00d0f5218740884139801a132403f80be80ab03a400684c900fe144c0ad80548177092405d40e9803a060407f80e901e60b840f641038a46005475040e981d2039412182ab04b6168407480e50f9616f40c08243055603fc28081ed05c2136438181470be503a60b8806f030203fc0068c41015a07a40d18005172a02442a68c830a423fcc0b340ad801a04e40a54045801a0534056827505d2343a018c00d000a31ca006c0fd000a040c00e80e5030203fc1558243029a136400687bd01d10036006801d0e62054c0c080ff008a002c04a8031058205641e28cfb0d09) (ReplayFast.packedGroup 6 0xb401d80df0032051c00d4019806a38a2004c0090072007c1a180091eba3cc46908d1f004e023c03e807700fe045c06f803f003a04b46df801901de013c21a835d21f1002606f80270052007c047834300ee045c06e812d0062038c02980451e7237140178361010600240238126804f037401340359c66390401a8d94804f00a40018057003e0d0c03e807700fe037c049804d1eba3cc47018dbf09b6013c1ae80270d8e044a013cf5d1e2a1a743288ec51d223bcc0e184d10cda13dc2c88026809f00bc25f8f1502421ae435e866b0ca2454c748820321ce070a026c0570062011479c8dc5005e0d84041810b0012049c08c80478932022a022c4db0312098c00440319c1637ac6c880351be900a600f833f06863d0c7888f291e9a00d4018401f801a00a40238045014a027c6c98ebf01ba037c00f4045808e0034014805f001a00a4023804501ba3ca47848df500a6013408286cb0aea00f40d3815b09e23cf48408ee4809b15e42bf81031e7501161ae8044808f3cc400680291e863c540548f5d1b26070c06f8dbf00723d0c0548f5d040a036477984c902c1011601e8100805301741e68028807303747014001800e000403f8045008e01b4003807d0016045c7ac80390097051c01d8e3c808f001c06f807d0016045c6e18039028e00ec6ca4045800e01f400581171e6e00e40a38e3300773a7c05d8ff680730504001402d805a0d14006403181be36ea016c00d00060d0406f814100373d6479b8f671e3600d46e1400d801a006c744802d0c961642016c00d0036001c744801104ee0144016875b04ea00c47ae8f1d1ee215fc56c4031801a001c00d827704ea00c42f38f5e806303440228ad8805b006c028800d00c23a24008802d03ba03b40ce80d1008a266a016c01b00a200ea014c04f016d006e00680030036030408b80dd099200f405f80650199007e7948f431e2237f40168dba803700f4008800d01be001c01c803f0136002c28d815b00f60f74215801f06d200c4076400d801a006c08480a31e61006e0238d84801b000c0068d8b003600346c5803d034d006e27884ef09da359c6bf80a707720162006c13d000739dc0018e6a8013014c09d4003800603541ae806300023574014804b0a22002419e8e71009a003400d878d1d02394c32e80750aea397434a82150c8d012e00180cf0006035403180011aba00a473180a1001a012c0638e7080c7000c06980630c963572006c04d001a0352001c0cb00e6000a065ce7f1b3600d47314073819639fa001c0df00e639fc6ae800300520d748008fe30249035600180df1b360d8403cc0111625000e6ae80d30052398c004808f00f2000a067d05d1d01000e6ae8e7f022a000c0634079867a39c41798e81016601e2065c5811cc5031e8308e5c818b0af466040a18136023c05040ab8dae02aa061c8fb023a2a52060c0390181016680f8fdd00b100361ae800c80b708c4166805a816b082456a408798922cc2028c4ef034d00f6008803d16520144043806f0a6a02d2043c00b007a2ca443f80c3010e2c9a061c03d16522c4c0e089fb01962b42043c0c50a76014408b8a510046248433b82c10d120f143b78b20807b00f4043800b002214e4299403d810e00f40088b1e807b02e401e8c4100222c9a05cc00b0133004443f403d810e002c02880430a7602e4024818d00a2041c43f8b1f13f62c4c07d80991c6600f46da40b9810e030c0088921163e0ef4590408780a202ec00881170c1e02e2040c011164101460408051010e045c05ccb21165231244904087810e014405c8117010e014459380811652248406a800b10fd02e60058532816f102c00340b581ea2b42059c013212902c67fa8e9c814f3d3c7af80b91b19027e7a18f4d01a23ca204bc0d301a2362a046cd7701463ce2039ce7701a239fa031c0f91ce1012604d808f009100e60028039000a018c05280d11e9900e606380391eb9018e063805f9e5202dc79c404781a235da01cc0a91e8500d62c0915a803f0e040754007807200d4003804701ba192c00f40478072001c0238df11bfe034c6a24047806a37440594039806a011c02f84ef00c6098401c4063806a192c02fc047000e02cc06e8df7014e37ba023c035000e017c0678047016637446a14047816a017c01a800701ba192c6f64035800e010401a804700be027c06e8df2808f00d4020800701ba055201ac041000e0e4c020800701ba38140688df0800f011c00380c100c2018c06b803500e6043c041872b1c963d840688f3480e7037c0234007808e192c02380d7006a03f40038f2309d2368426f400781fa011c0038073012e018c06b80a501ee00b4284407380c6035c01a81b9017a001c27784eb01fa08c46f28a6d0afe3d1c0528f3480c7011c06b8035000e3cac789807300c6129c27784ed1e7e3d5c7ac81290386178c06c8f5504061824650406380e6035c7898f2b000e011c01a8097038602340318f3e811b01cc325804680e7011c0608ec709f23d6a031c1b501b1011e05e8047000e010405984ef01c2018c05881371f99018e02090030165011e02380411c4602ca01cc007008202cc0708039011a13bc18780b120d500e602080b31c4601ca01ac007006a018c06d80e700be027c05a8ee31dba13bc0b280b1001600e40a38e24807300e47fb81411cad)) (q (ReplayFast.packedGroup 4 0x2e5438680910d121bfc05e89e9039d00660088003164e02e400380950ed100260088003164e02e400390a90e2a120c047876908822c7a001c011022e00244858009002214e40018007011e02b4050826b0a5a045c3b38019117d002629c8011003a0024592401d802214e40018007011e02b4050826b0a5a2b743b3899f003301fc0b980408013000c29f80190cee002400980b90022152c58f4019800e023c04d80110d12121432f876321d643a41c380bd15a229442a9805a8007020400180ad001202e4008800d010e11a408e80fb088602bc13d80ab0bc6094a006c011022e2482001c0030022045c0028009002602e4006801902a2007449188d512560a9423385c304a500760048011010e14b405c8011000e03ec22183bd015e2a74034811f00d5006600480130172004408b892513fe2cac0628b36801b00140088b210012004c05c8011022e047449188d5054a030c03380aa80070014296853f0022045c072812f016a000a004c007012a00cc0eb82f50002037c30483d8800700140014007800e00240038005001a00748018018803b05dc04b808c801b001c0028019079a003200dc00901c100660038005000201c2004c00500030024000800900323d64833801900123d640058117000e01f402540198012001c03e800b022e) (q (ReplayFast.packedGroup 3 0x6422387b9163e008c4fd817901f619dc33d82a5004a1a2432f84170daa17042df8cc106fa0d4c1a883950236027200cc00300f1005e00680030022002c0098b290702197c33b80228013004400380091666012405d804303962cb2004c0030022001c040804900862c9c589800d002200ac594400180de000c08b8007002602b402a809502fe0024097800100d6147c01040018002002c08680c88013015400080ad002601bc001800b002e02cc08a80850162006a001c011022e002400180191245000e00880b90006072a004c0090022000c59380b9003200746208b2a803b006405c801100062c9c00580072152) (ReplayFast.packedGroup 2 0x3d001602640008005001a00446248b28800300141d7800d000600440008b2705522c4c22281c10e1a27ec5488689001e38745284005800a000c00880071642023c0568b2718822c7c00a8088800b003400180110016002401b8005010218f40098b29002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30750 : (runProg 6 (evenMask 217) (s30750,get4 s30750 0) p30750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h39 h60 h64 h72 h76 h80 h88 h98 h103 h104 h118 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s30750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4720,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,(R Z5462 u32 32),Z1091,Z1091⟩,⟨Z2273,(R Z6132 u98 98),Z2273,Z2273⟩,⟨Z3158,(R Z7146 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z191 u76 76),(R Z5142 u32 32),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1483 29),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6394,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3458,(R Z7394 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z502,(R Z5241 u26 26),Z502,Z502⟩,⟨Z1789,(R Z5693 u27 27),Z1789,Z1789⟩,⟨Z2628,Z6592,Z2628,Z2628⟩,⟨Z3854,(R (R Z7645 u88 88) u98 98),Z3854,Z3854⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5354 u20 20) u27 27),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u109 Z2110 109),Z5859,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2859,(R Z6856 u104 104),Z2859,Z2859⟩,(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨⟨Z35,Z5072,Z35,Z35⟩,⟨Z1164,Z5497,Z1164,Z1164⟩,⟨(R u109 Z2317 109),Z6184,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,Z7209,Z3259,Z3259⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z5167 u39 39) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1499 93),(R (R (R Z5609 u26 26) u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),Z6438,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,(R (R Z7511 u64 64) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z550,(R (R (R Z5260 u32 32) u39 39) u103 103),Z550,Z550⟩,⟨Z1825,(R (R (R Z5726 u32 32) u39 39) u103 103),Z1825,Z1825⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z6628 u64 64) u104 104),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3885,(R (R Z7733 u98 98) u104 104),Z3885,Z3885⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5373 u20 20),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z2178,Z5994,Z2178,Z2178⟩,⟨Z2946,(R Z6949 u98 98),Z2946,Z2946⟩,(R (R (R Z4440 u26 26) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5098,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R (R (R Z5524 u27 27) u39 39) u103 103),Z1254,Z1254⟩,⟨(R u45 Z2335 45),Z6238,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3315 u124 124),(R Z7282 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z317,(R Z5198 u20 20),Z317,Z317⟩,⟨(R u29 Z1567 29),(R Z5641 u26 26),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R Z6478 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3644,(R Z7539 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5288 u39 39) u103 103),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1854,Z5754,Z1854,Z1854⟩,⟨(R u118 Z2778 118),(R Z6712 u64 64),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z4188,(R Z7770 u104 104),Z4188,Z4188⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R (R Z5396 u20 20) u39 39) u103 103),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2218,Z6030,Z2218,Z2218⟩,⟨(R u60 Z3004 60),Z7016,(R u60 Z3004 60),(R u60 Z3004 60)⟩,(R Z4528 u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5119 u26 26) u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1359 u92 92),(R (R Z5551 u39 39) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2383 45),Z6286,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3353,(R Z7339 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5218,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5666 u27 27),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6556 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3756,(R Z7590 u98 98),Z3756,Z3756⟩⟩,⟨⟨(R Z695 u16 16),(R Z5320 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1937,(R (R Z5819 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2817,(R Z6808 u98 98),Z2817,Z2817⟩,⟨(R (R Z4270 u20 20) u32 32),Z7819,(R (R Z4270 u20 20) u32 32),(R (R Z4270 u20 20) u32 32)⟩⟩,⟨⟨Z1018,(R Z5437 u26 26),Z1018,Z1018⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨(R u60 Z3054 60),Z7093,(R u60 Z3054 60),(R u60 Z3054 60)⟩,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5059,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1119 u54 54),(R (R Z5473 u39 39) u103 103),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6140 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u118 Z3195 118),(R Z7157 u64 64),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R u65 Z227 65),Z5148,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1487 93),(R (R Z5593 u26 26) u27 27),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2471 80),(R Z6410 u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3465,(R Z7493 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z506 u76 76),(R Z5246 u26 26),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1812 u103 103),(R Z5700 u27 27),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2661,(R Z6600 u64 64),Z2661,Z2661⟩,⟨Z3866,(R (R (R Z7651 u64 64) u88 88) u98 98),Z3866,Z3866⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5358 u20 20) u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z2122 109),Z5958,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u118 Z2867 118),(R Z6868 u64 64),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z4388⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5079 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,(R (R Z5509 u26 26) u27 27),Z1190,Z1190⟩,⟨(R u109 Z2321 109),(R Z6196 u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3292,(R (R Z7237 u64 64) u88 88),Z3292,Z3292⟩⟩,⟨⟨(R u72 Z285 72),Z5176,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1510 29),(R Z5619 u26 26),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),(R Z6446 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7525 u98 98),Z3589,Z3589⟩⟩,⟨⟨Z558,(R Z5266 u32 32),Z558,Z558⟩,⟨Z1829,(R (R (R Z5731 u32 32) u39 39) u103 103),Z1829,Z1829⟩,⟨(R u118 Z2763 118),Z6648,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨(R Z4128 u20 20),(R (R Z7740 u64 64) u98 98),(R Z4128 u20 20),(R Z4128 u20 20)⟩⟩,⟨⟨Z924,(R Z5377 u20 20),Z924,Z924⟩,⟨(R Z2186 u98 98),Z6002,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2982,Z6953,Z2982,Z2982⟩,(R Z4468 u26 26)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5104 u32 32),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1292 93),(R Z5528 u27 27),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2339 45),(R Z6254 u98 98),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,Z7311,Z3320,Z3320⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z5204 u20 20),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1581 93),(R Z5646 u26 26),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6486 u88 88),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3675,(R Z7544 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5297,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5764 u39 39) u103 103),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u118 Z2782 118),(R Z6754 u98 98),(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨(R (R Z4223 u39 39) u103 103),(R Z7781 u64 64),(R (R Z4223 u39 39) u103 103),(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨Z969,(R Z5410 u20 20),Z969,Z969⟩,⟨Z2222,Z6046,Z2222,Z2222⟩,⟨Z3038,Z7054,Z3038,Z3038⟩,(R Z4552 u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5126 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1403,(R (R Z5560 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u45 Z2395 45),(R Z6354 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3373,(R Z7356 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z440 65),(R Z5223 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5674 u27 27),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6564 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3762,Z7598,Z3762,Z3762⟩⟩,⟨⟨Z724,(R (R Z5328 u20 20) u27 27),Z724,Z724⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5828 u39 39) u103 103),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2828,(R (R Z6819 u88 88) u98 98),Z2828,Z2828⟩,⟨(R (R (R Z4284 u20 20) u39 39) u103 103),(R Z7829 u64 64),(R (R (R Z4284 u20 20) u39 39) u103 103),(R (R (R Z4284 u20 20) u39 39) u103 103)⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5442 u26 26),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u12 Z2249 12),Z6092,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7111 u88 88),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩,(R (R Z4628 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5063,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 Z1140 118),(R (R Z5481 u39 39) u103 103),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u45 Z2297 45),Z6154,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3232 u64 64),(R Z7180 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z247,(R (R Z5157 u39 39) u103 103),Z247,Z247⟩,⟨(R u93 Z1491 93),(R (R (R (R Z5600 u26 26) u32 32) u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u104 104),(R Z6418 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3495,(R (R Z7502 u88 88) u98 98),Z3495,Z3495⟩⟩,⟨⟨Z510,(R Z5251 u27 27),Z510,Z510⟩,⟨(R Z1817 u103 103),(R Z5711 u32 32),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2673,(R Z6608 u104 104),Z2673,Z2673⟩,⟨Z3875,(R (R Z7659 u64 64) u88 88),Z3875,Z3875⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5364 u20 20) u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2151,Z5966,Z2151,Z2151⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6900 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,Z4408⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5086 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z5513 u26 26) u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2325 109),(R Z6204 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3299,(R Z7251 u98 98),Z3299,Z3299⟩⟩,⟨⟨(R u72 Z289 72),Z5182,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1530 93),(R (R (R Z5625 u26 26) u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),(R Z6458 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,(R (R Z7530 u64 64) u98 98),Z3613,Z3613⟩⟩,⟨⟨(R Z562 u76 76),Z5278,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1833,(R Z5737 u32 32),Z1833,Z1833⟩,⟨(R u118 Z2770 118),Z6660,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨(R Z4142 u27 27),(R (R (R Z7747 u64 64) u98 98) u104 104),(R Z4142 u27 27),(R Z4142 u27 27)⟩⟩,⟨⟨Z931,(R Z5383 u20 20),Z931,Z931⟩,⟨Z2197,Z6014,Z2197,Z2197⟩,⟨Z2992,(R Z6992 u98 98),Z2992,Z2992⟩,(R (R (R Z4484 u27 27) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5108,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1342,(R (R (R Z5534 u32 32) u39 39) u103 103),Z1342,Z1342⟩,⟨(R u109 Z2359 109),(R Z6262 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,Z7318,Z3328,Z3328⟩⟩,⟨⟨(R u72 Z331 72),(R Z5209 u26 26),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1592 93),(R (R (R (R Z5655 u27 27) u32 32) u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6536 u98 98),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3696,Z7553,Z3696,Z3696⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5308,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u45 Z1879 45),(R (R Z5795 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u118 Z2786 118),(R Z6763 u64 64),(R u118 Z2786 118),(R u118 Z2786 118)⟩,⟨Z4248,(R Z7797 u104 104),Z4248,Z4248⟩⟩,⟨⟨Z979,(R (R Z5423 u39 39) u103 103),Z979,Z979⟩,⟨Z2235,(R Z6056 u88 88),Z2235,Z2235⟩,⟨Z3044,Z7082,Z3044,Z3044⟩,(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5130 u27 27) u39 39) u103 103),Z141,Z141⟩,⟨(R Z1408 u92 92),(R (R Z5565 u39 39) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2420 109),(R Z6370 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3384,(R Z7369 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z455,Z5228,Z455,Z455⟩,⟨Z1729,(R (R (R Z5681 u27 27) u39 39) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2605 113),(R Z6572 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3794,(R Z7606 u104 104),Z3794,Z3794⟩⟩,⟨⟨(R u80 Z755 80),(R Z5338 u20 20),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z2047,(R (R Z5834 u39 39) u103 103),Z2047,Z2047⟩,⟨(R Z2836 u103 103),(R (R Z6840 u98 98) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨(R Z4296 u20 20),(R Z7839 u64 64),(R Z4296 u20 20),(R Z4296 u20 20)⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5448 u27 27),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u60 Z2254 60),Z6106,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z7130 u98 98),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩,(R (R Z4644 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5067,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,(R (R Z5486 u39 39) u103 103),Z1154,Z1154⟩,⟨(R u109 Z2313 109),Z6170,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3243,Z7202,Z3243,Z3243⟩⟩,⟨⟨Z267,Z5163,Z267,Z267⟩,⟨(R u93 Z1495 93),(R (R Z5604 u26 26) u32 32),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2498 49),Z6426,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3501,(R Z7506 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z516 12),(R Z5256 u27 27),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1821,(R Z5721 u32 32),Z1821,Z1821⟩,⟨(R Z2678 u124 124),(R Z6620 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3880,(R Z7669 u88 88),Z3880,Z3880⟩⟩,⟨⟨Z883,(R (R Z5368 u20 20) u32 32),Z883,Z883⟩,⟨Z2162,(R Z5982 u88 88),Z2162,Z2162⟩,⟨(R u113 Z2933 113),Z6925,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4426 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5091 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1205,(R Z5519 u26 26),Z1205,Z1205⟩,⟨(R u45 Z2330 45),Z6212,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,(R Z7265 u104 104),Z3310,Z3310⟩⟩,⟨⟨Z293,Z5192,Z293,Z293⟩,⟨(R u93 Z1534 93),(R (R (R Z5630 u26 26) u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),(R Z6466 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3635,Z7535,Z3635,Z3635⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5284,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1837,(R Z5745 u32 32),Z1837,Z1837⟩,⟨(R u118 Z2774 118),Z6694,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨(R (R Z4159 u39 39) u103 103),(R (R Z7758 u64 64) u98 98),(R (R Z4159 u39 39) u103 103),(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨Z936,(R Z5389 u20 20),Z936,Z936⟩,⟨Z2209,Z6022,Z2209,Z2209⟩,⟨(R Z2996 u124 124),Z7003,(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R (R (R Z4521 u32 32) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5114,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1355 u92 92),(R Z5540 u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2363 109),Z6272,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,(R Z7324 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u72 Z380 72),Z5213,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1604,(R (R Z5659 u27 27) u32 32),Z1604,Z1604⟩,⟨(R u49 Z2577 49),(R Z6544 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3716,(R Z7571 u88 88),Z3716,Z3716⟩⟩,⟨⟨Z671,(R (R Z5316 u20 20) u32 32),Z671,Z671⟩,⟨(R u109 Z1917 109),Z5806,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2805,Z6775,Z2805,Z2805⟩,⟨(R Z4258 u20 20),(R (R Z7802 u64 64) u104 104),(R Z4258 u20 20),(R Z4258 u20 20)⟩⟩,⟨⟨Z984,(R (R Z5432 u26 26) u32 32),Z984,Z984⟩,⟨Z2239,Z6068,Z2239,Z2239⟩,⟨(R Z3048 u124 124),(R Z7087 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R (R Z4590 u39 39) u103 103)⟩⟩,⟨⟨⟨Z177,(R Z5136 u27 27),Z177,Z177⟩,⟨Z1412,Z5575,Z1412,Z1412⟩,⟨Z2435,Z6378,Z2435,Z2435⟩,⟨Z3452,Z7379,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z470 12),Z5234,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1736,(R (R (R Z5686 u27 27) u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2615 113),Z6580,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3821,(R Z7617 u64 64),Z3821,Z3821⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z5345 u20 20) u26 26),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5846,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2840,(R Z6848 u104 104),Z2840,Z2840⟩,(R Z4312 u20 20)⟩,⟨⟨(R u93 Z1076 93),(R Z5455 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6120,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7138,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4732,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R Z5463 u32 32),Z1095,Z1095⟩,⟨Z2279,Z6134,Z2279,Z2279⟩,⟨(R (R Z3179 u54 54) u64 64),(R (R Z7151 u64 64) u104 104),(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z5144 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1484 93),(R (R Z5589 u26 26) u27 27),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6398 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3460,(R Z7489 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z503,(R Z5242 u26 26),Z503,Z503⟩,⟨(R Z1791 u39 39),(R Z5694 u27 27),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u60 Z2645 60),Z6594,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3859,(R (R Z7646 u88 88) u98 98),Z3859,Z3859⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R (R (R Z5355 u20 20) u27 27) u39 39) u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u109 Z2115 109),Z5862,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z6857 u104 104),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩,(R Z4373 u27 27)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5075 u20 20) u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z5498,Z1167,Z1167⟩,⟨(R u109 Z2318 109),(R Z6186 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,Z7213,Z3260,Z3260⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z5168 u39 39) u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1500,(R Z5616 u26 26),Z1500,Z1500⟩,⟨(R u113 Z2509 113),Z6440,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3545,(R Z7522 u98 98),Z3545,Z3545⟩⟩,⟨⟨Z554,(R Z5261 u32 32),Z554,Z554⟩,⟨Z1826,(R (R (R Z5727 u32 32) u39 39) u103 103),Z1826,Z1826⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6632,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3886,(R Z7734 u98 98),Z3886,Z3886⟩⟩,⟨⟨Z920,(R (R (R Z5374 u20 20) u39 39) u103 103),Z920,Z920⟩,⟨(R Z2183 u98 98),Z5996,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u60 Z2958 60),Z6950,(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4450 u26 26)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z5101,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1281 93),(R Z5525 u27 27),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2336 45),Z6242,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3316 u124 124),Z7307,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z5200 u20 20) u39 39) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1568 29),(R Z5642 u26 26),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),(R Z6480 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3645,(R Z7540 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5290 u39 39) u103 103),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1864,Z5757,Z1864,Z1864⟩,⟨(R u118 Z2779 118),(R Z6738 u98 98),(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨(R Z4192 u20 20),(R (R Z7775 u64 64) u104 104),(R Z4192 u20 20),(R Z4192 u20 20)⟩⟩,⟨⟨(R Z962 u27 27),(R Z5398 u20 20),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z2219,Z6034,Z2219,Z2219⟩,⟨(R u60 Z3005 60),(R Z7021 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4536 u32 32)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5121 u26 26),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1400,Z5555,Z1400,Z1400⟩,⟨(R u45 Z2385 45),Z6288,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3357,(R (R Z7342 u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z406,Z5220,Z406,Z406⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5668 u27 27),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6558 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3758,(R Z7591 u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u80 Z708 80),(R Z5325 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1947 u54 54),(R (R Z5822 u39 39) u103 103),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2818,(R Z6810 u104 104),Z2818,Z2818⟩,⟨(R Z4276 u20 20),Z7820,(R Z4276 u20 20),(R Z4276 u20 20)⟩⟩,⟨⟨Z1019,(R Z5438 u26 26),Z1019,Z1019⟩,⟨(R u60 Z2245 60),Z6080,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z7094 u64 64),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5060 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u118 Z1128 118),Z5477,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6142,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u118 Z3198 118),(R Z7162 u64 64),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5149 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1488 93),(R (R Z5596 u26 26) u27 27),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2474 80),(R Z6412 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3488,Z7494,Z3488,Z3488⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5247 u27 27) u32 32),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1813 u103 103),(R Z5703 u27 27),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2664,(R Z6602 u104 104),Z2664,Z2664⟩,⟨Z3868,(R (R Z7652 u88 88) u104 104),Z3868,Z3868⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5359 u20 20) u27 27),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2133,Z5960,Z2133,Z2133⟩,⟨(R u118 Z2868 118),(R Z6873 u64 64),(R u118 Z2868 118),(R u118 Z2868 118)⟩,(R (R Z4389 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5080 u20 20) u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,(R (R Z5510 u26 26) u32 32),Z1193,Z1193⟩,⟨(R u109 Z2322 109),Z6198,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3293,(R Z7248 u98 98),Z3293,Z3293⟩⟩,⟨⟨(R u72 Z286 72),Z5177,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1527 93),(R Z5620 u26 26),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R Z6448 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,(R Z7527 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R Z559 u76 76),(R Z5267 u32 32),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1830,(R Z5732 u32 32),Z1830,Z1830⟩,⟨(R u118 Z2764 118),(R Z6650 u64 64),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z4134,(R (R Z7741 u98 98) u104 104),Z4134,Z4134⟩⟩,⟨⟨Z926,(R Z5378 u20 20),Z926,Z926⟩,⟨(R Z2187 u98 98),Z6004,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2989,Z6957,Z2989,Z2989⟩,(R Z4474 u27 27)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5105,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1293 93),(R Z5530 u27 27),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2356 109),(R Z6256 u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3321,(R Z7312 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z5206 u20 20),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1583 93),(R Z5652 u26 26),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),(R Z6488 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3689,(R (R Z7545 u64 64) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5299,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1868 u98 98),Z5774,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u118 Z2783 118),Z6755,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨(R (R Z4224 u39 39) u103 103),Z7783,(R (R Z4224 u39 39) u103 103),(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨Z970,(R Z5411 u20 20),Z970,Z970⟩,⟨Z2223,Z6050,Z2223,Z2223⟩,⟨Z3041,Z7055,Z3041,Z3041⟩,Z4553⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5127 u27 27) u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1404,(R (R Z5561 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u45 Z2398 45),(R Z6362 u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3375,(R (R Z7361 u64 64) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z441 65),(R Z5224 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5678 u27 27),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6566 u64 64) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3763,Z7599,Z3763,Z3763⟩⟩,⟨⟨(R Z746 u16 16),(R Z5330 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2041,(R (R Z5830 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2831,(R Z6820 u88 88),Z2831,Z2831⟩,⟨(R Z4288 u20 20),Z7830,(R Z4288 u20 20),(R Z4288 u20 20)⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5443 u27 27) u32 32),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u60 Z2250 60),Z6094,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3066 60),(R (R Z7117 u64 64) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R (R Z4631 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5064,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),(R (R Z5482 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2298 45),Z6156,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3234 u64 64),Z7181,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z255,Z5158,Z255,Z255⟩,⟨(R u93 Z1492 93),(R (R Z5601 u26 26) u32 32),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),(R Z6420 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,(R Z7503 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z511 u76 76),(R Z5252 u27 27),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1818,(R (R (R Z5717 u32 32) u39 39) u103 103),Z1818,Z1818⟩,⟨(R Z2675 u124 124),(R Z6614 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3877,(R (R Z7660 u88 88) u104 104),Z3877,Z3877⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5365 u20 20) u32 32) u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2156,Z5974,Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z6903,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4416⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5087 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),(R Z5515 u26 26),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2326 109),Z6206,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3304,(R (R Z7256 u64 64) u98 98),Z3304,Z3304⟩⟩,⟨⟨Z290,Z5186,Z290,Z290⟩,⟨(R u93 Z1531 93),(R (R (R Z5626 u26 26) u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z6460 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,(R Z7531 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z563 u76 76),Z5279,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1834,(R Z5739 u32 32),Z1834,Z1834⟩,⟨(R u118 Z2771 118),Z6664,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z4149,(R Z7748 u98 98),Z4149,Z4149⟩⟩,⟨⟨Z932,(R Z5384 u20 20),Z932,Z932⟩,⟨Z2198,Z6016,Z2198,Z2198⟩,⟨(R Z2993 u124 124),(R Z6994 u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R Z4492 u27 27)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5109,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1350,(R Z5535 u32 32),Z1350,Z1350⟩,⟨(R u109 Z2360 109),(R Z6264 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3331,(R Z7319 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u72 Z332 72),(R Z5210 u27 27),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1593 93),(R (R Z5656 u27 27) u32 32),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),(R (R Z6538 u98 98) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3708,Z7555,Z3708,Z3708⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5309,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u45 Z1880 45),Z5796,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2787,(R Z6767 u88 88),Z2787,Z2787⟩,⟨Z4252,(R Z7799 u104 104),Z4252,Z4252⟩⟩,⟨⟨Z980,Z5425,Z980,Z980⟩,⟨Z2236,(R Z6062 u98 98),Z2236,Z2236⟩,⟨Z3045,(R Z7083 u88 88),Z3045,Z3045⟩,Z4565⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5131 u27 27),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1409 u92 92),Z5571,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2421 109),(R Z6372 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,(R Z7370 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z459,Z5229,Z459,Z459⟩,⟨Z1730,(R (R (R Z5682 u27 27) u39 39) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2612 113),Z6574,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3799,(R (R Z7611 u64 64) u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z5341 u20 20) u26 26) u32 32),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5837 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2837 u103 103),(R Z6841 u98 98),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨(R Z4298 u20 20),Z7840,(R Z4298 u20 20),(R Z4298 u20 20)⟩⟩,⟨⟨Z1042,(R Z5450 u27 27),Z1042,Z1042⟩,⟨(R u12 Z2255 12),Z6108,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7131 u98 98),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,(R (R Z4648 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5068,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,(R (R Z5487 u39 39) u103 103),Z1155,Z1155⟩,⟨(R u109 Z2314 109),Z6172,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3245,(R Z7203 u88 88),Z3245,Z3245⟩⟩,⟨⟨(R Z269 u8 8),Z5164,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1496 93),(R (R Z5606 u26 26) u32 32),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),Z6428,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,(R Z7508 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z517 12),(R Z5257 u27 27),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1822,(R Z5723 u32 32),Z1822,Z1822⟩,⟨(R Z2679 u124 124),(R Z6622 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3881,(R (R Z7672 u64 64) u88 88),Z3881,Z3881⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R Z5369 u20 20) u32 32),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z2165,(R Z5984 u88 88),Z2165,Z2165⟩,⟨(R u113 Z2934 113),(R Z6931 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4430 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5093,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R Z5520 u26 26),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨(R u45 Z2331 45),Z6218,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3311 u124 124),(R Z7266 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z298,(R Z5194 u20 20),Z298,Z298⟩,⟨(R u93 Z1535 93),(R (R (R Z5631 u26 26) u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,(R Z6468 u88 88),Z2522,Z2522⟩,⟨Z3639,Z7536,Z3639,Z3639⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5285 u39 39) u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1838,(R Z5749 u32 32),Z1838,Z1838⟩,⟨(R u118 Z2775 118),Z6696,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨(R (R Z4160 u39 39) u103 103),(R (R Z7765 u64 64) u98 98),(R (R Z4160 u39 39) u103 103),(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R (R Z5390 u20 20) u39 39) u103 103),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z2211,Z6024,Z2211,Z2211⟩,⟨(R Z2998 u124 124),(R Z7008 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R (R (R Z4522 u32 32) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5115 u26 26) u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1356 u92 92),(R Z5541 u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2364 109),Z6278,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3341,Z7328,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5214 u39 39) u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5661 u27 27) u32 32),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2578 49),(R Z6546 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3719,(R (R Z7577 u64 64) u88 88),Z3719,Z3719⟩⟩,⟨⟨Z688,(R Z5317 u20 20),Z688,Z688⟩,⟨(R Z1920 u103 103),Z5807,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2810 u39 39),Z6777,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨(R Z4260 u20 20),(R Z7806 u104 104),(R Z4260 u20 20),(R Z4260 u20 20)⟩⟩,⟨⟨Z985,(R Z5434 u26 26),Z985,Z985⟩,⟨Z2240,(R Z6070 u104 104),Z2240,Z2240⟩,⟨(R Z3049 u124 124),Z7088,(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5137 u27 27),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u29 Z1468 29),Z5576,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2456 u64 64),Z6379,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3454,Z7381,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5236 u26 26) u32 32),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1765,(R Z5688 u27 27),Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6586,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3826,(R Z7629 u64 64),Z3826,Z3826⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5347 u20 20) u26 26),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z2056 u8 8),Z5852,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2846,Z6849,Z2846,Z2846⟩,Z4314⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5456 u32 32) u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6122 u88 88),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7139,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5057 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,Z5464,Z1107,Z1107⟩,⟨(R Z2289 u124 124),Z6136,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3181 u64 64),Z7152,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R Z5146 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5590 u26 26) u27 27) u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6402 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3462,(R Z7491 u98 98),Z3462,Z3462⟩⟩,⟨⟨Z504,(R Z5243 u26 26),Z504,Z504⟩,⟨Z1799,(R Z5696 u27 27),Z1799,Z1799⟩,⟨(R Z2651 u20 20),Z6596,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3860,(R (R Z7648 u88 88) u98 98),Z3860,Z3860⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5356 u20 20) u27 27),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u109 Z2116 109),Z5954,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2862 u54 54) u64 64),(R (R Z6862 u64 64) u104 104),(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩,(R Z4376 u27 27)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5077 u20 20) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1186,Z5504,Z1186,Z1186⟩,⟨(R u109 Z2319 109),(R Z6188 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R Z7217 u98 98),Z3261,Z3261⟩⟩,⟨⟨Z282,(R (R Z5170 u39 39) u103 103),Z282,Z282⟩,⟨(R u29 Z1508 29),(R (R (R Z5617 u26 26) u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6442,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3546,(R (R Z7523 u98 98) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z555,(R Z5262 u32 32),Z555,Z555⟩,⟨Z1827,(R (R (R Z5728 u32 32) u39 39) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2720 113),Z6638,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4124,(R Z7735 u98 98),Z4124,Z4124⟩⟩,⟨⟨Z921,(R Z5375 u20 20),Z921,Z921⟩,⟨(R Z2184 u98 98),(R Z5998 u104 104),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2978,(R Z6951 u104 104),Z2978,Z2978⟩,(R Z4462 u26 26)⟩⟩,⟨⟨⟨Z88,(R Z5102 u26 26),Z88,Z88⟩,⟨(R u93 Z1286 93),(R Z5526 u27 27),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2337 45),Z6244,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,(R Z7308 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5201 u20 20),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1569 29),(R Z5643 u26 26),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),(R Z6482 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,(R Z7542 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5291 u39 39) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5762 u39 39) u103 103),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u118 Z2780 118),Z6741,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z4200,Z7776,Z4200,Z4200⟩⟩,⟨⟨Z967,(R Z5406 u20 20),Z967,Z967⟩,⟨Z2220,Z6036,Z2220,Z2220⟩,⟨(R u60 Z3007 60),(R Z7026 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩,(R Z4540 u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5122 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z5557,Z1401,Z1401⟩,⟨(R u45 Z2386 45),(R Z6290 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3359,(R Z7353 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z408 1),Z5221,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5671 u27 27),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6560 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3759,(R (R Z7596 u64 64) u98 98),Z3759,Z3759⟩⟩,⟨⟨Z715,(R Z5326 u20 20),Z715,Z715⟩,⟨(R Z1950 u54 54),(R (R Z5824 u39 39) u103 103),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2820,Z6811,Z2820,Z2820⟩,⟨(R Z4278 u20 20),Z7821,(R Z4278 u20 20),(R Z4278 u20 20)⟩⟩,⟨⟨Z1025,(R Z5439 u26 26),Z1025,Z1025⟩,⟨(R u12 Z2246 12),Z6086,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3060 60),Z7100,(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R (R Z4624 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5061 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u118 Z1131 118),Z5479,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6146,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3207,(R Z7169 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z233 65),Z5150,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1489 93),(R (R Z5597 u26 26) u27 27),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2477 80),Z6414,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3489,Z7495,Z3489,Z3489⟩⟩,⟨⟨(R Z508 u76 76),(R Z5249 u27 27),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1814 u103 103),(R Z5707 u27 27),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2667,(R Z6604 u104 104),Z2667,Z2667⟩,⟨Z3873,(R Z7653 u88 88),Z3873,Z3873⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5361 u20 20) u27 27),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨Z2871,(R Z6883 u64 64),Z2871,Z2871⟩,(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5082 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1195 u88 88),(R Z5511 u26 26),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2323 109),Z6200,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3294,(R (R Z7249 u98 98) u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u72 Z287 72),Z5179,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1528 93),(R Z5623 u26 26),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R (R Z6454 u88 88) u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3595,(R Z7528 u98 98),Z3595,Z3595⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5269 u39 39) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1831,(R Z5734 u32 32),Z1831,Z1831⟩,⟨(R u118 Z2768 118),(R Z6652 u64 64),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z4136,(R (R Z7742 u98 98) u104 104),Z4136,Z4136⟩⟩,⟨⟨Z927,(R Z5380 u20 20),Z927,Z927⟩,⟨(R Z2188 u98 98),Z6006,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2990,(R Z6958 u64 64),Z2990,Z2990⟩,(R Z4476 u27 27)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5106,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,(R Z5531 u27 27),Z1304,Z1304⟩,⟨(R u109 Z2357 109),Z6258,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,Z7313,Z3325,Z3325⟩⟩,⟨⟨(R u72 Z328 72),(R Z5207 u20 20),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1590 93),(R (R Z5653 u27 27) u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3690,Z7546,Z3690,Z3690⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5301,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1869 u104 104),(R (R Z5792 u39 39) u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u118 Z2784 118),(R Z6756 u104 104),(R u118 Z2784 118),(R u118 Z2784 118)⟩,⟨Z4236,(R Z7786 u64 64),Z4236,Z4236⟩⟩,⟨⟨Z971,(R Z5419 u27 27),Z971,Z971⟩,⟨Z2224,Z6052,Z2224,Z2224⟩,⟨Z3042,(R Z7056 u88 88),Z3042,Z3042⟩,Z4556⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5128 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1406,(R (R Z5562 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2409 109),Z6366,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3378,(R Z7362 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z446 65),Z5226,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5679 u27 27),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6568 u64 64) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3773,(R Z7604 u64 64),Z3773,Z3773⟩⟩,⟨⟨(R Z747 u16 16),(R Z5331 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2042,(R (R Z5831 u39 39) u103 103),Z2042,Z2042⟩,⟨(R Z2834 u103 103),(R Z6823 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨(R Z4292 u20 20),(R Z7831 u64 64),(R Z4292 u20 20),(R Z4292 u20 20)⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5445 u27 27),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6096,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z7128 u98 98),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩,(R (R Z4632 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5065 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R (R Z5483 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u45 Z2299 45),Z6162,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3235 u64 64),Z7184,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z264,Z5159,Z264,Z264⟩,⟨(R u93 Z1493 93),(R (R Z5602 u26 26) u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),Z6422,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3498,(R (R Z7504 u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z512,(R Z5253 u27 27),Z512,Z512⟩,⟨Z1819,(R Z5718 u32 32),Z1819,Z1819⟩,⟨(R Z2676 u124 124),(R Z6616 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3878,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3878,Z3878⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5366 u20 20) u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2158,Z5978,Z2158,Z2158⟩,⟨(R u113 Z2927 113),(R Z6916 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4420⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5089 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),(R Z5516 u26 26),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2328 109),Z6208,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3305,(R Z7257 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z291,Z5188,Z291,Z291⟩,⟨(R u93 Z1532 93),(R (R (R Z5627 u26 26) u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,Z7532,Z3632,Z3632⟩⟩,⟨⟨Z564,Z5281,Z564,Z564⟩,⟨Z1835,(R Z5741 u32 32),Z1835,Z1835⟩,⟨(R u118 Z2772 118),Z6666,(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z4152,(R Z7750 u98 98),Z4152,Z4152⟩⟩,⟨⟨Z933,(R Z5386 u20 20),Z933,Z933⟩,⟨Z2199,Z6018,Z2199,Z2199⟩,⟨(R Z2994 u124 124),(R (R Z7000 u64 64) u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4506 u27 27)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5111,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1353,(R Z5536 u32 32),Z1353,Z1353⟩,⟨(R u109 Z2361 109),Z6268,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,(R Z7320 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u72 Z334 72),(R Z5211 u32 32),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1594 93),(R (R Z5657 u27 27) u32 32),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2575,(R (R Z6540 u98 98) u104 104),Z2575,Z2575⟩,⟨Z3710,(R Z7556 u64 64),Z3710,Z3710⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5312,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1905 109),Z5801,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,(R Z6771 u104 104),Z2796,Z2796⟩,⟨(R Z4254 u20 20),(R Z7800 u104 104),(R Z4254 u20 20),(R Z4254 u20 20)⟩⟩,⟨⟨Z981,Z5429,Z981,Z981⟩,⟨Z2237,(R Z6064 u98 98),Z2237,Z2237⟩,⟨(R Z3046 u124 124),(R Z7085 u98 98),(R Z3046 u124 124),(R Z3046 u124 124)⟩,Z4584⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5132 u27 27),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1410 u92 92),Z5572,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2424 109),Z6374,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3434,(R Z7371 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z460 12),Z5231,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1734,(R (R (R Z5683 u27 27) u39 39) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2613 113),Z6576,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3800,Z7612,Z3800,Z3800⟩⟩,⟨⟨Z776,(R (R Z5342 u20 20) u26 26),Z776,Z776⟩,⟨(R (R Z2053 u8 8) u39 39),Z5838,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2838 u103 103),(R Z6842 u98 98),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R Z4306 u20 20)⟩,⟨⟨(R u29 Z1044 29),(R Z5452 u27 27),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6114,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7136 u64 64) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5069,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1156,Z5492,Z1156,Z1156⟩,⟨(R u109 Z2315 109),Z6178,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3254,Z7206,Z3254,Z3254⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z5165 u39 39) u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1497 93),(R (R Z5607 u26 26) u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),Z6434,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R Z7509 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z519 12),(R Z5258 u32 32),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1823,(R Z5724 u32 32),Z1823,Z1823⟩,⟨(R Z2680 u124 124),(R Z6624 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3882,(R (R Z7677 u64 64) u88 88),Z3882,Z3882⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (R Z5371 u20 20) u32 32),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z2174,(R Z5990 u98 98),Z2174,Z2174⟩,⟨(R u113 Z2939 113),Z6946,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4436 u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5094 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5521 u27 27) u32 32),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u45 Z2332 45),Z6220,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3312 u124 124),(R (R Z7271 u64 64) u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z300,(R (R Z5196 u20 20) u27 27),Z300,Z300⟩,⟨(R u93 Z1536 93),(R Z5638 u26 26),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2524 49),(R Z6470 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3641,Z7537,Z3641,Z3641⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5286 u39 39) u103 103),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1852,(R Z5752 u32 32),Z1852,Z1852⟩,⟨(R u118 Z2776 118),Z6704,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z4176,(R (R Z7768 u64 64) u98 98),Z4176,Z4176⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R (R Z5391 u20 20) u39 39) u103 103),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z2212,(R Z6026 u64 64),Z2212,Z2212⟩,⟨Z2999,(R Z7009 u104 104),Z2999,Z2999⟩,(R (R (R Z4523 u32 32) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5116 u26 26) u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1357 u92 92),Z5542,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2365 109),Z6280,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3351,(R Z7331 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5215,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u80 Z1648 80),(R (R Z5662 u27 27) u32 32),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2579 49),(R Z6548 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3733,(R Z7588 u98 98),Z3733,Z3733⟩⟩,⟨⟨(R Z693 u16 16),(R Z5318 u20 20),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨(R Z2812 u39 39),(R Z6778 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨(R (R Z4262 u20 20) u26 26),(R (R Z7807 u64 64) u104 104),(R (R Z4262 u20 20) u26 26),(R (R Z4262 u20 20) u26 26)⟩⟩,⟨⟨Z986,(R (R (R Z5435 u26 26) u39 39) u103 103),Z986,Z986⟩,⟨Z2241,(R Z6072 u104 104),Z2241,Z2241⟩,⟨(R Z3050 u124 124),Z7089,(R Z3050 u124 124),(R Z3050 u124 124)⟩,Z4596⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5139 u32 32),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1472 29),Z5583,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2457 u16 16),Z6386,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3455,(R Z7382 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z491,(R Z5238 u26 26),Z491,Z491⟩,⟨(R Z1787 u39 39),(R Z5691 u27 27),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),Z6588,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3829,(R (R Z7643 u88 88) u98 98),Z3829,Z3829⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z5352 u20 20) u27 27) u32 32),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨Z2847,Z6850,Z2847,Z2847⟩,Z4316⟩,⟨⟨(R u93 Z1082 93),(R Z5457 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2269,(R Z6124 u88 88),Z2269,Z2269⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7144 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5058,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1117 u54 54),(R (R Z5465 u39 39) u103 103),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R Z2290 u76 76),(R Z6138 u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R (R Z3182 u54 54) u64 64),Z7154,(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z5147 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1486 93),(R (R Z5592 u26 26) u27 27),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2468 80),(R Z6404 u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3463,Z7492,Z3463,Z3463⟩⟩,⟨⟨Z505,(R Z5245 u26 26),Z505,Z505⟩,⟨Z1800,(R Z5697 u27 27),Z1800,Z1800⟩,⟨Z2660,(R Z6598 u64 64),Z2660,Z2660⟩,⟨Z3861,(R (R Z7649 u88 88) u98 98),Z3861,Z3861⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5357 u20 20) u27 27),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u109 Z2121 109),Z5956,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2864 u54 54) u64 64),Z6863,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩,Z4386⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5078 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1187,Z5508,Z1187,Z1187⟩,⟨(R u109 Z2320 109),(R Z6194 u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,(R Z7219 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z5171 u39 39) u103 103),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1509 29),(R Z5618 u26 26),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,(R Z7524 u98 98),Z3547,Z3547⟩⟩,⟨⟨Z557,(R Z5264 u32 32),Z557,Z557⟩,⟨Z1828,(R (R (R Z5730 u32 32) u39 39) u103 103),Z1828,Z1828⟩,⟨(R u118 Z2762 118),Z6644,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨(R Z4126 u20 20),(R Z7737 u98 98),(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩,⟨⟨Z923,(R Z5376 u20 20),Z923,Z923⟩,⟨Z2185,(R Z6000 u104 104),Z2185,Z2185⟩,⟨Z2979,Z6952,Z2979,Z2979⟩,(R Z4466 u26 26)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5103 u27 27),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),(R Z5527 u27 27),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2338 45),(R Z6246 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,(R Z7310 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5203 u20 20),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1580 93),(R Z5645 u26 26),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z6484 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,(R Z7543 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5296,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5763 u39 39) u103 103),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u118 Z2781 118),Z6748,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨(R Z4202 u26 26),Z7778,(R Z4202 u26 26),(R Z4202 u26 26)⟩⟩,⟨⟨Z968,(R Z5407 u20 20),Z968,Z968⟩,⟨Z2221,Z6038,Z2221,Z2221⟩,⟨Z3037,Z7039,Z3037,Z3037⟩,(R Z4548 u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5125 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1402,(R (R Z5559 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u45 Z2394 45),Z6350,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3372,(R (R Z7354 u98 98) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z434 65),(R Z5222 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5672 u27 27) u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6562 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3761,(R Z7597 u104 104),Z3761,Z3761⟩⟩,⟨⟨Z722,(R (R Z5327 u20 20) u26 26),Z722,Z722⟩,⟨(R u118 Z1960 118),(R (R Z5826 u39 39) u103 103),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2822,(R Z6817 u64 64),Z2822,Z2822⟩,⟨(R Z4280 u20 20),(R Z7822 u64 64),(R Z4280 u20 20),(R Z4280 u20 20)⟩⟩,⟨⟨Z1031,(R Z5441 u26 26),Z1031,Z1031⟩,⟨(R u60 Z2248 60),Z6088,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z7106 u64 64),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩,(R (R Z4625 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5062 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1139 118),Z5480,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6148,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3211,(R Z7176 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z244,Z5155,Z244,Z244⟩,⟨(R u93 Z1490 93),(R (R Z5599 u26 26) u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2480 80),Z6416,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3491,(R Z7500 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5250 u27 27) u39 39) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1815,(R (R (R Z5709 u32 32) u39 39) u103 103),Z1815,Z1815⟩,⟨Z2670,(R Z6606 u104 104),Z2670,Z2670⟩,⟨Z3874,(R Z7654 u88 88),Z3874,Z3874⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5362 u20 20) u27 27),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2150,Z5964,Z2150,Z2150⟩,⟨(R u118 Z2877 118),Z6887,(R u118 Z2877 118),(R u118 Z2877 118)⟩,(R (R Z4392 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5083 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1196 u88 88),(R Z5512 u26 26),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2324 109),(R Z6202 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3298,(R Z7250 u98 98),Z3298,Z3298⟩⟩,⟨⟨(R u72 Z288 72),Z5181,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1529 93),(R Z5624 u26 26),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),(R (R Z6456 u88 88) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,(R Z7529 u98 98),Z3596,Z3596⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5277 u39 39) u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1832,(R Z5736 u32 32),Z1832,Z1832⟩,⟨(R u118 Z2769 118),Z6658,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨(R Z4138 u26 26),(R (R Z7744 u98 98) u104 104),(R Z4138 u26 26),(R Z4138 u26 26)⟩⟩,⟨⟨Z929,(R (R (R Z5382 u20 20) u39 39) u103 103),Z929,Z929⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨Z2991,(R (R Z6981 u64 64) u88 88),Z2991,Z2991⟩,(R (R (R Z4481 u27 27) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5107 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1341,(R Z5533 u32 32),Z1341,Z1341⟩,⟨(R u109 Z2358 109),Z6260,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3327,Z7314,Z3327,Z3327⟩⟩,⟨⟨(R u72 Z329 72),Z5208,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1591 93),(R (R Z5654 u27 27) u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6534 u98 98),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3691,Z7550,Z3691,Z3691⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5302,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5794 u39 39) u103 103),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u118 Z2785 118),Z6757,(R u118 Z2785 118),(R u118 Z2785 118)⟩,⟨Z4240,(R Z7796 u64 64),Z4240,Z4240⟩⟩,⟨⟨Z972,(R Z5420 u32 32),Z972,Z972⟩,⟨Z2225,(R Z6054 u88 88),Z2225,Z2225⟩,⟨Z3043,Z7064,Z3043,Z3043⟩,(R (R Z4558 u39 39) u103 103)⟩⟩,⟨⟨⟨Z139,(R Z5129 u27 27),Z139,Z139⟩,⟨(R Z1407 u92 92),(R (R Z5564 u39 39) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2411 109),Z6368,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3382,Z7364,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5227 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1723,(R (R (R Z5680 u27 27) u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R Z6570 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3793,(R Z7605 u104 104),Z3793,Z3793⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5332 u20 20) u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2044,(R (R Z5833 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2835,(R Z6839 u98 98),Z2835,Z2835⟩,⟨(R Z4294 u20 20),(R Z7832 u64 64),(R Z4294 u20 20),(R Z4294 u20 20)⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z5446 u27 27) u39 39) u103 103),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2253,(R Z6100 u64 64),Z2253,Z2253⟩,⟨(R u60 (R u28 Z3068 28) 60),(R (R Z7129 u98 98) u104 104),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩,(R (R Z4636 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5066,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1151,(R (R Z5484 u39 39) u103 103),Z1151,Z1151⟩,⟨(R u45 Z2312 45),Z6164,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,(R Z7187 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z265,Z5161,Z265,Z265⟩,⟨(R u93 Z1494 93),(R (R Z5603 u26 26) u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2494 49),Z6424,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3500,(R Z7505 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z513 12),(R Z5254 u27 27),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1820,(R Z5719 u32 32),Z1820,Z1820⟩,⟨Z2677,(R Z6618 u104 104),Z2677,Z2677⟩,⟨Z3879,(R Z7667 u88 88),Z3879,Z3879⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5367 u20 20) u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2159,Z5980,Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z6918,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4422 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5090 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R Z5517 u26 26),Z1200,Z1200⟩,⟨Z2329,Z6210,Z2329,Z2329⟩,⟨Z3306,Z7259,Z3306,Z3306⟩⟩,⟨⟨Z292,Z5189,Z292,Z292⟩,⟨(R u93 Z1533 93),(R (R (R Z5628 u26 26) u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3633,Z7533,Z3633,Z3633⟩⟩,⟨⟨(R u12 Z567 12),Z5283,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1836,(R Z5742 u32 32),Z1836,Z1836⟩,⟨(R u118 Z2773 118),Z6668,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z4156,(R (R Z7753 u64 64) u98 98),Z4156,Z4156⟩⟩,⟨⟨Z934,(R Z5388 u20 20),Z934,Z934⟩,⟨Z2206,Z6020,Z2206,Z2206⟩,⟨(R Z2995 u124 124),Z7002,(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4512 u27 27)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5113,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1354 u92 92),(R Z5538 u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2362 109),Z6270,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3335,(R Z7322 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R Z352 u103 103),Z5212,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1595 93),(R (R Z5658 u27 27) u32 32),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2576 49),(R Z6542 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3715,(R Z7566 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5313 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1906 109),Z5805,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,Z6772,Z2802,Z2802⟩,⟨(R Z4256 u20 20),(R Z7801 u104 104),(R Z4256 u20 20),(R Z4256 u20 20)⟩⟩,⟨⟨Z982,Z5430,Z982,Z982⟩,⟨Z2238,Z6066,Z2238,Z2238⟩,⟨(R Z3047 u124 124),Z7086,(R Z3047 u124 124),(R Z3047 u124 124)⟩,Z4588⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5134 u27 27),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1411 u92 92),Z5573,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2433 u103 103),Z6377,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3451,(R (R Z7376 u64 64) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z466,Z5233,Z466,Z466⟩,⟨Z1735,(R (R (R Z5685 u27 27) u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2614 113),Z6578,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3818,Z7614,Z3818,Z3818⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5343 u20 20) u26 26),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5839,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2839 u103 103),(R (R Z6847 u64 64) u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4310 u20 20)⟩,⟨⟨(R u93 Z1070 93),(R Z5453 u27 27),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u12 Z2260 12),Z6118,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7137 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5071,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,Z5493,Z1158,Z1158⟩,⟨(R u109 Z2316 109),Z6182,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,(R Z7207 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z5166 u39 39) u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1498 93),(R Z5608 u26 26),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),Z6436,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,(R Z7510 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z521 12),(R Z5259 u32 32),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1824,(R (R (R Z5725 u32 32) u39 39) u103 103),Z1824,Z1824⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6626 u64 64) u104 104),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3883,(R (R Z7684 u64 64) u88 88),Z3883,Z3883⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5372 u20 20) u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2175,(R Z5992 u98 98),Z2175,Z2175⟩,⟨Z2942,(R Z6947 u88 88),Z2942,Z2942⟩,(R (R (R Z4437 u26 26) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5096,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z5522 u27 27),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u45 Z2333 45),Z6228,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3313 u124 124),(R Z7277 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z314,(R (R Z5197 u20 20) u32 32),Z314,Z314⟩,⟨Z1553,(R Z5639 u26 26),Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R Z6472 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3642,(R Z7538 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5287 u39 39) u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1853,(R (R Z5753 u39 39) u103 103),Z1853,Z1853⟩,⟨(R u118 Z2777 118),(R Z6706 u64 64),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z4184,(R Z7769 u104 104),Z4184,Z4184⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5392 u20 20) u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2217,(R Z6028 u64 64),Z2217,Z2217⟩,⟨(R u60 Z3000 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩,(R (R (R Z4524 u32 32) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5118 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1358,(R (R Z5543 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2382,Z6284,Z2382,Z2382⟩,⟨Z3352,(R Z7336 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5216,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R (R Z5664 u27 27) u39 39) u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2586 49),(R Z6554 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3735,(R (R Z7589 u98 98) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5319 u20 20) u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1931,(R (R Z5818 u39 39) u103 103),Z1931,Z1931⟩,⟨Z2815,(R Z6798 u104 104),Z2815,Z2815⟩,⟨(R (R Z4268 u20 20) u27 27),(R (R Z7817 u64 64) u104 104),(R (R Z4268 u20 20) u27 27),(R (R Z4268 u20 20) u27 27)⟩⟩,⟨⟨Z988,(R Z5436 u26 26),Z988,Z988⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z3051,Z7091,Z3051,Z3051⟩,Z4604⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R Z5140 u32 32) u39 39) u103 103),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1476 29),Z5586,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6390,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3456,(R Z7387 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z495,(R (R (R Z5239 u26 26) u39 39) u103 103),Z495,Z495⟩,⟨(R Z1788 u39 39),(R Z5692 u27 27),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,Z6590,Z2626,Z2626⟩,⟨Z3830,(R (R (R Z7644 u88 88) u98 98) u104 104),Z3830,Z3830⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5353 u20 20) u27 27),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u45 Z2084 45),Z5858,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2850,(R Z6855 u64 64),Z2850,Z2850⟩,(R (R Z4337 u39 39) u103 103)⟩,⟨⟨(R u93 Z1083 93),(R Z5458 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2270,(R Z6130 u98 98),Z2270,Z2270⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7145 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30750 ok30750)
