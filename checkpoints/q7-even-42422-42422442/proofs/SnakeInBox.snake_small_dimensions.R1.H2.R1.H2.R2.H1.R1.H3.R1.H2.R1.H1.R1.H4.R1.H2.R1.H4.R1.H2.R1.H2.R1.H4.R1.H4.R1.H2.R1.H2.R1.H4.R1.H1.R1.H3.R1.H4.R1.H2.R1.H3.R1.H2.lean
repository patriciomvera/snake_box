import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s28552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900812295390167080) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 7895990184446622285868) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 1130522263792844822) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724936101522781667380) (lf 1044925280483409956) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 13490004103) (lf 1135014320695902262) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 7527172397661583638574) (lf 16308953267) (lf 16308953267)) (node (lf 778333) (lf 17181925456) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 9003074054247129382960) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 98966046916740) (lf 918826688060915742) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548349) (lf 9298059833138968330294) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1153040260990173192) (lf 1990851) (lf 1990851)) (lf 3391789)) (node (node (lf 88859811120682653817520134) (lf 139646433230878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1130480481410842632) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 8707908119275567382548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408241))) (node (node (node (lf 1335443) (lf 94568939257900) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 7896026213243641315372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 137999850012710) (lf 6510223433) (lf 6510223433)) (node (lf 13798700558169410289718) (lf 1153052357497307172) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13758472331) (lf 138551552344128) (lf 13758472331) (lf 13758472331)) (node (lf 1098977826827436180) (lf 1144009971320225838) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056403) (lf 1130538762238869612) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 8560262135479863541828) (lf 3162371) (lf 3162371))) (node (node (lf 188437) (lf 819750793317302302) (lf 188437) (lf 188437)) (node (lf 4362592287) (lf 9372080996614564446262) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 738667310071709708) (lf 16443580645) (lf 16443580645)) (lf 3195205)) (node (node (lf 1384489) (lf 783718700582027304) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 1130537656016338952) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 7969786155846221561878) (lf 139104127590573) (lf 139104127590573)) (lf 3391869))) (node (node (node (lf 11074084997) (lf 900827139535339566) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221903) (lf 94564443127852) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400518164) (lf 1130538758212337712) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896681) (lf 8781623047872106397734) (lf 16577896681) (lf 16577896681))) (node (node (lf 1215988393071165446) (lf 112161125564492) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9076653868811560468630) (lf 1144013269854847028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 7305586267904576503816) (lf 6510338079) (lf 6510338079)) (node (lf 3293449) (lf 1153040265150922822) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399830) (lf 1144013269854748702) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 117654187327552) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 6125057700878335901710) (lf 7449927751) (lf 7449927751)) (lf 3375445)) (node (node (lf 7046832169) (lf 900812289283194920) (lf 7046832169) (lf 7046832169)) (node (lf 128106595131529) (lf 1130485979371716622) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718439) (lf 1153051257046138902) (lf 17114718439) (lf 17114718439)) (lf 95662008287262))) (node (node (node (lf 2617434119) (lf 98962489499700) (lf 2617434119) (lf 2617434119)) (node (lf 35737416605737) (lf 9297969756748374245422) (lf 35737416605737) (lf 35737416605737)) (node (lf 8191327264458147414166) (lf 140754334285892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 972874282441506864) (lf 1040507) (lf 1040507))) (node (node (lf 1155209) (lf 117660831187030) (lf 1155209) (lf 1155209)) (node (lf 516139) (lf 963869282746941492) (lf 516139) (lf 516139)) (node (lf 843843) (lf 1153018270757289992) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 9076861052532334362712) (lf 3473695) (lf 3473695))) (node (node (lf 99517413531813) (lf 918844280247222302) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 1135019264605585484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 9003074035555431710734) (lf 1908841) (lf 1908841)) (lf 3408225)) (node (node (lf 1044928033423917192) (lf 9298077839840896450600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162629) (lf 1130511268542185492) (lf 59928820162629) (lf 59928820162629)) (node (lf 1657385143260479536) (lf 9002803831672416895012) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 117653516083230)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841537642201128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307602444) (lf 6715425585324827770924) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040681615) (lf 1130537656955863062) (lf 16040681615) (lf 16040681615)) (node (lf 16443662517) (lf 1107975676206120996) (lf 16443662517) (lf 16443662517))) (node (node (lf 900812293645844612) (lf 112161125400640) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852171315) (lf 918829987132964910) (lf 7852171315) (lf 7852171315)) (node (lf 778323) (lf 1130537661385048152) (lf 778323) (lf 778323)) (node (lf 14093884496544365527102) (lf 1153056756349190192) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5838725143) (lf 1144006672784883742) (lf 5838725143) (lf 5838725143)) (node (lf 4094074925) (lf 918834385984782390) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 9076861008551869251592) (lf 1876069) (lf 1876069)) (lf 3195187)) (node (node (lf 100616656707719) (lf 7379472340983537303592) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 1130494775062216712) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478797) (lf 6125057705276382412822) (lf 68726792478797) (lf 68726792478797)) (lf 3195253))) (node (node (node (lf 872488965) (lf 94563637682220) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 900814488306450476) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 1130534359494672422) (lf 16309215443) (lf 16309215443)) (node (lf 17114783975) (lf 8560081975002093977638) (lf 17114783975) (lf 17114783975))) (node (node (lf 11610988677) (lf 918844288233209928) (lf 11610988677) (lf 11610988677)) (node (lf 3691307031) (lf 7527091336166825705524) (lf 3691307031) (lf 3691307031)) (node (lf 6510321749) (lf 1130537662861443182) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 1153049061109858372) (lf 3227907) (lf 3227907))) (node (node (lf 729109) (lf 963865983540641822) (lf 729109) (lf 729109)) (node (lf 4228243487) (lf 109957605818432) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 1153012773467504652) (lf 15906676933) (lf 15906676933)) (lf 3162439)) (node (node (lf 3288670247) (lf 7527082322370501181480) (lf 3288670247) (lf 3288670247)) (node (lf 57730333745161) (lf 1130484879725854732) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930598572) (lf 9076590800270807924758) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 963877534318641198) (lf 13221601413) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 9298122878036193493036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426915254295) (lf 1130512371275055172) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577798361) (lf 1153051258119880742) (lf 16577798361) (lf 16577798361))) (node (node (lf 1171595) (lf 1135019269370642508) (lf 1171595) (lf 1171595)) (node (lf 4362526761) (lf 900818887963639860) (lf 4362526761) (lf 4362526761)) (node (lf 1827031) (lf 738665111048454152) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 1044953867785797712) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 100061195714590) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 139646433230912) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 7969732108252646506510) (lf 6912794663) (lf 6912794663)) (lf 3539285)) (node (node (lf 97318121824421) (lf 92365419708456) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044945627757707400) (lf 1130512367651176462) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1144045712696983726) (lf 7305658340891777351716) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 100066497314846))) (node (node (node (lf 10134560903) (lf 1144013269854871604) (lf 10134560903) (lf 10134560903)) (node (lf 97318524526761) (lf 7527091332868290822190) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 1130531063107223622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 1098975073886928944) (lf 2056427) (lf 2056427))) (node (node (lf 96766553849992) (lf 138549404860512) (lf 96766553849992) (lf 96766553849992)) (node (lf 94905178124558540946620442) (lf 1144013269855109172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892581) (lf 8560172030501967134728) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 8781713156148537688168) (lf 3195173) (lf 3195173))) (node (node (lf 99517413499013) (lf 963882476215304222) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 1135019264605683788) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257865) (lf 6125057704176870785044) (lf 15638257865) (lf 15638257865)) (lf 3514795)) (node (node (lf 3154485291) (lf 1134999473396285480) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1130531059751780372) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 882795692287361060) (lf 1990771) (lf 1990771)) (lf 13087014942)))) (node (node (node (node (lf 1335429) (lf 92365419511843) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 7896017206044386557996) (lf 130304007577765) (lf 130304007577765)) (node (lf 122059348295822) (lf 137999715794980) (lf 122059348295822) (lf 122059348295822)) (node (lf 16443547829) (lf 1153040262869221412) (lf 16443547829) (lf 16443547829))) (node (node (lf 909820592747806859) (lf 117658683621440) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7852171285) (lf 9371864819434403758126) (lf 7852171285) (lf 7852171285)) (node (lf 1827037) (lf 1130534363923857512) (lf 1827037) (lf 1827037)) (node (lf 141304358756543) (lf 9002902928456405270596) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 118209782145171) (lf 94562295316510) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548469) (lf 100062001266742) (lf 1548469) (lf 1548469)) (node (lf 7047258149) (lf 6051198665889813790732) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 127005875364007) (lf 774711501327269928) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 891787497707888648) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389500973) (lf 738672807629848598) (lf 8389500973) (lf 8389500973)) (lf 3211639))) (node (node (node (lf 1409392645) (lf 107213927219244) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 94564442964012) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 1130511270421233712) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 7305793449980110340134) (lf 16577781943) (lf 16577781943))) (node (node (lf 13758734477) (lf 963880284506996808) (lf 13758734477) (lf 13758734477)) (node (lf 100617327796375) (lf 9297978767246163886132) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369941) (lf 140754334679156) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 1153055658179723332) (lf 3416479) (lf 3416479))) (node (node (lf 1220749) (lf 819754091852234782) (lf 1220749) (lf 1220749)) (node (lf 17114325175) (lf 963882476215304256) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 7969885229540465754124) (lf 15369543845) (lf 15369543845)) (lf 3293511)) (node (node (lf 7046766631) (lf 9371756729744811786280) (lf 7046766631) (lf 7046766631)) (node (lf 119310502125765) (lf 1130511268005314572) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135037413527748780) (lf 1062931982679932950) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3408255))) (node (node (node (lf 1105927) (lf 1144021519413788718) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 9372080991117006307372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 1130522266879852612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248887001) (lf 8560172052492199690288) (lf 17248887001) (lf 17248887001))) (node (node (lf 11745222795) (lf 117660831105108) (lf 11745222795) (lf 11745222795)) (node (lf 532533) (lf 7896125296833490157620) (lf 532533) (lf 532533)) (node (lf 12986944728738600517712) (lf 7305658325498614562824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 1062977062656868432) (lf 3244303) (lf 3244303))) (node (node (lf 1400995) (lf 1144014369366392862) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 9298077857433082495048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 1153011674090078222) (lf 15638257831) (lf 15638257831)) (lf 3539287)) (node (node (lf 128104984289447) (lf 900812290088566824) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679563) (lf 1130533258372415502) (lf 1679563) (lf 1679563)) (node (lf 7449944145) (lf 1153012775078117412) (lf 7449944145) (lf 7449944145)) (lf 10939269150))) (node (node (node (lf 11208351879) (lf 900819991971561526) (lf 11208351879) (lf 11208351879)) (node (lf 97318457409704) (lf 9371765740242601426990) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510288983) (lf 1130538759688732742) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675216444) (lf 8707836077074692112432) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013707411) (lf 139651063988320) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 100061195796534) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 7969885227341442498568) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 9076897092324469669996) (lf 3162407) (lf 3162407))) (node (node (lf 8412490009117514285188) (lf 117653516222494) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052551) (lf 1144031961552699476) (lf 14430052551) (lf 14430052551)) (node (lf 15638012073) (lf 7969732111551181389844) (lf 15638012073) (lf 15638012073)) (lf 3260771)) (node (node (lf 11745452171) (lf 9371909852132142661672) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 1130538756333289492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577880275) (lf 1153029267752779812) (lf 16577880275) (lf 16577880275)) (lf 139651063988254)))) (node (node (node (node (lf 1597575) (lf 1134999476013858856) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 819749694476828716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978770662473870) (lf 140754334023716) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826975260727) (lf 9076843009546522525732) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1207006482449645572) (lf 6442999872) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134702322458773) (lf 963865984212058158) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 1130534364192292972) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 1044942872669454404) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 117659959222418) (lf 94564442800158) (lf 117659959222418) (lf 117659959222418)) (node (lf 2072765) (lf 9298122883533751631926) (lf 2072765) (lf 2072765)) (node (lf 7852564549) (lf 6125057699778824273932) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 8486322024707362447522) (lf 6715398561528040243240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 1130522262853320712) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 6494001593950499291158) (lf 139104127639757) (lf 139104127639757)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 878301994572759086) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 918828887621337132) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 1130531061630828592) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310192311) (lf 7969885243834116915238) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1171471) (lf 112155823800387) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161190) (lf 98961684168756) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2072797) (lf 6493920521460625080328) (lf 2072797) (lf 2072797)) (node (lf 3383707) (lf 1107994367903793222) (lf 3383707) (lf 3383707))) (node (node (lf 14832279693) (lf 98961684070430) (lf 14832279693) (lf 14832279693)) (node (lf 565315) (lf 117653516222528) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1153051256375050252) (lf 7986815079) (lf 7986815079)) (lf 3391821)) (node (node (lf 2751766537) (lf 819747496795750440) (lf 2751766537) (lf 2751766537)) (node (lf 119310502125705) (lf 1130533258238197772) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523735087) (lf 8707908120375079010326) (lf 8523735087) (lf 8523735087)) (lf 92369915805726))) (node (node (node (lf 4764803079) (lf 107214463828020) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622125) (lf 7527082325669036064814) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211661586583) (lf 1130537660042870852) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999036632) (lf 8560181059691454447664) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 11879440525) (lf 138551552344148) (lf 11879440525) (lf 11879440525)) (node (lf 499755) (lf 963869282075836468) (lf 499755) (lf 499755)) (node (lf 1585320401323098192) (lf 792708306576998408) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424537) (lf 1108015258624950352) (lf 3424537) (lf 3424537))) (node (node (lf 24741763391493) (lf 117653516058654) (lf 24741763391493) (lf 24741763391493)) (node (lf 112713432342661) (lf 1135017065582428232) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 7969885230639977381902) (lf 16577781959) (lf 16577781959)) (lf 3490139)) (node (node (lf 128104447385737) (lf 9371846801737359360040) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663115) (lf 1130485979774369812) (lf 1663115) (lf 1663115)) (node (lf 7315726385) (lf 7969786163542802956324) (lf 7315726385) (lf 7315726385)) (lf 112155286855710))) (node (node (node (lf 1122313) (lf 100062001020963) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 963865983540789294) (lf 12282405043) (lf 12282405043)) (node (lf 5973385289) (lf 138004547862608) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131228) (lf 8707908134668730171440) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1220629) (lf 783718697226534942) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 1144014369366474806) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 1044909887320621064) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 30239724216359) (lf 117654187327518) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503909063) (lf 1144031961552781398) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 7969786154746709934100) (lf 15906726091) (lf 15906726091)) (lf 3309929)) (node (node (lf 24741897609229) (lf 6641611587432091074604) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 882787994900324374) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415221) (lf 8707755005684329529380) (lf 68727329415221) (lf 68727329415221)) (lf 810740302842593320))))) (node (node (node (node (node (lf 548869) (lf 900827139132686376) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 783720899605282860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 1130531059885998102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724904574675183108148) (lf 1062939679261327396) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11342520453) (lf 1144021519950659638) (lf 11342520453) (lf 11342520453)) (node (lf 16308920467) (lf 900815588623450158) (lf 16308920467) (lf 16308920467)) (node (lf 761939) (lf 1130531064315183192) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 9076861030542101807152) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 963862685005709342) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 9371846809433940754486) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819)) (lf 3457325)) (node (node (lf 88859811120685952352403462) (lf 1144052852273938462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 1130481580922486792) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 9003074038853966594068) (lf 1941613) (lf 1941613)) (lf 3457393))) (node (node (node (lf 1597587) (lf 900814494413422636) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 819749696624312364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513262256791060552) (lf 1130522264866586662) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114783987) (lf 7231916401692590342182) (lf 17114783987) (lf 17114783987))) (node (node (lf 11610988683) (lf 139648916504640) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 9372080992216517935150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056395) (lf 140753326931995) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 9002983993249698086980) (lf 3187075) (lf 3187075))) (node (node (lf 188425) (lf 95661806960670) (lf 188425) (lf 188425)) (node (lf 8523358271) (lf 918844280247222336) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 7969732107153134878732) (lf 15638241477) (lf 15638241477)) (lf 3227973)) (node (node (lf 2751782949) (lf 9297942731852075089960) (lf 2751782949) (lf 2751782949)) (node (lf 57730333810761) (lf 1130538755527983112) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307497500845) (lf 8560081966206000955414) (lf 130307497500845) (lf 130307497500845)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 918829992434565166) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 1135001672419541036) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 140754334122032) (lf 1761367) (lf 1761367)) (node (lf 16577896665) (lf 1153040263003439142) (lf 16577896665) (lf 16577896665))) (node (node (lf 1215997189164187654) (lf 112156629106755) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362526773) (lf 7527172400960118521908) (lf 4362526773) (lf 4362526773)) (node (lf 8523604055) (lf 8707538817509052563464) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 9076861042636729712710) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399822) (lf 100059853537310) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 1135024762163740736) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 6493992582353198022670) (lf 7449927719) (lf 7449927719)) (lf 3391829)) (node (node (lf 57727649128457) (lf 918826688061112360) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906121) (lf 1130493675953225742) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773452463) (lf 1153052356557783062) (lf 140203773452463) (lf 140203773452463)) (lf 107214061027358))) (node (node (node (lf 4764917767) (lf 107214464090164) (lf 4764917767) (lf 4764917767)) (node (lf 3288703017) (lf 9371756733043346669614) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002144061571222) (lf 138001997496390) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 1044931877553176624) (lf 2072827) (lf 2072827))) (node (node (lf 11879424137) (lf 1135024762163740739) (lf 11879424137) (lf 11879424137)) (node (lf 516123) (lf 9298122882434240004148) (lf 516123) (lf 516123)) (node (lf 843811) (lf 7305793433487435923464) (lf 843811) (lf 843811)) (node (lf 3490079) (lf 1153051261475323992) (lf 3490079) (lf 3490079))) (node (node (lf 125905692598437) (lf 963880277192015902) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 1144026463994544204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274569) (lf 9076861011850404134926) (lf 7047274569) (lf 7047274569)) (lf 3440993)) (node (node (lf 1044931881915957384) (lf 9371864816135868874792) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388872717) (lf 1130512368053829652) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657385143260282928) (lf 9076590807967389319204) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 117660831105054)))) (node (node (node (node (lf 1106053) (lf 107213658685480) (lf 1106053) (lf 1106053)) (node (lf 130304007577771) (lf 810742495222071340) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040648847) (lf 1130538756467507222) (lf 16040648847) (lf 16040648847)) (node (lf 139104664576181) (lf 140748494864420) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1006739467) (lf 5637693504) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 7896125293534955274286) (lf 64324987412517) (lf 64324987412517)) (node (lf 778315) (lf 1130538760896692312) (lf 778315) (lf 778315)) (node (lf 115457101795695841518534718) (lf 891820483728162884) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5838921751) (lf 783720896249823262) (lf 5838921751) (lf 5838921751)) (node (lf 8389107765) (lf 9298077847537477845046) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 1153051256106614792) (lf 7315726437) (lf 7315726437)) (lf 3359035)) (node (node (lf 127005875314855) (lf 7527046293573482151976) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852103) (lf 1130500272620437512) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792478765) (lf 6493992586751244533782) (lf 68726792478765) (lf 68726792478765)) (lf 3277173))) (node (node (node (lf 1409359877) (lf 963864884029186092) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 918828887084367916) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 1130537658029604902) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 8707655927592038826022) (lf 17114783959) (lf 17114783959))) (node (node (lf 13758472325) (lf 109956800512067) (lf 13758472325) (lf 13758472325)) (node (lf 7986405415) (lf 819754093865517108) (lf 7986405415) (lf 7986405415)) (node (lf 6510321741) (lf 1130538762373087342) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 9076861041537218084932) (lf 3293443) (lf 3293443))) (node (node (lf 729097) (lf 95663954444318) (lf 729097) (lf 729097)) (node (lf 8523341871) (lf 1135017065582231616) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 1153018271025725452) (lf 15906676901) (lf 15906676901)) (lf 3211591)) (node (node (lf 26940786663433) (lf 810740297540993064) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877828) (lf 1130485979237498892) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1067481769849749676) (lf 1153018271696814102) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539325))) (node (node (node (lf 11074183301) (lf 95663954616366) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 9371909854331165917228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65427317907527) (lf 107757508788251) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248985321) (lf 7305793455477668479024) (lf 17248985321) (lf 17248985321))) (node (node (lf 11745222791) (lf 1144026463994478659) (lf 11745222791) (lf 11745222791)) (node (lf 532535) (lf 9298059832039456702516) (lf 532535) (lf 532535)) (node (lf 17114587351) (lf 8560027915313891016712) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 1098997064119550032) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 963870381587218462) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 1144052852273938496) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 8560027918612425900046) (lf 16040927463) (lf 16040927463)) (lf 3359063)) (node (node (lf 92919941079177) (lf 1134999473396121640) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296258696) (lf 137998239399950) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976937) (lf 747687703466000420) (lf 7449976937) (lf 7449976937)) (lf 100060054863902))) (node (node (node (lf 11208302727) (lf 100059853537315) (lf 11208302727) (lf 11208302727)) (node (lf 11879702701) (lf 7896026214343152943150) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 1130533262130511942) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 1107982273275887664) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 138546787385411) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 9372080995515052818484) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 8707745983091911983112) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 9076861061328427384936) (lf 3227941) (lf 3227941))) (node (node (lf 125906229502117) (lf 112156629106718) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 1144026463994642508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257833) (lf 6493992585651732906004) (lf 15638257833) (lf 15638257833)) (lf 3539297)) (node (node (lf 11745468587) (lf 1144006672785244200) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1130533258775068692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986913395) (lf 7969876235535350530084) (lf 7986913395) (lf 7986913395)) (lf 138546787147806)))) (node (node (node (node (lf 1597573) (lf 92369916264488) (lf 1597573) (lf 1597573)) (node (lf 130304812916909) (lf 810742497369554988) (lf 130304812916909) (lf 130304812916909)) (node (lf 130855441318030) (lf 1044925280483049499) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104664461493) (lf 8707908128071660404772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155085) (lf 117653516083264) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 963865983540953134) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 1130537662458789992) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106334) (lf 9076689904751377694788) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145159) (lf 918828887084204062) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091061) (lf 1135007169977679926) (lf 16980091061) (lf 16980091061)) (node (lf 7852630117) (lf 6051207673089068548108) (lf 7852630117) (lf 7852630117)) (lf 3375425)) (node (node (lf 127005338427527) (lf 9297933724652820332584) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964745) (lf 1130512367248523272) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 7969732112650693017622) (lf 7315497005) (lf 7315497005)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1135001675037114412) (lf 2483134469) (lf 2483134469)) (node (lf 34637770711055) (lf 1135001672419377196) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327403610181) (lf 1130512369932877872) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577650871) (lf 882796791798988838) (lf 16577650871) (lf 16577650871))) (node (node (lf 11610988677) (lf 109957605818435) (lf 11610988677) (lf 11610988677)) (node (lf 105015642742935) (lf 9371765743541136310324) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369933) (lf 140754334695542) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 972886377069412422) (lf 3449251) (lf 3449251))) (node (node (lf 1548437) (lf 98960341893150) (lf 1548437) (lf 1548437)) (node (lf 17114325167) (lf 112156629106752) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041038983332) (lf 140746884251660) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342663)) (node (node (lf 57727112241161) (lf 819747495453573160) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1130512367516958732) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 140747555340310) (lf 1957999) (lf 1957999)) (lf 3473791))) (node (node (node (lf 1006706695) (lf 819754099167117364) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 6715425586424339398702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415303) (lf 1130531062973005892) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753999134952) (lf 8707746005082144538672) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 11745222791) (lf 6443139139) (lf 11745222791) (lf 11745222791)) (node (lf 434217) (lf 918833286473154612) (lf 434217) (lf 434217)) (node (lf 1585320401457348696) (lf 8560036922513145774088) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260687) (lf 1071984262045827152) (lf 3260687) (lf 3260687))) (node (node (lf 1466531) (lf 109955995140126) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 9371864833728054919240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 7969741115451901263886) (lf 16577847527) (lf 16577847527)) (lf 3359067)) (node (node (lf 128104447402121) (lf 7896107275837910876200) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 1130534357884059662) (lf 15772262603) (lf 15772262603)) (node (lf 7449944113) (lf 7231916400593078714404) (lf 7449944113) (lf 7449944113)) (lf 4496818206))) (node (node (node (lf 11208417415) (lf 900827140072210486) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 900815587818078254) (lf 1466419) (lf 1466419)) (node (lf 5973401673) (lf 140754334302278) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050138345532) (lf 8781623053369664536624) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14161191059) (lf 1144052852273938499) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 963870381587300406) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 8560181037701221892104) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 1153055660864077932) (lf 3211559) (lf 3211559))) (node (node (lf 8412526037914533249156) (lf 6443139102) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 138546787385428) (lf 15503794375) (lf 15503794375)) (node (lf 1049465172316979368) (lf 8560027921910960783380) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342691)) (node (node (lf 15772016811) (lf 1134999473396383784) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 140754333892628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224480056519836713138) (lf 891802891542118436) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 774711497837576227)))) (node (node (node (node (lf 1204363) (lf 1144006675268616232) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 7379517379178834346028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 1130500274633703462) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975031351) (lf 1153049058962374692) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9887797121270128132100) (lf 13087014976) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 846776247694688404) (lf 9298122879135705120814) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827019) (lf 1130537662727225452) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 1098986069003206724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 963870385950048390) (lf 1135001672419213342) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 9371909859828724056118) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 6493992581253686394892) (lf 7852564517) (lf 7852564517)) (lf 3522881)) (node (node (lf 8486285992611741450374) (lf 7379481348182792060968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 1130531058946473992) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 7305658333195195957270) (lf 139104127639725) (lf 139104127639725)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 95661806960675) (lf 4630814725) (lf 4630814725)) (node (lf 97318524477583) (lf 7896125292435443646508) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762089264516544363790356) (lf 1130533260654116912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805189939383) (lf 972868784883367974) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 25840603750411) (lf 112163272949836) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107989974220161174) (lf 963869282075672628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 1153002877594271752) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 140750776565830) (lf 3178761) (lf 3178761))) (node (node (lf 120958896734348) (lf 963869282075574302) (lf 120958896734348) (lf 120958896734348)) (node (lf 581699) (lf 6443139136) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 6051198666989325418510) (lf 7047274567) (lf 7047274567)) (lf 3457357)) (node (node (lf 7046766629) (lf 7896026211044618059816) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147913) (lf 1130534357749841932) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718443) (lf 1153049058022850582) (lf 17114718443) (lf 17114718443)) (lf 107213658325022))) (node (node (node (lf 1543626759) (lf 900818892459933748) (lf 1543626759) (lf 1543626759)) (node (lf 3288719405) (lf 810743596075876398) (lf 3288719405) (lf 3288719405)) (node (lf 122609976533143) (lf 1130538759554515012) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753864818904) (lf 8707755012281399296048) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1171593) (lf 139646433132611) (lf 1171593) (lf 1171593)) (node (lf 499739) (lf 98962489638964) (lf 499739) (lf 499739)) (node (lf 843877) (lf 7969786148149640167432) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 140753326932048) (lf 3359007) (lf 3359007))) (node (node (lf 88255274378863047984037892) (lf 6442975262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878649893058) (lf 1144024264971386952) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781927) (lf 140747018469390) (lf 16577781927) (lf 16577781927)) (lf 3539291)) (node (node (lf 128104984289417) (lf 918826688598081576) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 7315529777) (lf 8560081973902582349860) (lf 7315529777) (lf 7315529777)) (lf 112163272884254))) (node (node (node (lf 4899282953) (lf 100062001127478) (lf 4899282953) (lf 4899282953)) (node (lf 12148170899) (lf 95663954591790) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 138004682096720) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345131196) (lf 8781695110963702595632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5704687637) (lf 819747494782369822) (lf 5704687637) (lf 5704687637)) (node (lf 2056371) (lf 7527172402059630149686) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1062924286098538504) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 88858040197222780681601030) (lf 1135024762163740702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430036103) (lf 9372081014206750490710) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 8707655917696434176020) (lf 15906726059) (lf 15906726059)) (lf 3342697)) (node (node (lf 26941055082509) (lf 6715398563727063498796) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464516) (lf 1130511268676403222) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727329300565) (lf 9002902910864219226148) (lf 68727329300565) (lf 68727329300565)) (lf 819747502097350696))))) (node (node (node (node (node (lf 548871) (lf 918826688060915747) (lf 548871) (lf 548871)) (node (lf 90673421184014633310388236) (lf 9297942734051098345516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970472097415308) (lf 1130533258909286422) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13724936101521842143284) (lf 1071946878650286116) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 13490004101) (lf 109955995140131) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 900815589428756526) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 1130533263338471512) (lf 761931) (lf 761931)) (node (lf 14093884496544902529118) (lf 1153051258790969392) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2080563219) (lf 92365419511838) (lf 2080563219) (lf 2080563219)) (node (lf 4362575917) (lf 918834385179476022) (lf 4362575917) (lf 4362575917)) (node (lf 1597603) (lf 1153049057083326472) (lf 1597603) (lf 1597603)) (lf 3359023)) (node (node (lf 100617059377319) (lf 6641602578033813061672) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964805) (lf 1130484879457419272) (lf 48933166964805) (lf 48933166964805)) (node (lf 8389501035) (lf 9076861015148939018260) (lf 8389501035) (lf 8389501035)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 918828892922937388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9297978762848117375020) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130531060959739942) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 7305703377987562766374) (lf 16577880279) (lf 16577880279))) (node (node (lf 13758472331) (lf 139646432993344) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675319459988) (lf 819754092523339828) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1126021967398977738) (lf 140753327054956) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3195139) (lf 9076770969544670511172) (lf 3195139) (lf 3195139))) (node (node (lf 729111) (lf 918829986595848222) (lf 729111) (lf 729111)) (node (lf 4228309023) (lf 109956800512064) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 8560027917512914272268) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 22542605918217) (lf 9371729708147047514152) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 140754333794312) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127393965) (lf 8707655918795945803798) (lf 139104127393965) (lf 139104127393965)) (lf 3441021))) (node (node (node (lf 10000375941) (lf 918841538044854318) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746023) (lf 1144008871808499756) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254343) (lf 891820483057057819) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249001705) (lf 1153049059096592422) (lf 17249001705) (lf 17249001705))) (node (node (lf 1215997190170861574) (lf 112163273048140) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3691421737) (lf 900818887158333492) (lf 3691421737) (lf 3691421737)) (node (lf 6376054815) (lf 6125057697579801018376) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 1153051260267364422) (lf 3178765) (lf 3178765))) (node (node (lf 303139) (lf 900819985864507422) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1144031961552699456) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 7305649321597894688782) (lf 7986798663) (lf 7986798663)) (lf 3424597)) (node (node (lf 7046766601) (lf 92364614402088) (lf 7046766601) (lf 7046766601)) (node (lf 1044953874296258756) (lf 1130494775464869902) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911023) (lf 6494001601647080685604) (lf 16040911023) (lf 16040911023)) (lf 98960543219742))) (node (node (node (lf 4765048839) (lf 1135006073083625524) (lf 4765048839) (lf 4765048839)) (node (lf 4362477613) (lf 819750793988456494) (lf 4362477613) (lf 4362477613)) (node (lf 9076770979996205891734) (lf 972886377069330459) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 1062946276331094064) (lf 2089211) (lf 2089211))) (node (node (lf 1450125) (lf 1135024766928781398) (lf 1450125) (lf 1450125)) (node (lf 1007679) (lf 9371909858729212428340) (lf 1007679) (lf 1007679)) (node (lf 942147) (lf 882780299124572168) (lf 942147) (lf 942147)) (node (lf 3522847) (lf 1153052360986968152) (lf 3522847) (lf 3522847))) (node (node (lf 125906229469349) (lf 109957605818398) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 9298122895628379537484) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 1153051256509267982) (lf 7047028777) (lf 7047028777)) (lf 3473761)) (node (node (lf 1044931881915941000) (lf 963862685006069800) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928820162573) (lf 137998642053140) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657385142991847472) (lf 1153018272636338212) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 10939531294)))) (node (node (node (node (lf 1138821) (lf 963862690173468712) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 7379508371979579588652) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845455) (lf 140754333909014) (lf 16040845455) (lf 16040845455)) (node (lf 16980549861) (lf 8560262117887677497380) (lf 16980549861) (lf 16980549861))) (node (node (lf 9597722763) (lf 13086916672) (lf 9597722763) (lf 9597722763)) (node (lf 3557072917) (lf 918829987938271278) (lf 3557072917) (lf 3557072917)) (node (lf 680011) (lf 140754334449752) (lf 680011) (lf 680011)) (node (lf 141304358953199) (lf 7969885260326791331908) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47832447049751) (lf 810742494416699422) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 9371864823832450269238) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1153052355618258952) (lf 7852597349) (lf 7852597349)) (lf 3391803)) (node (node (lf 127004935774343) (lf 774711500521963560) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874311) (lf 882780298318929928) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 7231862349700968775702) (lf 7315693613) (lf 7315693613)) (lf 3309941))) (node (node (node (lf 2483101701) (lf 94568939520044) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994319) (lf 94563637657644) (lf 34637904994319) (lf 34637904994319)) (node (lf 16309182611) (lf 1130538757541249062) (lf 16309182611) (lf 16309182611)) (node (lf 17114783927) (lf 9076590809066900946982) (lf 17114783927) (lf 17114783927))) (node (node (lf 1417357) (lf 109964249694280) (lf 1417357) (lf 1417357)) (node (lf 7986405399) (lf 7896026217641687826484) (lf 7986405399) (lf 7986405399)) (node (lf 8389402717) (lf 140754334629998) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 1153051260133146692) (lf 3318163) (lf 3318163))) (node (node (lf 1261056275651919880) (lf 1135002771930857502) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523341855) (lf 1144024264971190336) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 7969876222341210996748) (lf 16443547845) (lf 16443547845)) (lf 3227975)) (node (node (lf 57727649128487) (lf 810740298346299432) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135164195684672269221896) (lf 1130494775330652172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1135037413930401964) (lf 1153029266813255702) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 107214061436974) (lf 13221666949) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 1135001672419639340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426780905495) (lf 138001863278660) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985305) (lf 882802289357127728) (lf 17248985305) (lf 17248985305))) (node (node (lf 1171591) (lf 1144026468625399884) (lf 1171591) (lf 1171591)) (node (lf 450601) (lf 9371846808334429126708) (lf 450601) (lf 450601)) (node (lf 2089183) (lf 1153011673687425032) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 1108004263508508752) (lf 3162383) (lf 3162383))) (node (node (lf 1351843) (lf 100062001020958) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 918844280784126024) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 8781388847497343172622) (lf 16577798375) (lf 16577798375)) (lf 3424599)) (node (node (lf 128104447402149) (lf 1144006672785080360) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 1130522263255973902) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976913) (lf 7969741127546529169444) (lf 7449976913) (lf 7449976913)) (lf 107214597963806))) (node (node (node (lf 13355786375) (lf 100066497396790) (lf 13355786375) (lf 13355786375)) (node (lf 11879702697) (lf 819750796135940142) (lf 11879702697) (lf 11879702697)) (node (lf 53332287348821) (lf 1130534361642156102) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347548) (lf 140749300170800) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1543675923) (lf 138551552344160) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 900819985864589366) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 1153029265873731592) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 1153051262549065832) (lf 3260709) (lf 3260709))) (node (node (lf 125906229436549) (lf 1135019264605519902) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 117654187327572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 7305649324896429572116) (lf 15638241481) (lf 15638241481)) (lf 3162467)) (node (node (lf 11611234443) (lf 963862685677174824) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 1130534358286712852) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577896691) (lf 8560172045895129923620) (lf 16577896691) (lf 16577896691)) (lf 138551552344094)))) (node (node (node (node (lf 1204359) (lf 92365419733032) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 9297969755648862617644) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783528078) (lf 1044925281758674980) (lf 130856783528078) (lf 130856783528078)) (node (lf 1135041812513980596) (lf 8781695104366632828964) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 42334217674757) (lf 117660831105088) (lf 42334217674757) (lf 42334217674757)) (node (lf 134702322573477) (lf 95663954755630) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 1130538761970434152) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106302) (lf 1153030369411907652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100065692762246) (lf 94563637493790) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548461) (lf 1144014369366638646) (lf 1548461) (lf 1548461)) (node (lf 7315693637) (lf 7969669056758351577100) (lf 7315693637) (lf 7315693637)) (lf 3408193)) (node (node (lf 127005875298439) (lf 9371720700947792756776) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259986953) (lf 137997836746760) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429645) (lf 8560027923010472411158) (lf 68726792429645) (lf 68726792429645)) (lf 3277175))) (node (node (node (lf 4630618117) (lf 1144008871808360492) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 1144008871808335916) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 138000521101360) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310421687) (lf 7969876236634862157862) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 13758472325) (lf 1135017070347386952) (lf 13758472325) (lf 13758472325)) (node (lf 135801968320663) (lf 900818886352961588) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 8707493781512778776584) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 1044943972181082182) (lf 3482023) (lf 3482023))) (node (node (lf 1810581) (lf 900818886352863262) (lf 1810581) (lf 1810581)) (node (lf 139650796011694) (lf 1135019264605519936) (lf 139650796011694) (lf 139650796011694)) (node (lf 1892455) (lf 9003074034455920082956) (lf 1892455) (lf 1892455)) (lf 3457353)) (node (node (lf 3288670245) (lf 7379517376979811090472) (lf 3288670245) (lf 3288670245)) (node (lf 110514274869385) (lf 137998105182220) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960495) (lf 8707836062781040951318) (lf 7449960495) (lf 7449960495)) (lf 3506559))) (node (node (node (lf 1543577607) (lf 98960341893155) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 810743594733699118) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1130533261996294212) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753999134936) (lf 1153029268558086192) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 9597722761) (lf 13087014996) (lf 9597722761) (lf 9597722761)) (node (lf 532521) (lf 9298077846437966217268) (lf 532521) (lf 532521)) (node (lf 1585320401457348688) (lf 1153012773199069192) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326231) (lf 140753058463824) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 112155286831134) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 963880277863219272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 7969786151448175050766) (lf 16040911047) (lf 16040911047)) (lf 3391835)) (node (node (lf 97318121808009) (lf 900812290893873192) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980235) (lf 1130538755930636302) (lf 13758980235) (lf 13758980235)) (node (lf 7449747505) (lf 7305703376888051138596) (lf 7449747505) (lf 7449747505)) (lf 13086752798))) (node (node (node (lf 13355901063) (lf 918841538581725238) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 918829986595995694) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 138003205521488) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719085) (lf 9076770958549554233392) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161207443) (lf 1144052856904466556) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 100062001102902) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 1153030365385375752) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 1153056760375722092) (lf 3227943) (lf 3227943))) (node (node (lf 8412526040113556504708) (lf 138546787287070) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512007) (lf 139646433230932) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 9076536755975767752724) (lf 7449976939) (lf 7449976939)) (lf 3178857)) (node (node (lf 8633859947400709554314) (lf 1144006672785342504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 1130494776001740822) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 7969885242734605287460) (lf 2007157) (lf 2007157)) (lf 774711505823563816)))) (node (node (node (node (lf 1335435) (lf 1144021519011135528) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 7527091331768779194412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448841) (lf 1130511269750145062) (lf 5436448841) (lf 5436448841)) (node (lf 13798732086116386390102) (lf 9076861023945032040484) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1155211) (lf 138549404860480) (lf 1155211) (lf 1155211)) (node (lf 1098981675319574692) (lf 9371909855430677545006) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 1108015258624950299) (lf 2056415) (lf 2056415)) (node (lf 17249067261) (lf 1107993268392165444) (lf 17249067261) (lf 17249067261))) (node (node (lf 117659959222406) (lf 1144008871808172062) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362592311) (lf 1135007169977778230) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 7231862344203410636812) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 8486322021408760414342) (lf 7527055300772736909352) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745221) (lf 1130533257969762312) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307900154029) (lf 1153012774138593302) (lf 130307900154029) (lf 130307900154029)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 95668450885678) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221927) (lf 918828888426643500) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974726248130400632852) (lf 1130534360165761072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372058511608756486326) (lf 1107976775717748774) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 25840603750407) (lf 963882476215304259) (lf 25840603750407) (lf 25840603750407)) (node (lf 1107986125593821334) (lf 98962489475124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338135) (lf 6124994647185017716744) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 8560262136579375169606) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850382935736334) (lf 98962489376798) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 614467) (lf 138546787287104) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 6051207674188580175886) (lf 7047274535) (lf 7047274535)) (lf 3490125)) (node (node (lf 57727112224777) (lf 819747497601056808) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 1130537656284774412) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203773485231) (lf 9003074039953478221846) (lf 140203773485231) (lf 140203773485231)) (lf 94568939094046))) (node (node (node (lf 2617368583) (lf 963869282075574307) (lf 2617368583) (lf 2617368583)) (node (lf 3288719401) (lf 7896017207143898185774) (lf 3288719401) (lf 3288719401)) (node (lf 135804116066455) (lf 140750642249755) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 9076689893756261417008) (lf 2056315) (lf 2056315))) (node (node (lf 11879440521) (lf 139651063988308) (lf 11879440521) (lf 11879440521)) (node (lf 1007677) (lf 1135006070466052148) (lf 1007677) (lf 1007677)) (node (lf 942181) (lf 8707655911099364409352) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 140753863868496) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414891845003001860) (lf 138546787123230) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 963882476215369804) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15503777959) (lf 8781623034677966864398) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 792726454291169416) (lf 7896125290236420390952) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928551710789) (lf 1130500273425743892) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047094321) (lf 8707655926492527198244) (lf 7047094321) (lf 7047094321)) (lf 5637693470))) (node (node (node (lf 9740205152082650513412) (lf 107214598307894) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 1135002771931004974) (lf 16308936883) (lf 16308936883)) (node (lf 14564384969) (lf 138005084799056) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 1153049059767681072) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12147925139) (lf 92363272028190) (lf 12147925139) (lf 12147925139)) (node (lf 2056363) (lf 7896107283534492270646) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 140746615816200) (lf 1925315) (lf 1925315)) (lf 3457321)) (node (node (lf 88859811120685952419553314) (lf 1144031961552699422) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127008023044231) (lf 1144052852273938528) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 1153018271562596372) (lf 16040943819) (lf 16040943819)) (lf 3285391)) (node (node (lf 59926672416805) (lf 783720897457799212) (lf 59926672416805) (lf 59926672416805)) (node (lf 990904631520952460) (lf 1130512368188047382) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727329169461) (lf 1153030367264423972) (lf 68727329169461) (lf 68727329169461)) (lf 92369916002344))))) (node (node (node (node (node (lf 548883) (lf 918826693899681832) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651596) (lf 9371729710346070769708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040681671) (lf 1130534358420930582) (lf 16040681671) (lf 16040681671)) (node (lf 16980549875) (lf 1098968476817162276) (lf 16980549875) (lf 16980549875))) (node (node (lf 13490266249) (lf 109962102112320) (lf 13490266249) (lf 13490266249)) (node (lf 3557187621) (lf 9298059828740921819182) (lf 3557187621) (lf 3557187621)) (node (lf 761883) (lf 1130534362850115672) (lf 761883) (lf 761883)) (node (lf 14093884496544902398014) (lf 1153052358302613552) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3691241495) (lf 1134999473395925022) (lf 3691241495) (lf 3691241495)) (node (lf 8389140541) (lf 7896125297933001785398) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 9003074032256896827400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457327)) (node (node (lf 96218610196615) (lf 774711499179786280) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259987013) (lf 1130485978969063432) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 1153051256911921172) (lf 7315742797) (lf 7315742797)) (lf 3178869))) (node (node (node (lf 1089541) (lf 918841537910636588) (lf 1089541) (lf 1089541)) (node (lf 26941189349391) (lf 9371765739143089799212) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839167571) (lf 1130533259983028262) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 7969786164642314584102) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155205) (lf 139651063988288) (lf 1155205) (lf 1155205)) (node (lf 1499191) (lf 7379517383576880857140) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 140754334613612) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 1153040265016705092) (lf 3219847) (lf 3219847))) (node (node (lf 172041) (lf 95663149137950) (lf 172041) (lf 172041)) (node (lf 8523341879) (lf 963880277192015936) (lf 8523341879) (lf 8523341879)) (node (lf 16443613413) (lf 1153011673955860492) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 57727112241189) (lf 7379508369780556333096) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 1130481581190922252) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598604) (lf 9002803823975835500566) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473789))) (node (node (node (lf 11074117765) (lf 107214061338670) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 963864884700430380) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 891820486613844036) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249001689) (lf 9076861025044543668262) (lf 17249001689) (lf 17249001689))) (node (node (lf 11745222795) (lf 1135019267223158860) (lf 11745222795) (lf 11745222795)) (node (lf 450613) (lf 7896107282434980642868) (lf 450613) (lf 450613)) (node (lf 8523603999) (lf 6493992579054663139336) (lf 8523603999) (lf 8523603999)) (node (lf 3195149) (lf 1153055658313941062) (lf 3195149) (lf 3195149))) (node (node (lf 319523) (lf 918834384642424862) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 138546787385408) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 738668409583337486) (lf 7986798631) (lf 7986798631)) (lf 3473749)) (node (node (lf 89464347790445215167578120) (lf 963862685005905960) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 972888033719779464) (lf 1130511268139532302) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114718383) (lf 7231871364596804927524) (lf 17114718383) (lf 17114718383)) (lf 107214463729694))) (node (node (node (lf 9597689991) (lf 1135006070465912884) (lf 9597689991) (lf 9597689991)) (node (lf 4362477609) (lf 7379517380278345973806) (lf 4362477609) (lf 4362477609)) (node (lf 9076798002144061472918) (lf 1130522267014070342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 1071953475720052784) (lf 2056435) (lf 2056435))) (node (node (lf 1450121) (lf 1144031966183538774) (lf 1450121) (lf 1450121)) (node (lf 417835) (lf 1135006070466150452) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 7969876220142187741192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 1153055659521900632) (lf 3178789) (lf 3178789))) (node (node (lf 125905424130181) (lf 112155823800350) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504451858498) (lf 9371909871923351961676) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282128667113555558440) (lf 1153003977911222292) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490145)) (node (node (lf 1400875) (lf 92365419872296) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 1130522263658627092) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657384043480219696) (lf 7305793448880598712356) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 6442999838)))) (node (node (node (node (lf 1204357) (lf 963877533915988008) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 810742496564248620) (lf 97318390243469) (lf 97318390243469)) (node (lf 130856783528134) (lf 1130512369127571492) (lf 130856783528134) (lf 130856783528134)) (node (lf 16980549813) (lf 9076770951952484466724) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476787339) (lf 117653516058659) (lf 11476787339) (lf 11476787339)) (node (lf 7852171301) (lf 9298077843139431333934) (lf 7852171301) (lf 7852171301)) (node (lf 104576584825608356753915930) (lf 1130533264412213352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358887615) (lf 8560181070686570725444) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 84023517546408279781031942) (lf 819749693805658142) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 963870381587464246) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 1153055654153191432) (lf 7047258181) (lf 7047258181)) (lf 3522875)) (node (node (lf 100617059360903) (lf 7895981175048344272936) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 1130511267736879112) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501005) (lf 7305649325995941199894) (lf 8389501005) (lf 8389501005)) (lf 3162487))) (node (node (node (lf 4630585349) (lf 94564442988588) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 963864884029161516) (lf 61026184060943) (lf 61026184060943)) (node (lf 1089988771729391762) (lf 140754334040102) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 1153018272770555942) (lf 16577781975) (lf 16577781975))) (node (node (lf 1679501) (lf 963880277192015907) (lf 1679501) (lf 1679501)) (node (lf 65424633159703) (lf 819754094670823476) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 1130538762775740532) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 1153052359644790852) (lf 3326211) (lf 3326211))) (node (node (lf 253979) (lf 1144009971319816222) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 112155823800384) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 1153029266142167052) (lf 16443547813) (lf 16443547813)) (lf 3260743)) (node (node (lf 2751782921) (lf 9297969753449839362088) (lf 2751782921) (lf 2751782921)) (node (lf 99135754527527676485877768) (lf 1130500272888872972) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9298226494919463764140) (lf 1153030366324899862) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 1135002771931029550) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 1144008871808598060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103366625961301253300994070) (lf 972885277557686299) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443580633) (lf 7969876242132420296752) (lf 16443580633) (lf 16443580633))) (node (node (lf 1433743) (lf 117653516222531) (lf 1433743) (lf 1433743)) (node (lf 4362510377) (lf 918833285667848244) (lf 4362510377) (lf 4362510377)) (node (lf 12986944728738600517712) (lf 6494001586253917896712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 140751984590928) (lf 3211535) (lf 3211535))) (node (node (lf 1368227) (lf 1135007169977434142) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 918844281589432392) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257863) (lf 9076536752677232869390) (lf 15638257863) (lf 15638257863)) (lf 3490135)) (node (node (lf 97318121824393) (lf 7527172394363048755240) (lf 97318121824393) (lf 97318121824393)) (node (lf 7181279307) (lf 1130531059349127182) (lf 7181279307) (lf 7181279307)) (node (lf 7449976881) (lf 8560036937906308562980) (lf 7449976881) (lf 7449976881)) (lf 4295254046))) (node (node (node (lf 10134610055) (lf 107214598045750) (lf 10134610055) (lf 10134610055)) (node (lf 11879686313) (lf 9297978763947629002798) (lf 11879686313) (lf 11879686313)) (node (lf 5973401685) (lf 1130537660177088582) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050675347516) (lf 8560262124484747264048) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10134659219) (lf 139646433230915) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 918834384642506806) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 891787498379329544) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 9076870070726705397868) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113757855906) (lf 1144026463994478622) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504384708614) (lf 1135024762163740756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241449) (lf 738671708118220820) (lf 15638241449) (lf 15638241449)) (lf 3195235)) (node (node (lf 15772000427) (lf 9298122875837170237480) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1130537656821645332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662515) (lf 9076680879959936892964) (lf 16443662515) (lf 16443662515)) (lf 139646432993310)))) (node (node (node (node (lf 1335431) (lf 107213658783784) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783495310) (lf 1130531060825522212) (lf 130856783495310) (lf 130856783495310)) (node (lf 2023543) (lf 9003056033251550101540) (lf 2023543) (lf 2023543))) (node (node (lf 1206988890263601156) (lf 10939531328) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103915996881045) (lf 1135002771931168814) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 140754334580840) (lf 2056413) (lf 2056413)) (node (lf 9445881521099733975230) (lf 972885277557784644) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117657878806662) (lf 963864884028997662) (lf 117657878806662) (lf 117657878806662)) (node (lf 16980091053) (lf 963870382258569270) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 8707538819708075819020) (lf 7315693605) (lf 7315693605)) (lf 3473729)) (node (node (lf 6715398561535624495238) (lf 6641611585233067819048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852101) (lf 972852292208517128) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792233005) (lf 8781388851895389683734) (lf 68726792233005) (lf 68726792233005)) (lf 3342711))) (node (node (node (lf 2483200005) (lf 878300895061114926) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 900814489917128748) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135043605) (lf 1130522265537675312) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323383) (lf 1153029267886997542) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13758734477) (lf 1144024269602144328) (lf 13758734477) (lf 13758734477)) (node (lf 855784546461073558) (lf 918833285130879028) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810637) (lf 1152998479547695112) (lf 1810637) (lf 1810637)) (node (lf 3547567) (lf 1098987168514834502) (lf 3547567) (lf 3547567))) (node (node (lf 1810573) (lf 918833285130780702) (lf 1810573) (lf 1810573)) (node (lf 1441187619047702576) (lf 1144026463994478656) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 9076861010750892507148) (lf 7449944167) (lf 7449944167)) (lf 3375437)) (node (node (lf 57727649128485) (lf 7527091329569755938856) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906183) (lf 1130531059214909452) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927727) (lf 1153040261929697302) (lf 7449927727) (lf 7449927727)) (lf 3539327))) (node (node (node (lf 2617319431) (lf 98966985769012) (lf 2617319431) (lf 2617319431)) (node (lf 26941189365801) (lf 7379508373079091216430) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804250415255) (lf 1130534361507938372) (lf 135804250415255) (lf 135804250415255)) (node (lf 135256306680024) (lf 7969885249331675054128) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1171597) (lf 138546787287107) (lf 1171597) (lf 1171597)) (node (lf 516157) (lf 9371864822732938641460) (lf 516157) (lf 516157)) (node (lf 1585320401457315920) (lf 7231916385199915925512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375385) (lf 1071986461069115472) (lf 3375385) (lf 3375385))) (node (node (lf 29140078370853) (lf 5637668894) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 9371909869724328706120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1153029266276384782) (lf 16040911015) (lf 16040911015)) (lf 3440987)) (node (node (lf 128104984289445) (lf 9298059825442386935848) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925323) (lf 140754333843470) (lf 1925323) (lf 1925323)) (node (lf 7315726417) (lf 792723699739787300) (lf 7315726417) (lf 7315726417)) (lf 109964249595934))) (node (node (node (lf 13356032135) (lf 963877534855512118) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 95663149285422) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288981) (lf 138004279394384) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653501) (lf 1153040263674527792) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 945853788350218387) (lf 774711497837576222) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056383) (lf 1135007169977516086) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 972852292208951304) (lf 1892547) (lf 1892547)) (lf 3260711)) (node (node (lf 1368103) (lf 139646433132574) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1135024762163822678) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 1153011674492731412) (lf 16040960235) (lf 16040960235)) (lf 3211625)) (node (node (lf 1417261) (lf 9372080988917983051816) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1130500273559961622) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329415253) (lf 8560181053094384680996) (lf 68727329415253) (lf 68727329415253)) (lf 783718705078321192)))) (node (node (node (node (lf 1597579) (lf 783720904101576748) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 819749695819005996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223437) (lf 1130512369261789222) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386390070) (lf 1153051257985663012) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 11610988683) (lf 138546787147840) (lf 11610988683) (lf 11610988683)) (node (lf 1098981675319574676) (lf 1135002771931267118) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728715) (lf 1108015258960576620) (lf 1728715) (lf 1728715)) (node (lf 17249059068) (lf 140750642348100) (lf 17249059068) (lf 17249059068))) (node (node (lf 1543675913) (lf 810743593928343582) (lf 1543675913) (lf 1543675913)) (node (lf 4362592303) (lf 1144014369366736950) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 7305649320498383061004) (lf 15906709733) (lf 15906709733)) (lf 3178821)) (node (node (lf 8486322024707295297670) (lf 7895990182247599030312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 1130534357481406472) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590605) (lf 7305703369191469744150) (lf 139104127590605) (lf 139104127590605)) (lf 3375485))) (node (node (node (lf 10000343173) (lf 107214061174830) (lf 10000343173) (lf 10000343173)) (node (lf 131404458762415) (lf 963864884029325356) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762974726246480931749908) (lf 1130537658700693552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249001717) (lf 140748629082150) (lf 17249001717) (lf 17249001717))) (node (node (lf 9961448981879698046982) (lf 963882483530252364) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1107989974220062870) (lf 1135006070465888308) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523620447) (lf 6493929528659879837704) (lf 8523620447) (lf 8523620447)) (node (lf 3227913) (lf 8707836089169320017990) (lf 3227913) (lf 3227913))) (node (node (lf 10551960965571011592206) (lf 1135006070465789982) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 680003) (lf 139646433132608) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 8707538820807587446798) (lf 7986864231) (lf 7986864231)) (lf 3178833)) (node (node (lf 3288670217) (lf 9297978760649094119464) (lf 3288670217) (lf 3288670217)) (node (lf 119310502109321) (lf 140754333827084) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943791) (lf 9076861016248450646038) (lf 16040943791) (lf 16040943791)) (lf 95668450738206))) (node (node (node (lf 4764852231) (lf 98966986031156) (lf 4764852231) (lf 4764852231)) (node (lf 4362477615) (lf 810743596881182766) (lf 4362477615) (lf 4362477615)) (node (lf 9076798002144061571270) (lf 140750642700356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 1153030368069730352) (lf 1024123) (lf 1024123))) (node (node (lf 1450127) (lf 117654187327555) (lf 1450127) (lf 1450127)) (node (lf 516147) (lf 1144013269855010868) (lf 516147) (lf 516147)) (node (lf 827459) (lf 9002803816279254106120) (lf 827459) (lf 827459)) (node (lf 3440927) (lf 140753998102608) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414894044026257412) (lf 139646432968734) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 112156629172300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1153040261392826382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457)) (node (node (lf 1044931881915957412) (lf 918826689403387944) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 42336231399437) (lf 882786895388696596) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657385143260479568) (lf 8781442902787499622436) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 117658683621406))) (node (node (node (lf 11342520455) (lf 1135007169977540662) (lf 11342520455) (lf 11342520455)) (node (lf 12282388627) (lf 1144009971319963694) (lf 12282388627) (lf 12282388627)) (node (lf 14564376776) (lf 138005219033168) (lf 14564376776) (lf 14564376776)) (node (lf 9445872513899808129212) (lf 8781713125362212110384) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12147925125) (lf 900812289282998302) (lf 12147925125) (lf 12147925125)) (node (lf 1126004373065187498) (lf 900819987475267638) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925283) (lf 8560262102494514708488) (lf 1925283) (lf 1925283)) (lf 3375405)) (node (node (lf 88859811084653856798556166) (lf 138546787385374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 16844980251) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 1153040261795479572) (lf 16040943787) (lf 16040943787)) (lf 3375473)) (node (node (lf 59926672416781) (lf 783720898799976492) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062962225558880396) (lf 137998776270870) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13724936101522781798484) (lf 972867685371740196) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 900812289282998307))))))
set_option maxRecDepth 524288 in
private def p28552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd041b05057a0a63ffa352c1a90d4941567ca9053818641467e2872ca09f127c24d845e8d4b15240328147067608a4045817f0de61bec3ce87110d4a1ccc1b684431f5a045c6b780eb00620022826cdcb01ce036c6eb8d47035208a44da899b1f5e0cbc17c8248a097036c6a3502b8e421e74032902aa0930aa40c0504787f20d8a822cfff1fe23e6a80bc3d108293e6e0a38f9a9f870aac15490171c110ede2a78343076e3f0a821c23b1ead410619d82af1f9e40347f8cff10e61400680086faa07f15047ca503d8c46141a81dc0591ffd40e60938fad1add40be8178e00a06f0ecc2b950358e221e5a819c79d0ede139a392c14f03391ab635687248f0f18843c390318f361e3a817cfdd205b1944705502b8e563e5a803c523200d40a6061808b01ca3482813ce070c96382a812c14700ae3e6e2a38f9aa04715dc2d55021867200bc1aa500980b24024324807d1c121b04155875d0df2403280fc443054e046a803c341200d40762918360a037151c80ccffd1c11405e22e8d90a02340447ee501583e60bfa7c6cf8d0e41404e0178fe0a023153c1a183b706fe403e22a8ff2a00f0134803500d828e15240c0500b8a8a3e22804c027005e37a41a08523200f0ef41b05005845205fa801c7311fe205fa800c7110e663e5a7ffc33b0a8a11141b64ffd8c8a382a7fdc23d1ead3fe62f586209e13002c00c8f089fef3cac3954ff580ea3fce0918d909fe31d7437c4fa59f4a1c7a7f7c4fb0b913f967f2807c9fdb142c2b34feb8ace3fa67ca8fe79efa1dd27f2c02b1ade04c47e84fe3845605fa7f0c3390a3210cc1aa4fdf8d861c443998f949fbb04ac6ff436986760da2233c343076a3e0a232c4650932119a2f6c5ed0a5a141a7edc43506a93f662968f849faf0d047844fd58a7217ac3108443089a11246f98dff068601dc2ae837f07020ec47e983b91bd21de4664875d00aa00bc360807c854b0abc1524fd387020ec42b3850f1bd13f4601680291a413f3e2a2844d06d93f363ae86c09f9701a404442bf8ab201b41bf42bd857a0bcc15f4037828a00da152c14705493f26020806d01113f1e37a8fc58f261b427e1c45506fd3f060058116854b14f4030818085430a9417682a09f7f04bc33084bf065a1a1c77e81409f7b13241b8845e9e5301dc794461d89ce18743b7879d0f213cd61998f349f77285455f830d141528561838303060a285208ec49709220cc434b4119823a005408c4f598c5a3d627dcc32109820fca2d8c3d1082116b62d884eb0b593ede3d387038f0a1c0a7dac53b0acd3ece29881749f6315dc2e44faf865e0ada7d6c0ef022d3eae27484eb0b913c1e11c86611e0d3ea6388877a9f4f14a478f4fa58f361ca47ca415b828a00cc100815a9ccf03bc0804e639cca399c2e58e629f47053c0cfc55b033d1c3e174871d0e1d3e861a0853106c53e7e3ce87889f3b05440f680249f1301647c44f9b855606027ccc0170a0d3e5e2a48f9586760daa11fc23f0d1e17223c5c33b00ca0db2376c6ed0efa1e2a7c9c27905fd3e460a785570a0d3e3e38d86ba9f1b1e7435e4f8b8e361dd239fcf7d0e7d3e2619d836b00fa1ca43cd86ba9f0f10e43d287458f321d127c2c341077e3e0e02183608be3141c33385f109491e860a28f2502bd1ac63d086b10ec2134a7c0c3070cdd3dfe256866c86a70ce41a9436786760d9a7bec79b0e513dee15589b49ef305140ad466f8cbe19ba336c65f0cd93dde19c850f07320d4a375c6c90dd500de1468511006e05727bac50f073a159a1f9c3f309a53dce33284cb0c721a5a7b8c12f064a041c0a04f51863e3d427b7c30d0b2e19ca242c4d507e70cdc3b387690e310fb61f6848507e51e06259858f0f013db62288f6b8d661b7a33fc4b50cfd3da61eb8669099a16ec34c82f50b013d9e026835c8d4f002435386a49ecb19943118697093217ca7b1c4d50d123d8677d875e8db31e6436c4f5f86661a6a7aec525039a15ca7adc51102b53d6619886949eaf053c2a881d103353d5614082fe9ea709e415c4f51860e0cda7a7c04d02013d363cd87748f1b03bc08d469b8cca1a6a356c6ad0f192f4e5e984a49e971ba43bb4f498a62013c1af4f478eba1c92374c79d0dd13d1607882fe9e8703bc0258f39853204022f7c3d107f90a5614a852f0bde185236dcf390db53d062d9824e8d731b6c35c875f09a93cfe2ad819c9e7b053c0cf4f3b81de045279cc7af0ebd3cde79384d49e6b199426685c70d313cce0a7855d033d3cc634e8b469e5f1c8c364c7930d913cb6331867e9e571e743904f298aba06723a5c7af0e951c063d187009e4f3c0c3b0474f8ed21d3a359c6b30e993c96392875d0ddd3c8e2b883cc8d2b199434a4f218e421e743bb4f1f8aee16a23c1c7830bc51eb60f5824a8f071eb43d7877e8d6b1ad43c14f1d9df61e7a78dc2c105f2094a78cc15102a60bfa78bc1eb043d3c5633183170b4a1a02789c161061e0862788c345068e1292787c2791e1b07ac18782fe9e173c0c38a4f098a5a0d823b6c6e70e371e6c37846b78d6e1c6a351c6a30eda139a783c6890f661c1e3c287068e0b1ebc3824f05838a179a3c0c5e30ce61e04781c7a30f413c063898eff8f5e1b6a77ec7b50dc71da43714efb8f5e1eb277cc3371def1eb43d7871289b304bc26083210281135e26c848109ad) (q (ReplayFast.packedGroup 6 0xd846eb50678a6e411e0218341033a0d861b085290bb2380a394cdcb0e5235bc1b58dff024a411c6c84789861e3e7410c436b8a6e4174804819d06d637ca394cdcb024204a46c88dff0e520ad422b81188e5314dc82e8e09033a070470581291bfe06746f9853b067614dc3268e0705223fa42f587770eea1e743cd87890e5241ac1b68de908860efc23f50498e221bea80fc1b120911bc60a3833b0de21ca40c0901f06d94186221811aa08f14dc6ff8df301de411c398875d0ef241740ce83910a7607047ba8fb51fd23fb42e98de90a12381c7018e05068215dc7a786091f21411e29b806b033a0e4429d833b06da3ffc2218e09056a046a81cc1ad201e375a813c0ef004a02bc25b901187aa1002807c0e70a6d0dae29d833b03820daa804c537033a142428790089feb0f442004fdd81b614da7afc4cb1ebd3f6e01c8f751e423f6a7c5c1b11f363cfe7c585669993053c15a8f3e8f33127c2344537833a33240e28cc9033a14dc1d08de906820ea46ff83951be60e047fa804d06c213a47ee8d9108aa1e627fad06119913f963b087438f461d0a7edc3390a1e3f6a7e9c34120cd3f4619d90108a6f14dc6ff812b19911dee1eb85a68d8303cc25245379992409c807853686ab0ce41aa4537999214dc02880552072364229bc5371fca332229bd02706863f446eb8cc9033a1b0c29b871100a2015c02a80530ef6372c6c88d470aba08ec1bf819f1c1214e47e94537a04e0d0c7e88dd7033a1b0c36087110eba1dec37c8ff500ea14dc70485391f363f4c6e5855d06fd14de0ce8559082e3f4c29b853d1c0a411c6e5506d828e0602824c1470a7a4122816c0492059409e8138df286d70dac7da5047847a067a801c147207e08d480150279992016481387110d863f920cfc073029e0ad40cf502d8682067429d8fb51fda14248238e02a04f1ccc0ce901d8a763e5280dc0d100494046223836c9fa333240958fd09fc7051c7f14fd19fa237fc664900f1fa2332409181271b2235bc03a8fac8f3301d41bf474d891e1d343cc87569fe714f47f94fd19992049c6ff8cc91be601640ce8395038635bc0988fd100fa1b0c388877b1fd23ff6703864d1c153fa62868fb49f5314ec7f4436b8eea1e6c394836a9c033c847da476f9f521b0a390c5c71ebd17fe37d84e70e221dca1dbc075076d105e1a1807508ba0dfa0cece01082e153c1a1819d0702409c6e58147202201b41bf84431f8641b46ff901d0a12148c290851f1bd2381c70183390866406c0d48dd71ffa38242f5902d0a8e18843c8879d0ede1c843c484e706ae16242ff502d806a038c690501b9c02409c6e5901b1c0240742908e0720da37fc2918de908660ce428f8e030a12409c6e584170a9e06741c08343202201b41bf8fc30886051c7fe8e090bd618843c887950f3a1df43b787210f121bdc27385ff030216240008356a03b105c700854f033a0e0480e81a10ae540768138dcb1ffa38242a384171c02153c0ce838106864044036837f1f86110c0a38e0b0c96381c2f586210f2a1df437b818102fa01746a3840b1c0a08ac6eb81db0ae5404620b8343033a0e047008cc92022002c8168dff073e4072808ccc91c02404420b5067809a0d8281ac1af00ae40d2813ce01082e06741c0906d1bfe409c0e9906300ee41927b1c4bf1ec5409e6648e01082e01dc8084417a04e332420b90711bfd105e20b9027199201ac6e580691b220aa46f9854900a20cec70086490c9e3824703844d0bd618848338794a0e3105c03481251b21409e20b800b003237cc0ce83811c020e2480ed01d1bd1105e6f9819d20da37fc1c98cc901ce375c0ce8dff070a37a470083810726332420b8dcb00ca15240d48ffd1c1211141558f9b0df61c443cb86210bd6409a7fecffd1c0141be1e884a4882f010c0e980888827104c24d8416a0db40b4700506b8a3210dc301506980860222833c77d0e5e0dba366c79b0d99419601f8088a09b08a40bf86f50f261b44061808b209941860938d6e8e171ebc38582e89feb36447eec123199106760ce8fdd00da3fd46644fdd833a3f74700504d81c23482804cf851bd1401607282209fe7051c0d590049fbb3f740348d9120be01ac03483c300fe372c6c882a920993f766f98cc91fe63f7236ac7110da93fce7f980731b9606bc804505b89b63e524d5c437135540be154900c833b40bc6648e01033a0eec82d9061076e41946ff4f29829e3ca2830d05b07761a946c8505b8a9e0d0c1dd837f03a6076c6e58dd71f86416c22e8e090a8e051c07080db1a42351c045822900ba060c7e380c2a0b7074c6e581a10886364403081251bfe19243278e091c0e40d62a38f9b0bd6188481a86faa03318cc15e46a5811200fc0908d6e833b40bc6648e011be6416c80c85710ad20f0c6ff819d1b96038469080e701b6375c3528d46833b053c0ce819b056a089470480e11a42036c6a3805f20af022c82b50199be641846ff90671b9641948308dff03424064822c0652089419e6ff81d320cb022401f9063825235ba830c33b0c92193c7048e070bd6418404481a103a6372c800c06520023e6a830c027008600fc6f48d6f0a320a4421b83550d5a180a82dcd9120b60f0c82fc1251bfd41760738dd6a0b737cc6c88063024a04846ff8d6f0c9200fc70480890342074c8208dcaa0b3) (ReplayFast.packedGroup 6 0x3f14795872d20b60d4a804c51f0ae5400e6e481a91ba935362ee85d11a86381c6a64ffd80be35bc3968fc50182031404582291a35089e113800f1fe701a408b4fe99a320f8c6e34fdd87460e5c6f64fdb9dfe05027e3c05d045214f40bf4fb38aaa0dfa7d0cd490746352a7b9c05d045205fc7e380c49edf17742ea8e149e9b35bc7f88dca9e2b0f8c7bb4c1585962aba113c069011201a47b7822703b6074c070847f1f5a1e740d08f731e9a04a4609c45b1a9237647a48dcc8897017c7a4422d9e2a35ba113c0691f5a3ecc034819d03423dbc7d080e701c2077c3cd8dff044e0ad408c42279fb60cec0818ddb1a96304c60a8e191a4a35cc02f8545011600c47ca872d0e663f1406180c1044e08b408b80eb0d5e052c457844b02821b74174830102753f6e29d85dd1bca350c326805f1bc23f3e7ca8fe71fd13f0e01886a69f6701a40738fad033a3ecc2ee8e0d025235ca7d9cdd9025235aa7d0c0690f46382a7cbc56f0c92193c2f985069f17126424f84109f070cbc15c4f739baa35146e48d6d1a3e051c114805d0062022c06186cf1f8a1bd40bd817f054e138408d80eb0d4d3dbe23f8069033a039c7ae879d1c063d9e29190589ebb077c3d187ae9eb702740124f4d88b635ac69d8d691e9335bc2a482291e293cfe0618fc702fd1ebe3d78df5071a3832799cd6f0a9208a40d48f158e6641240bf4f0f9c12376c0d48dce9c1306c40e08dc49c0f08f4702c5570335380e7018df5070637aa701c3970716379a3cdc4910f3537fe6ea85dd1bed37ce15381188f5f0e8c1c58df68f4715741bf479d8a9e0dfa3cdc49508211e0632f87808f2b14f47c547858a82400a3bec3bd20d11dce0278fa08ee3014c7f94769855640d22f6c3410bd91d9e03290408ebb0cec7e7475b80ca40ba3acc1451eb51c7632f8f6e827b04bc09e4143825e050a0afc14502bd05760a2815c869f0ce41a7435186720d421abc33906ad05060978140827f04bc09f4183828e060a0bdc14702f50db619d836c82ff051c0bf417d828e05f2345c6610d151a1e33086868d0b198434246718cbe19c21b7c33b06dd19ce32f86728d13198434446e58e3a1b92384c7690e111cf63b487668e231da439e46af8e221aba361c7110d851aae3ae86aa8e631d7439846cb8eba1b2a39dc7850e751cd63c287348dfb1e1437e46a98f461aa2174c7a305d11ce63d187388e1b1ebc38647578efa1e5213bc79d04ed1b1e3ce86c68d431e6c35044e78ee6139a3aac77109cd123e3ad848e8ea71d5c247470d8ea6123a384c759091d1aa63aa848e85d31c3417442778e1209da004c6a900111a8635080088d571aac00446af8d5e00226f4c4fb0b51375e02f903e9b9701948064d91872640ea28bc14d1f65056e28b815a9adf01947cb467f8cc619fa01bc1bb006d351e1a08f669a4315447ae45f38cce17ca0fac15103e91a4e33286928d2f199434b46998cca1a620cdc14f033506660a7819882eb05340ba4173829a05ca0b7c14d02dd05c60a68170832f053c0cb435d86820d721b1c34106c5160633485808cfb198c33e467b8cc619ea33cc6630cf10dfe1a1837e885f0d1c21746818cc61a021afc34106bd0d6e1a0835a999301cc6644721899a1c8220bc559082d304603890428df70cc47b946d380ee3cca368c3411e9114de25a8f1488b7017c0328d4086c30be417a82b8833b14dc0ce8df306c2017c8254459804a13dc0cd422386823e0a0cec537044601a40ce8459077237fc0948d6f06e23eb222cc537044615740a7834300d230441bf845508b2116c6ff81291ade00fc077802507b204d425242bf8d9a1c7a0cecdcb033a40e40ce8537057e0ed46f483b91bfe0e046e5853d04463f6c6b780ef0a6e088c0348371022d0afe6e583430a6e088c034819d0ac21b4c15f837f1c12155470286d11a8e1bec00781168da7088c22e8e0908aa37fc221819d1b9614f429b80690ac206c47e186d300ba351c37d8043007e37a46b78793873a3f6a37dc08901ba077a369c19d03621b4c29e85371f163e6c1ce86fb1bd21c447a687971ff2381a368c19d0362017411a8f9b0dea1e4c36885d32052375a369c537033a14342878e071e9a37a2352c6770d3d060629e81471e7e0602111c537033a3644787806b024204946b78dff0446419406d81a11a8e016c1b087891c120ab470185371b22088c0708d2101ce375c06d8d4700b6419c6f4803501161e443ca879d0efa1b1c36980c304b6025a111cd91024a37fc29b838107721a940318df2843b087417782229fab125420a4f4d8a5a119a787cd910a6e372c0738dd71fba351c0ce81ad0a6e018429e81472099382e07381de8f1f022c06142a58a723cfc15246a5833a14dc1b087891c1214e41dc90091b2201b47c58dcb0f1e375c0e786a48f1f14dc3c48e09055a067429c90090382159c3ba879b0f1e380e7ea8ffc8f130ee41a18453057d1bc62bb85a686d714ec3788f4d1f690d86807836b1bfe418c29b8361033a375c0d68f0f1b2201a46f9853b06d637fc1c885d31c0a00fc07786f10f361dd42b38fed1eea3fa470585091c0637a470386750aee0d042d48101205a1e22787c36b20bd1ca61978f0e86d714dc82e819d1be614dc1b58381070e411c6f44361833a37cc29b8dcb00d61ca41c083871bd20d040218089039e))) (q (q (ReplayFast.packedGroup 6 0x363212bc08b07c623fa0e7c4d30d521d82042c19d039e02fc1c080c500d6021460b83bf04ae376c6f6805f1ede155c70d808701c2066c6928225011600d41f180c3057e0d4c28c864d1c2d095e02f85dd01c2095a6a0c3f906c5305e0e7808500be031403580bf0702305c7068ddb010e0384692808b1a3238542ab819b0e4a08940618fc50e5a0da47ff84471c320ad46ca4d1980be375c1179052982f021405f81cf00be0674062806b070214ec7ca872d1f8a305c2ab808701c2066c11280c30116177468d4c1786ca104a395c5dd0ba2377a0e7c08506ca031403581cf1c0e104a042c0e7033a37fc06289451e5201ac2ae819b065e02fc1da834301ce053c1c0819d010a03843958c171bda376c69283e303fe384c7b784070486171c048802504fe0bfc3528e1a8e5706742ee872a9a27049468947339b1a347402d878e8e57374c68d808b15fa00d41f187230d920262367c1f30a0d126624c849f08291a9e29d850f1fd5138e27985a68307060c6fb83c31be9060e1dc83bb1c190316062819d017e039c6a184e31a920f0c0c144e3818a35040ce80bf01ce138c6a28d43070217746a58d510c8a353c0d4904489c7350c1dd81838bba352a062c0e7017e06740628dc5030637341e18d968307067407380c51b8a1b3c02f80bf0702060c6c4844706d21cac39686c71f8a138c1e080e11b8e34647f4808b006a026c12d80c289c7067406280e71b2e37120c1c38100d203840c183c11b2d060e68c805f1b8e3fa401a8fad1ad210d46b8835109c63e92062c6cf00be02fc1c08d6f0e6641242a486a70452060c3968fc5018a041c367805f017e0e046b787332092152435382290e5a3f14061808b1be63cca6e4c0e11a351a9e36780e7017e0e046e48d8b1e2a0f046e980e11ade1cac0a3805f06763ff468d808b006a04143534f15817e0e043678d6f0e6641243968fc50a92017c1b280e71e2a08a406281831be6041c7a44f1581ce02fc1c086cf1ade1ccc8248ddb00be0d946e4901f1e9137266b7872b028e017c19d806901c2346c0458fad022e35ac0758fc28d9f039c05f819d0d9e37146e483bb1b2f17746e741ff8a2a022c01a81ff12c7026c79783528d9f067405f80e71b2e37fc1e08de71baa0e044b1822900ba1b3a6cbc05d07020ee41dd83b501c23c546918e0d1bb2022c29e81ad1b2d3c5678a85dd045201746f68d250d9f022c01a83e301861b3c79586c706a6026c26d82631b2d3c566ed8dd31a3614f46ed8afd1e561ddc7878f749be737cc0c14de187c23dda6c9c3d107f535de19882fe9ae7018480f4d718672022c1f18d710e3e0d426b8c6a101d6045a152c50f0549251604380be915f1dd422dcf7d1add089e2878180817f0674113845b00d602fc69e87af011200fc7ae47af83a6073c7d08d4a817f067411387af08b601ac3d180bf03a602240138043007a15440cd82250ffe00fc6b88651115d23fe06182bf06a122be0908d768fff363c6c68d1300be022c1f1875da01a030a05fc45b00d61e8c3d78227033a251402d875d0112009c021803d007e02fc47f80e704ae07040908d7284af376c6e9903b1a3502fe02d8df71bce347c6b6833915fa0f8c04580ed0e3e1c8c36686a10d9222bc3ff809b021202fc07382571ba91d760ce82270f5e116c4a2805b00d61e8c0d081cf1bfe364c78a805b0bba378470d85450eba1134156864d0e5e385c3ab8ff89e2b04942ee8e0c9b2704946c94de18bba38643238e1a9b27376c6ec853b01c23e5468d872b1efa3cac3ba8afd1ba63f646f08c138a1a159a57ec0351e29251603587a3128a0224021803d206925160e7904288b72bf40738d431b2640b46a282271a7a1ebc22d82a712892bf66c9822715fa36240928fdd1b992bf6609805f0676089c3d78d9301ce2bf481681470a9235bc39587332092400c0708ffd020e041420981830a9608a405d8d1b0d4e00d46e985230ae50d5628c8354a00735bc3968fc500be362c11480c301163cce0708d129827364c81680e7044e363c3d78afd200623fa57ec1a115fa3ccc820812518263f763288dd095fb40b46c78dc91baa08a402d81a1055205ec37a8fc50186022c4b1c0e11a3d25164a28963020e2bf24a2c10b021225126c9c19d1b26352c0738fa18bba350a705d06d1fe20db26c9c7af044e364c70580e71f423d226c9c7af044e06740368fb31c16039c6c98fa19e1e23fe4e9810911fd3dce114817e9ae304840928d709ebb048469d47af88fe1eba004c00901853cfe0458d9784523cfa6c9cd950ba2365a3d7c19d0f5e364c7d08d49205a0e2c6a247af9fba010c03587a30112074c3d74d93833a089c7ae80e7207e40a46c9805b208e0e2c6e685490eb63dcc37c873102120dba823c1251be93d767ee804300da1e7404480e71eb93cce02f8d891e66362a821cd950bba362a7a4cd8900ba363c6ca8d8b035a3d22820c2a91e9940fe6ec838b1ba900267e280089fef00d429d8f151fee0db281dc0351e2a14ec7d25039839e01ac70350359a2636546c78d8d0a76017c01a8fa51e293f76701806d0f3a3f746f583991c1940be2948ff4a05b01b43ce5029a0060e2c6ec81a91b99364e6c9838b1b1d0f561ea80909e370cbc78d46ab8d561be222dc45b1a823d346b785490e66412412e8182a01f0f8c1a9500d8d9e) (ReplayFast.packedGroup 6 0xac6898231018a391c2a4844b84ea3e221aac43706a90ffe68983ff04620314723844b01de15242028d0900ae09d408b8f3b08860a9c705444b9a2608c40628e471b7e09d482043ff846201bc6a242758462344c0d08d4b018b01c406242319b8e08c2119c53d1ee908c611984051a12358c02982311d5600bc03e86bd0d8e35c40988d37011602641f18ed8846708c475584051a9a3422118cd71128a391c2028d091ac6014c64e8c9f1a46371c6ca8ee1200e3bac2258e1d005a35b4288802d0a7a014c35e86bb0dd21c6c3ac815d0ee20ffc8368275061208c41198d3b8e161bfc103444b928a391c6b8804d1b8e36547708d231a6e358c2988df920b23b0c1c0844b1a75371e4a28d4b9c8e10140d78d089a93375c7784d239a463bac6b8804d1a92251472384051a1206cc6b1808b0052014c1ae83db1a961af46b6cde700f9352e2028d0900521b1c04c4d49928a391c2028d091a463bac29e8d6303660e046f986bb0e36014c8368fcd0ef22514723853d080a34240d98d71009a0aa46df856701de14442868e1d1e723bc2691c4051a1200a46b8804d128a391c8038ee11a463b0c2a483931f1206946a48e1c9a4735c4291804d1b8d2f0e0238170928b10146848d4b1d0606fc4a28e1d005a2f0c7758d6300a6348c35e86e90256049c7708d85200e3aac098851d1a3234da4a2c4051a122f0c7758ca1039a35144a2804b1ad937ee025852f053205ca6fcc3b120b12f0e6a58bc29bef14b41b14def8a2234626a5cd4b1a2608f42ab81a11bde066a6a5cd131a963bac7fd8def80e635166a28dbe9a97358c2028d091bde379c2028d0900a6352c70e802d00f9352e689823d0aae101468481c9033601cc6a54def9a2608f42ab84051a12358c02986bb1efa37bc70e81c91bed37be2028d09005a1af43748d691de237bc3268ef49bef066c03b8ec3072a40726f9c02900a601f26f7cd951dc137b6298804f20b137ae014807c9bcf0e9c76c4ddf880a01f46844dd785320d8c05881749a273bbc6898eeb0ba23b626e6c04d1fad371e1d990589b2f150c7f14d69851e365a691c4051a1201f46b48ec31db20e6c1d28eab1dc2401c1db8d229ad310146848393071235a26a7c5430052353a6cbc51b02b9344e6898d95880a04ac6844d8f8a3a403a6c6c54100523e22689cd131dc136261e985809aeb09e415d4d719b0a10140938d089adb049c6c24d69824e3aac77090071b0935462a180571a9f08d403e8f8f02fd35361cd8ed89a97048c6df4d49834210146848ca11a8a36fc4a281af1c8d251603989449a8b10140918d089a7b15740cd4d3b81ca3a0a692c38f1db1348e6df81211b09347602e8f3e9a3300cc0fd8f788e470184154906c880b1c8c2028d138ca23bd25e1cbc31d05305e01d838702ba3d2c7da4c0f84f20cbc15d4405880a1c8e3918eea92c70104044440592c6303c03684051c3a01041dd808892c7039c74184051c3a07644b14c0f880a38747708ec31a323bac1c880e1181e06840e58e47182e039c2258e82981f344c2028e1d008234dc6078173061e3472607cee11d86346477583910a76303c2028e1d008214c42978eab1de200d47f0871f1efa030c7e58dbe9a3b344c0738f171dc23b0c68c8eeb0722303c2028e1d00823a0c68f8e471a3a305a68fc06b011134760d68229133534667618ee11a320e2c76c4d19982e101470e81d90a4a303c76180e701c23a0c69b808b1a323bbc2a585729a27101470e804101ce3a0c76c85dd1dd60764688c52502e1303e7618c0f010e02041c084051c3a01040738e8319420f144a28e470352112c60bc0db1ac5303e0738e830782258e5e18eea880b3b644b18c0f080a3bac0218f66981f039c74183c10bba3baa4b1ceab0076147477080e71d06036c0708d631db234dc1cb81fb07c6022c4b14bc38bba3b624a2c5510a4a23fe392819b02e61ca40b847ff8a6205ca3d7c53102e11d7610781708e67132480b472d857a0aa44dd47239db210162ee80e71d050ffe29e81b302fd0d461ff84950809091e2a48065045608b2122c50f1c022bf20c1c2470aae3cf2062c2471c09030e0318fd0817f181c2834085810a060c69e80bf024a352205fc085017e0f0c6a5819d018a1ebc0614183810a03144a28183033a02fc1a8806b082635245e1855703361c94122824305620bfc09481331a750d461e180c31a950afe3af84d28307021406280bf033a0eec6a58945018701ac6a64085818a02140e9806b01c215440cd8225017e0f041dd83c3070206740c1805f06a20afc0618d2301160f8c01a875c818701ac0e985510336089407082bf1a26017c045803501861ffc7e284470e5a0da215fc05f057e1ccc828836886a3060c02f819d018a02140e9806b01c215440cd8225017e0f041e1838119920d446918e0f0116151482a435186a23eb439181291a211c8e02f808b006a030c12b8fc5086a1cb47ff8d7486a3017c68e90571bdd060e0628085017e0f041dd8de703a601ac0708d1f006a06741f1808b0ac2060c2a8819b044a0e042098ffb048637540ff8df90aee0d446c7805b04ae10cc6fd864b1bf90d4628f81d300d603841dd8d1f0782379c6078561030615440cd8725065e0e040ce82b105fe04cc01a83e31ada10d41a887231bfa1b2433b809b03ee16a215fcdeb088e)) (q (ReplayFast.packedGroup 6 0x429e41688310a0d42962c88a3c9ecb09f43048f649ebf18ac7af458187ae1602851c27b004942863088652a13f0c3c7868f1904fa141a31bc4b7027518d631b8634a137092c84d824e8d9f3c6436782fea13b0c8418e894ca13701c4392509984fa0bfa84bc4b3118141fe83f82a2a12b0bfc78c81ef0a0d424e0b5821c811f023c0fa509182d20872847c4b10b2219ca846c5c30a0d18d631a8506a11718b4390475d808e1d72844c10d098a0502706c58f1c19421e0b281e4a10b0dd420950838a0e18c40c882b8a10309e465e507f85f20882318c6270c62141a83ec16103c941ee2648414a0f30dc42324f5d896e3d7264fc32b193d41de1c18fa89ec719847b140c38a92030a60bc51d182d09161c682449a9f01746a74ff7871a3fda821c39d20851a9e1c386a69a970cac6a5502f87a240ba7d2c50d1ffd3dce2628fa4846706c41194cbd861e32f26c7c0331b1d382602e8f7284ef06ec704414b829609da834c4c720d11c461938710a0ab0c4c82a5051899a41420bfc06502fd358e2588d62808b153c0225013873e404a1aac03906a941d60348fac9bf301346fc4fc7835a3f1a839c52d20911ebe02787ae9e2b12e478a47a380ee1e8a28bc04f0a2d41c6255841f09a941ae263879f0f563bfc77d86b7028638741178f50a0d30cb43434faf830a3eba388c4c30e21419e25f84d2a05f40bc1fe5063820e13627b6cf6d0281417e26281090281417605c8142a0b7134c82bcf610d0d0a36197828c8f070c8c2dc825f0f054156307867a8ee30c3c3b8829ca0a70c3c0b08771197941462e086290d2541360268d24a097169433f503d8b76141a35cc6b902850fde314903c87eb0fd41fb84a4a09301341b150478a46119a821c1b1044d3fc6034878c8187030c7f88722a07f0aa40c0422d80ca08b23c2c0650f0940ee01d851d1ef13e6600c8f98a06f033c124422d8a9208b26a0c52900923502807c029201d3cde79b8672842f011c10b46bf809e1afa709c6ad20d5085e295821702e11afe1088e128133026436486bea06b069403e502d898e050a69ec0771a7940a638187169b1b0e3c6c650238c56117a80fc69d0cf9407606d8410a01f15240df8f88a01b033c07446eb8c0e17ca04dc6eb013505d602581749bdf143c03e8fcd0ef23ed20dbc1b71bdd401e02c836ca00715dc7c84fff8a72159a7fec16904313fee15588529ff313cc2d74fef8116026a7f4c3e907420d4a7f1c3531fbf3e3403e41ff87d207fa7eec0cf049d3f5e2608f409fa3021c1e44f8f9f1e01f27e1c53b1f113e96084813e8c270d1c1a184608afb19a42be84a482eb0a640ba460b8c16184c2834fa1897a12fc5a24f6f8db6135a7aec13b1b9a0d427a5c0b502753d2624f849b08c53d060a182098db6134a102c20905b2081279fcefb1dfe0cb470e81430b6602e420c479989921e6420c4f39897e13044af4f339d3233e41c48eb49e5f0e6c1cc8d049d533a7c67683a71d513c5618c867c9def109c237843c9bcf12e46f341758a5e05d277ac5c704993bc619982518c56132c34b424d84a20bd41264c9d8c561c8238ec4ab193a1c72777c18505793bae197826d1dc306141b0824a9db314940ba4ec39dee1a1a0ccc55b03313aae1bd85b09d0701c40cb4d9b9b361e92723c5b91c3b0cb426386889c330a1c3854e178b661e0270ac3d90121384e29581709c1f13d47f74e0d896619ca69dc1e91a75327e12d8c9e9c1702e47a04e058e161bfc101416f8a5605ba700c62d0d2d37fe0f4825b040d379e18c8f2c9bbf12cc38e4dd781f210ea6e3c60f0cf936fe29390229b371d1421e4d9587b203240484d8582ee185c15e4d71831e3eba6b6c3230d0d358e18585fd0ce1112e22584509a9302a46a44d4d83d609ac06785c70666093a6a5c5b90d11352604f80249a8b09bc0b081dc9a6f09e414f4d258a524162691c6171a27040c15e4d099e1619ca204c40907d533462ab819899833bec3444cbd82c20a72650c3790a0d327e2dc8782993b1ea439e84ce8f071e0c34449459f6e080a3b8c2f904351d662c183ea8e9f1c243da47118c361a1a145c28b0e151b1e2a8819888971d3c3da44098e221ea2202c21907ff07bc2d343bb8206185c15d428d830a092213ac52502dd08c6118827500ca018c65e4275846233440308cc08463015402b80591b3504e60da8d18811b0eec81640458a4640da015c03b1ad23c947f040278d8e00ac2028d09008a009c016802f1c3a3aac2929058808b0114689823108163b0c2028d091db20e3c225827500f90116689823108163b0c2028d091db20e3c204840d089600ac1ff827519421af435d86e91efa35bc7ca8e4709b6053c03881d1039a3a0c70e8d19005a057469b828d011a361402281391e221294079802482ff15240bf46c7805615c41ff444b9a2608c4202844b1a1100ae1188d13080a3424015844b80b21b1a015c2311a261b1c775853b080a34241ca8759004e00bc755802b1b0a00a469b8f95080a342477583950a761cc43bc844b1c3a14c47758275182635223acc4051a123bac1ca853b1fbe1d620c1c07103051d6613a8dde889710146848eeb0eb23b0c1ca853b08951d66118840b1a25112e016844a87ff08c468984051a120ffc2058d251d850ffe689823107fe1b1e2058ec287ff101468483ff1b0a) (ReplayFast.packedGroup 6 0x8240a04cd38cca09e46bb4ccb999607140d88cd29997332c0d181b919a5332e6e781af199541fe1878049009a41fa8e4c4ad095625b28e3c305060e20ca8e2c4ad21d1470e25684ab1669428e1888f1921460bfa8e0c73d09a9390611782291c8139ce11a8e72892b12542074f0b860e3c2c87451b9863e46e28dfc329064a29928dec2cb124146ee26083210d7146e618e8920a36f0c7c7a8914112353da625684ab09522d827a0c13b004a124c07b4e0b89820c847a04d7999b6049c6bc4dff9df63bfc0f5826b065e382a6c2c4930be51bfe37f8dfe817f414426680bf0b323da2345c4c71dfe3bec38281410d1608dc0818d8487ef0c8c1908980817f02fc1fb82eb0d2d46d6194905ea29f453c3d94dbf9e2a36fc6f351b38a4e16aa37fd17d0dfd46862b791a0a06f061481b4f1d9e3a19ca8a9cfad057942be8a990ae9e3f147c78f51b1830a0d8414642c182a6008400b8117058119ee2d0860d0cf518de18a8636a35f04ec6fd82188cdf40bc2d441f9861207e414782870cdd46b60798f4ea357012c10c45ff828e17fc0be4c1585a230528d4c3070ce5469e312842908bd45d68ba8abc8be315642f851a581f63bda8d1c325065a2c7a8d0c4e90a5644c28c3c1d30cb1439e7818e0ca1b302e48734487865e061419684c71f5e436415c42e98b220c3478182e9090e19ca852cf1f0aee461a174c1e9061a197c38082e9050e432a5b4d0a516d2164c52650a58b1e4292825c3172095467e18b86070cf9467618b82fea33714ac2d35197866213348cb85bb0d354666316869aa32f133428386350b821a6a8cac2810571464e1348185065e3bf27eac4911fa946461348185065e1eb2216c42d0be5463e2d98684a31b0c2c706518b869639328c4c14d029e077a8b9c17720310b9e173827322e5461e27485c8a30b16e47435183863a0c8c58f43f787ee19e625a8678a1cf040c30b85b31e3519e62cf860d0cf119fe19890e6817f12d433f867d0b32167c05f51818a9e141a8bfc427087545f677d8d4aa2f7061478d45c585f217128bcc57103c545de8bb828ca16f0cc485b517785f23eba8bac2c705a22bd28b9c2b90e1f05dc11b466f8e1e1eac3375171856209228b7c27f05fd45b60f58f170436011c8b5c52502e54226292821c9c170cb470547ff864a4222302c04f0ffd180630284dd0c0145a61828202a11b16f484651678a2205728b2c5790831458e1899161a26e1a028afc29f00960a725e1c1311785457614e81650b55456e263832d028140b6196902ca1d743ac57a82cd139145660d88cd4a2af0f442e38414a2ab07c4052c0a507a943b626490eca2a7042c083897882db16cc05c824c81ff03fc0b682a08b8b1a342e2515183e238528a7c6b50bc13ede7db866ea29b0a6c89e8170a29714ac2d4514984f218443049082a02b19a480a45c584860ae22dfc5bf0b8a141a8a3c4f30b5142663339098a03f0c4c307901ea28b183c34e8f149e9712dc1888f4aa28710ac2525141860a0cda89fc5f501f23bda650c41508260f5c65048c1918223140124bc3a27a2f0c14d43bb898e0cb477f8efb077538061988e00a27b0a6c297829ea277185c2345139a09a17ba08dc0750235079e14e82ff02aa079c1015123898a11bc8915137853a14ac854513588f20d2c21c9133891a0faa898c1df03ca01ac79e512f86460cda896c06f022944ae31682ba9e173c2c19b51298b723c1e1958f069c5306ec7144cd3998a06ec6694f6d898a3db287fc30f02d243fa893c5570b911a6626686990d2e16ec31a50d98c2e040c86c437386e6104a892c4290c4a18248555123884e3db2890c5c704a5435e19684c721ae387288fc38719dd3bf61968efca23b09e415b511b99c235f408f8daaa2333bec388477b899a1dea88bd11503822e6a885c30f221544565c581c518711dee20885b10ef5444e60d81af171544461b8910f8992103a886c2f90431069e0d38cd4a21705ac290829ca21316cc209503d899a414481e8698821b13141968711021a435a149c29305fd441e66a81b91ba14416187816901fe0a6a881c2790c5a0ae2880c64b03c143fe01e82189dfb07ac12487ad017216cc77e902ca1fb01ac39250fb8702159a7d1c1e503be01ac7d14efd9dfa38722e1c3330b8543e62618d4aa1ef0b5440b50f5898e3dc2879c0730f3143c605b90ef896e3fd2876cf8b08c1069e66681a71a09427e13c90cf0e52199c84f50eb85aa0b2c4de50e9860e19c2873c6390d35437e2d990dea13f09e4394832f0cd2420a2e1c5c30b7a427a08ec69d0c5a047433e50e58c22059415050e386e20f1a870c2f50441437e05c9016a1bb0dc420950db86960fb286cd06921af3bf40a043bba0d20eec0a050d58926127c20150d382a6428a705ce1d1c1640b2868c66903de0bfa867c30f02d6184414e50cd8b6602e439950b78c5a42da865c59103d2080a31bc0b70c6d43262668698a0373c040a04f0d81a6406a13dc27b1e19431e2b686110cad3d2e07f8f4aa18b09cc0aa829aa18701cc0cd50c181fa03fc01250bf892204ea85ec31f064224aa85dc577043542e618782f90526086283cc47d20f142de2668696a16b129c78850b385f20bbc36750b185f20bbc14e50af962e04244a650ad896219ca855c27d0be5384e7098354a1530a7414f804b02e1)))) (q (q (q (ReplayFast.packedGroup 6 0x163c91b46799d2a0e2c74f436f86ae148c2b6864506de105c2a0c1251b590dbe1ab81450592149428486410c8a0e5c1b786e7033a00ec91a815c86df0b241ab83970e3615342b78159011a18cc87e856d082e0d5c0a2864506de04946d5436f882e38fc6d98061055226cc12f817a86af147c324864506ae3b3c77185db1ced0d5e0738158859f108420e89de8543490475341598a46192432281591d4e191432481591a021914324856d059248a40acc1450592148c28f85250a121904322815902560a846878ccd058b00ec219828f244a35a2150c6450a4604ac676415f8dda05720acc1591a160e7c7564159825616442c78ccd1a1e33b4219903b00763c920a2c2c90ade148c292856d0a9a192432281451dba48b41cf8385244e333431981a3220e33d403b8724828b191432486410a3e148c0ac82a11d4e0ce42b785250a1215347088ee71dc605140da81a300760a3c2c785850b2239dc721815f207243f437386ef1dca18cc7a3808d06ae3b042fb85410d450a860ac856f0a46149428486410a9a19141508591058a3ac46f8923f036a068c72a8e371822038c81c8cc921fa355c6978eaf1b5a18cc02d8033011a057c74a86e7088e15047be836e858b056415085910b1e0b2429185250a12190432283970f410a86164856f0a46147c292854d0c8a3ab4918838500d61c947628633011905660ac82d5059e0b2429286490c8a48b41668473168618cc57b415981ce0b5416782c90a3e14940ac8263036a28cc10e80b1247a2cd20acc2d5059e147c292864102b228cc3b882d3157d056629285230592191432482cf05aa39dc356815905422afc0ab82c51ba62bdc1c28633011a37520acc5230a4a1904663867902b11ab60dc839f1ba50a86320852523f642c415082d5059e0b242b785230ada00fc044806700da01a40358249223a29f457b81791c4a0e147114159859215bc291851f0a4a142432086490c8a05647388e5324720e140d18cdd1cb638ac917808c82b305640ab85930d5a39541cb8e768d5b39a472683570d5a180233cccd70866337a167c51f0c8a379a164c51f0ada191416482cf1bce2caa167c2c90ade148c28f856d0c82192432282cf13ae19ec33c89d113121e8c4e742cf8c8a1924320856d0a3e148c2b782c9059e266c82a82d513ad266e565867b0cf22b145068ac30f47164c77942c98ade147c292856d0c82192432287a3164e266c4da89a705922a9a4dac99b0c8a1924320856d0a4a147c2b787a3164e0b3c16189b49337191432486410ada149428f856f0f462c9c30b86330c5a2b1c4cd82cf13b1266e30b86450c8215b4292851f0ade19243d18b270c6618b4563899b059e274a4cdc6450c9219042b685250a3e15bc3d18b270c2e266a563cacd134e2b1c1338ec293373b0c12a825f04ca099c4cd8989062a45b2593cab505a627023d1d2430f462bb416689c08f4727043198279164e433c14e8a290f4616447718ec52462111c6648dc0a487490c16582d50c2e26d4319862d13a63b0c4ec524384aa0994133877113113b0e19184c31d8644ba920c3831d9d470625f91c11ad948fe1478df08f470bac17684170f460ada7b0c4c109aa3d84834523d883a067276ecedd19d9489e913923b83463332913d10719da1e8c1c28cf49de7489c7795239837e06e46ee52379e8e0d5a82bc4bf20ad3b760dc8df08f43067474f8edd246a00ec21987a106ad48d60ce828f1db948ce035819aa463387c0d18e48a45f18cc794522d9c2206e4680522b81ca0d42914c38902463b0420b8db69e4b3c941ab52279dc610cc75652258dda18026fecdfd070a37c2911c107064a35da910c2652281487e18382650b2234248a051ff8c1e47fa90ec5e324371ad43b240bf8d3a02fa904c3330d29480e2b483c49b1316646c44d9b9ac617f46cd5151a406104a835c4a9095a27a233dc3170cf510b6068915085070a0c216436b80ca0daa79fc4c71e7d1cb6081872c9f2f01bc7d64f378ad63e5a739c4ad1e6d390623d84771649389e2548cc09abb0c7c8354cc1897e33042694d5588aa482267fcce7073233fa6a9ce271aa635741158d549c4f39047398e26a43322c443988b7021a1f5a90bc5590c7911660a78458a42b12fc26084bd12f9484e24e8410a4230c8482f520f80e63eb2906c49d09461052905c4c908c1482603a837ea40f1b6c26a52058aba141a901d07b06fd0d7625584a913b5013e027835ca40313a41bf51ff86261a028e0d1c10f69415e82b84d4998333043af51fd897e35b28fdc2f305d60a728f8c14d23e147e625c8680a22f0c8c7b15115a22e44528fbc49d0946103a8fac3a11d2d445e0df9116a3e7193414f51f182a2086a8f7c4ab09522cba8f6c4ab09522a228f5cddf125947a625684a911b144be183912ea1a714ac2d74f41862243048698f40a3cf048c6d051e5826a3c4486051e38a42149414e51e188ee2d328efc4ad09522cf28eec47708e22ce283fc47708e22dba027c04f20fd476e25584a911754766189860b0d0112562488494a0b712fc82d51d7896a0fea8eac31121a60a7c14e814d2181067e0cf845ea3a705340a781e0a39705348e540ab815600927fcc4e91ff147461908336a12b0c3c84a51cf85d61a6a8e6caf70ffe2d0a8e5c14f03b9373e294835a8db71b6c0a04d778982) (ReplayFast.packedGroup 6 0x125c0a6840b1922150c115817d06fe0aac2f88c9486ff324461c852b0b9e323a1a7c0610eb60aa46cb8c6902f608be5658c90800315d47be871b03aa072c0d082f705f600044d987771e5617fc15b822f0a7a3f1c1bf87230cce127433284a1178230044da8c0b069e2ff423080650c7a365c2a98c06869f19a4251849d092e05341a185590be2144c295852f17f63014604834f17fd26d660082ab208a27621bfcfc70a7a0dfc5e089b518160aac6e589d982fa2ff4115840b180d26d63c48d6f17f90dfe29e8722845f072c2ff85751efa2fd41178ac7183e018c7ca422f8bfe072c5fa82fb05ee0adc0d081d50aea000481882fd06fe15642aa8c2d049630a415689b50772299c1178ac286ff2c9c03683430cd2199c0a685070a5e30ac4ec8c2d055a17ac310844308920dfc1dc8c22964f14e461689d98f1226d60928c228bff06840e581d50aea00044d987771e5617fc29a853d164e2b1a2ffc1a1039607542ba80010e36199c33289b50bfe3f1c83682a713b22f145e9c5591793117431e4bc59efa068438d8d9720da0a9c7e384a30cce127424b866509422f1431e855301b62f4a5e2c44306da036c5e449d9834215d438d8f9b01b62f522ffc9b5039615d47be85ff1f2a307a2ffc1cb034207542ba800113661ddc79582f705f6276415c85ff164f072c1a180410cd2199c0a685130a0e3074297816518560d547338bda93b30d0c33484a3093a125c0a685590f1217c42898c230a5614bc60e8c21184e0d3c61549b5936a2764043841693b306840e581d50aea000438d8b2701b62762593c1cb183e017c561c0db178926d60d081cb03aa15d4000871b136a036c4ec8c1f00be2f124eccfc700ca2f224dac2fb05ee072c3c9c2b90f260d0c0ec86690cce053432b852f0a0e17fe1bc811880031c6c17b82fb183614f46b98bf70bfe1ddc79589b5057231041558f9b1b9630cc000879388aa0462000cc37000230c429884668003000402087931fc22f7461f82991ccd26d62ff87771e563df433484a3093a125c0a689b5186e35bc61983430ab217c4289852b0a5e30c461a8c3b069e30fa4dacf7d0f1235bc61945ff8a7a05342ff457583aa072c0ec81a1029a1dd42ba8c39183614f42ffcc13187e17fc62089b50c8630da4dac53d182630fc3348233186217b42a98c3d0ba230d22ffc53d182630fc2b3850f1862144c7ec8c37186a41142e88c330aaa30f22bac7750e3e072c0ec81a1136630942ba8c69200207640e581a10eea26cc612871f0aea31a411681d9192a072c61286690cca08941158ac31921144e3348667029a0d042988506869f144c21983e1069d15d60ec81cb03aa19a4251849d092e05341a189b518a615d464a85f10f121424295852f1906323c6498433069e0f8463b457583b2072c0ea89b518a60ce41a18c25034219a433382f705f6053430b854705560ae44ec85070a1214ac2978c8f19260d542f58be90aea32442ff8acb8452102c5e745ff984a0aac2a3806d034205f437b87570c42110c7d98ff10772300c0928c828aeb08ac2ba85fe93b3309415582fd05ee15541258c910456299c1bb83b914d6320c224812918063fc45f449b58686309433482fd0946199c24e82f7092e0bec0a68531076a17c42838c9505721554155824b192208ac53349b38cd2199c0a689b50686276429885070aaa26ca4ecc3430cd2199c0a689d90a0e14d42aa8acb0ba6315a565c50f0acd2766295852f137a14f42ec8c26937b17646098c9a936b26cc4da89d9044a26f411685dd18c52b1e29d853d183d2766334866513b22b0e2a985c893b3276456185dd18fd2b0e15586cb0a1e3d3462449d9983e1e8460e49b58cd2199c0a683410a62141c29a8553136a26f62ee8c20936b26d42ee8c7f208a318a4dacc13136a177463a49b59fb2177463e49b38ba6177463d499b98d2314c1c48b9a8f47107c2c78e728f43143c1c38fb48f1710cc28c86028ddf11142a286208d9714f42b342918522384a364c2f922e108e618f825f066e0b6411c46798b723d8a2e1c321098212122a0c6650b85136e2608e7285930b242a685728187068c061436f80d24192111c6450c92088c1c0836f082e0a821b7c6450c9219043c5822306de19e4767436f83420e041b782a103b2076c0e9841709b615047538ee71c2239dc6db803b055201846b486e70e36365c0bd8ee50452102c6af4541872e150226dce37072e390a111c381028a192432284db04461e8a26dc381028a192432290470f4107ee01981fb1fde1b2436584db0dde04e2364ce091fde1b2437a47a19fa61e823d1c7a313363b041c78ece93370e4c1d28eba8f47340467e838b19e91e863d08d01025232ea3d0c12b024e35fa3c5c1450a9a0e042b942a185421e2a1b7c36f19da34041cb8cfc86df0dbc1d2839f1d3d0dbe753839b1d9d0a86150836507160dba3c5ce951d820e5c1b74771834638ba376c02d20691ab610787ae86af15243c54145828a0d5c16485230c8a0dbc1cb838b1d290dbe74f83851d7505161ab8159028a0b242b785230ada15343228417011a18cc87e836f072e19e60928db286df36b471b82a91d3e10844de42c586ae0b24291851f0c8a0dbc1628ead070a3b12162c36f06ae051416485230a4a142432086451bfa19e41c2803b1d8e35a416284330dde)) (q (ReplayFast.packedGroup 6 0x68433386630a5e142c29c85670eea1c6c812861505320fe2285c52f0cd2128c333849d092e198c0a6850b068617c422d82990c29142e638812b0c86319a22dc12717e1114e33484a3093a125c62d8c49068617c21fcc12717b50dae22985ff08b61bd407586ab01de06842a183f906d614340958c8886d70e54365877902563f341b58df300de2f321fcc0010ac2078c3b385130cc6142c2868bbd1936083c1fc8ff88ecf068422985ff08b6150c1ca88af0d951bd629886670cc6185414c86ab8256049c5f3445b88a617fc1ca80590342116c3558c2b0c9a30ba355c5130a6a3f3a22dc5ff08a6144c07586ab0aa6190c28985350342116c1ca8767024e2fba22dc3950a2614d4077845b18f631f43c2850d179601bc1b5445b872a116c3ba8c130ba232a2355c4530bfe0e54289853503421aac37a8caf0ecf22bc60946f58c9a32ca355c395034240022ffc453000215840f18b890bfe1aac3268ba48d57144c0008ba10a1a37b403283810f2a2e545d185d10aa62e7a2ffc0010a2606845cc8391208a2e8c2a985fe88a7144c000856103c6114c5c985550bff0db45cf44538002158422981e28a8704ac61144538a260a941a78c1f18d6015c28585cb18da154c63885430f290d3e2898531068219a4251849d092e05342f88555069e32ac2e58026869f144c2aa834908a63264614850b00ae1e541d4834f0eb6049c5f644538b9604ac642875b024e2faa116c6690cca1724112822c846300a42858fe8828f0fa41a940eb81d6075c0a382310bfe03ac0a38453054a08c42e585748c2737b46264453828e03ac11881a108a515d60918c0488a715d4152853900ae3e6c38d87750246301c6028fed0bae0e841ca845317f90a9633486630549114e2aa851318990d3e6338c51190e1554289423183ae00040d08b9b17122e1c118836d173e15545c9834f0ecd0db633486630b962e74152c211229508c60d080010a262e3c152817b87322e520a3c0eb03ae0bec17b82b7000206843338665028e05ec5cd8b89170e2e8c29e8d730ab21c6c289863d0eea2e3c2298f75173105ee2ba82310ab205ea118c057068619a43338665029a144c28385090a5e08c42ff86130c7a114c1b64613a07e302a1b6c53d00ae40fc2b38bfb181230041b687768bff048c601436d9e56404a118c6670cca08c464a8c530c7a0e7c2298c828463199c33283a90742316c628822788a618f20a3c0eb03ae0bec17b82b7000206840a38513044e266c118839507423122118c001069e2e4a113c23106da17fc5cd8b89171e0aa411345ff82460db633386651806302c5fe8bfb158e18f4221836d1fce1e820a3c001028e2e242bac12317e9051e00081470aa62e8c0bdc1231815051e29a8001046203ac0eb82fb05ee0adc0d0855f028e0aa45c38c0317fa0e547d4817a828f14d40eb8001034241b437c8731028e110c2ba8bfd02462e4a2bac00106da0e041a7839506ff37b44cd434f870200045cd838703ab37b45c74147834214d4836871b0eea13a40eb80010cd2198c0ea817b028e09a42d4812317362e7c2e58b9c83ab14d400081a118d207546098c730c7e31ba0eacb9307520dfc6334147834214d4836871b0eea075c000814702f72e1c60183951826303431f8c08828f051c1c09040828f05ec0a38123173d051e33285b91636051c581417b94ce29ac0a3c447028e191c64183951731051e64b8395174903ae00081e30ad603aa07bcc6107122e92075c14d05f60bdc15b800103c6149407586690cce127425085130a0e0d0c23480f70c9e19442b8814702f60754639834f07122fec62c844d0ed10d3e5c382ab089a21da0eacba318e20e2462d417b9712307c1c48c1c81ef0d0c07b8571028f1274250834308d20bec17b82b70cca21cc45888b70c3630b41548c0a81ef03dc5cc8c670712314207bc0f7171e0e4c62440f7870a0e7c5c940eb8cd2199c24e86650a9a18f428386490c250006000817b01d603dc0a385590a261bd20a3c0f7028e319c1d18c62828f0e441c68c7481ef0e043c48ded06fe0e1c1a740eb82f600041c080eb1bda15d2075c5ff00020e0424e84a100da03ac2318fb301b64832075c5ff02f600040ea81cb034201b41a1804105fa128c17d84a1029a038406d8091004a03ac07b875b028e316c60e8c3117622f1c29c8d1c828f0ce41cc8bff18422ed45e580611ae6051c01a808b0d551d6e2988df88bff00041c081cb05ee0bec2ff84170f251bd637a8c51073231d237ac39d074631322ffc17b0002150c2bac575071a0e64624457598c60e1c6264543870237b21bfc64718e50d3e3238c6082f705ec117c4a3093a40720bdc1d503b230e40e58c2502f608bc06d8c2518060aa417d82f7056e0bf4124920d068619a43338497029a1554289850718ee314c2958d93191e0f84534417b83b2072c612817b0dea3f141a780db179e0174070878f176d0d3e0ea81d91872072c612822f845608ba0bdc1d9039630940008381082e3254155854703aa30e40d08e0902fa2f3c115840b192100060ec8001069e05ec634434f800207642ba81cb08b630920bdc00103b206842ba871b039630940ea8c39069e300c333866506fe2f3c114805d1c1205ec7cd8535054e2f2464a437f83b2072c0ea800118720d0c0d085750e36309433484a3093a) (ReplayFast.packedGroup 6 0x203c4e98357a406141a119c233088e0fe45ec854919922f6a119c46b06ca19a4333849d09420fec2308cc917b6114c1ab8be90e621de411944538cd2199c2a68507101619042198bee87f7203c4e985070a9a0f121fcc6670cca110c2238bd919922f6c0328f951e9a1cc415387790c7a08cc2a68be886ab275c4e885fd134d0a963348665047a449a148c1af204905ee2b4850682370e040bd82910da2046c152838f07123132152cb9507062e3a08dc17b07020a44368811b17260fe46244291870237b4118c0010946125c1fe821707f505ee0bd8067093a046c251841082f70e04000896282370e0408d817b03ab00047e4411b823603ac1c081d51bda314a0b1c0eb02c5089e00084a3092e1afc356840083ab046c1c083a70c2505ee08d838103a9046e08d839907420e040008fc91729046e00080eb054a2e6c1c08fc881d70534292823080ab199c3328559044d000600080eb039a015408d855d0a260a440bd8b9b054b0e6c63b417b874205ea148cb8f08a6314a08dc055023603ac0e68001172631a41d38c6280ab015408d8c6301d601540e48c35029a03ac2a1852b00aa073463b85d918f1059e790835480ab0a94075811b029a0154297854302462ff40938f4317c5015615280eb039207340d0814d0a1611742ae85430a2614240b381650522175c6298c03005e0f8402a8fe28523399c2b3837f0bb630c46208c3f17ba17ac14845679cce1aaa22ec50b0b061174152811b01d607240e681a118d230cc4de87771e56049c5f18567189200bc6f045678946125c3b981310801142e152811b01d6053428585310a26150c0c5818d02462ff40938f3b17c5142e285845d054a03ac0e481a10ace14ac0b3816518aa30ec64d89bd0eee3cac1aa812317d6399c60245678a16046c07581c9029a150c2a2c5dd1865150e334866706864812285c11b01d607343348667029a31a464783430aba14ac283445d81d607340e4845d023603ac0e486690946127424b814d0a16177429c8c33188230ec1a1852b0be1142e08d80eb039207343338c3918d2323c2ea83430a56400c648445d8bb6175c61c42a5823603ac0e481cd000219a4333814d17362e2c5c983430aba141c29585d91739046e000811b054a2e521bfc45706d50a9607581cd0002046c5cd81c90bba2e2a08dc36501d6073400082a506fe03ac0e481cd054a30e4334866708ba0d042988f910236324222ec0eb039a0a9402c836518a600bc22e86bb1efa150c02c8f950a8a142c64a454386ca016415280eb039a314c017845d0d763df435e8f2b1906404c6c88c93192a18fc64b445d81d6073422e42a581d607243348667054a0d042988f9106da30d422dc5d318f50db62ee85d118790a9602c81a10d4e0a9462c812702462f847a18bfa86d7199c332855b056a18f2152c1a1072a14ec02c8fce830317745ca41759e421b2a0b1c5130aaa324461c811b8baa31da075c00105ee0bec0758181054a0dac0f18c250a860ae42b38c69023637b41d8845a82370d0c2a18c95055619a42518667092e19940a68c530236058c108820f04d2141c6478403176e15541f48a69192216e4586411b86da03bc0ba865708aa046a2b3c36b03020a9400081e3184a150c64a81a1204a1be41b28fcd00ae159c1078bb7005211722b3c6630cca049c5f481750d3e194a2a1c12b1906142e3238c9688bb00040d0807d06ff0e041bf445b8256320a1b6c12717d10dae2b5814d0a4a08c40eb82a50cd2199c289850706d63124017836d07f30e6c631436d83420db43228c7286db307c02b8c711f1e40921b5c49d05ee199417d84a106d60e241b682b907f215c445b88730556186c61788b10ca2117a1fccc2d1882068417e82f70ae208b41258cab045621021b6c36b0712191432086490ae222b4646843319610dae1b58c5b0c8a31821b5cc1d0342409437c87311b2231443288c60854b0604000814d173614942b58513171e08c41528ba30c8a2e92152cb93171206841558f4d17260e0c5ca42318cd2199c1a19180830303ac000856103c60dac0c08b89171e08c45c982a500ba2e0c1b6840b173d0a960008231172614f40d086670cca0a943ba871b1f3641b45d182a717a50a960008231172601d4287853d034208cc5cc8455054a2e8c3ca838106da3ecc5cf42a5a1f6105a118c50f0a7a00040d08065070e1e545d1823118262e8431f8ba484630e1c0328fa883030dac000856103c606840c080590d4e0e5429d82a5072a01647d4418186d600042b081e301d606840a68231183a015c0c090250e361dd41fc8453874e31321fcc53d054b3fb41528c5483033124333866518b6114c22e8559082e142431e8381054e0602118c0010ac2078c0d0850f074208c479587770d960a9461385d7184108c60d080eb07f2142c1d0823108b6150c615835517b5150e1d0850f0cce199402b8181054e049c3558be308ae485a118c50f005e0e841a983db034203ac1fc850b0cd2198c0a6804b01de150c02b812b03020a9c080816502c216bc2b38c6b026208c45d945678cd2128c24e84970686046c2f884551915150e077804b0cd2128c24e8497029a307c61683430be20594080450b8742143c17b82fb0c2e14e415c85670eee1dd4795871b204a307c615807520260d546118bdb08aa1e321fcc3a10a1e))) (q (q (ReplayFast.packedGroup 6 0x14ac1228bb70a86141c61c83e3184a1554648824b04562a041dc837719062a2c2378a8880c7046c031814718a6036c5e780e701c230e40ff8bb682e7381c0b8c23b2419051e2eb804681c70ee40444063808e175c5cd40478cd2198c11881730072318c0758c7700c600e463180eb18ee011c626850f023619a43328555045a17642e48c35041e08f45da8c2102ea051a031c5cb18f5011e626803918c603ac63b8231023600043318047176a05c463c83e900c631f41ab89e10b22262a031cc4d0a1e0fa419c85f50b9631ec031822d02f6038a116c1c1038a06c461a8b9520723082031c66313c22d4403181c507722e520b8c6690cc6434a031cc4d0cc631d42198b60808f00e463180eb18ee000402381710a5e31f410b8c79189a143c19c8b7f0462046c32e86630cca018c071846b02f6275c4fb89e107720f741f3847d172a27cc4f489ef097e048c218874d089d05ee640817b0c8e31fa0bdcfa50bd614e43ba817b13161fcc2c486a282f7162c2cb88050d45038e63e8c4d0cc631d421989db131a165c4f44063838a07045ca80e3186900e6118803900c608b463b836506de31e400084a3093a06c461085cb02f631ea1b7c245038230d21abc52f000205c402081c5172908b61b291f706ca19a42a584a3093a1994116406386ca19a4251849d0cca114c031854b045b17240d6c0cf0821018e2298063046202740d68c8f045a0a962ed8c38845b0274647851502360a94612836f01b208b45db41ad88a606b41528231013a00e41b284a3093a175c61381b3173a037420841ad84620274229806306ca046c0008357018a06b457e871f1efa35bc2eb8c26835b00e400080c5078606b460d81c301aa2e220d6c039036606b406a8b8a87872ebc0d68bac845b40ac0a34063846219a4331822d18a61494031822d18a631341b286690946127433285cd0bb6315c61882418a961724120841086df0d941abc4a3242508b6626803904620704618822d048b19a4331852b042216ba116c5d718a9018e2d38c54807300e411886690cc6018c8cd8c5480c700e462680630bae314a0bdc0c5082102462a591f680c700e4626811b0b9a176c62b8c310a960a941168c1c807308c408d80010cd2199c0a680910072149403183e102f6273a031c0390a4a02440318231023600040a682450c9e04a463a42458cd2199c3318c7d08ba10dc0bd858f13d100e604880630462000433180390a5e09142eb8c7d086e27a42c789da848b31dc64983e1086e276a01cc0910a2a018c01c82310676046c00086690cce198c332814d048a31dc1f089e1101220144f183530b0a141c38f85cd0a6a1c6c64886a31f22154c6128c950c32372a122c0910bae024428a811b000209143ae8bb5028e3cac3bb87a0848b02442ec8c34812308c43348663012205ce8cd8c7882cf1934640409180c608c41b2811b000219a4333814d0122059c2978173086a2744405835682e719a433185a71909059e031809104620d9408d8001048a05cc21b89d1078e0f1404e836e8123018c11883c302ce09140b98519086e0274647836f0121091607c82f1092e024c09d416780c60f0c08d82450f42059c0b943c38c9a193c64b8245194e000410b8bbe84673e448fb41738002326c10b8bbc8123046c0008091042e2e7402c802f1fbe4082031c2330462046c0318173172a016401783c3176a0fe46f78c7687f300046fd8c7d023619a4333814d0a4a0fe463c83e902f611721fcc5250cd2198c2d3417b901205ea1e1c0011bf631f41b2811b042e31e41e18c3507f211741fd83c688bb27442198c7507f7194464043f98bb231da1e1c23106ca046c00086630eba083c29283c913ae273c2cb898882e7018c1198173186a0f0c0718bb48787018c1188233013a31e40008dfb18fa146408d83e9028e273c79583f90eee0f0c3d08c7682e708c412a809d000237ec025811b05fa0bc40b98c771a22038410f417398f231f428c853b137a1ddc795814701c22ed20a3c035028d027633486632335018e1198231013a0f841f1817300c50dbe292811b000219a4333814d19362ee43ae8c3b06de141c2a8854b184e091c64c436f9006202c1e18433190905ce02580011a2202b4048c5250cd2198c2d38bb880c70f8c048806302622edc5c0805920ee1e82031c00106de018a048c3e107c60d941e4809102e5018e0708bab00c61a9c5db409187c600046fd804b012213bc0b880ad01b62edc5d3805f0d4d05ce025800102e614ac1aac0e117710276118800113b608cc11880011012198c4f0811b139e37ec02583650cd2199c0a683fb0bfa26a404e835507910276404809185fa128c04091d5013a036c04843fb8466000411886631bf619a41fd8c930bae466c64d445386ca47da1fdc001101219a433382f705f6053429285070aa2153415c8c2b195e0aac4db43f9800208c4404811b139e0d943348667029a0f141aac52502f508ce1188be507f208cc5f383550c9a2fca1aacbe506ca046c00086690cce0bc433182fb029a2fbc14f835502e6004c02080470a0e2e141e48ba91b1a152c5f643f980020bc433182fb0a5614bc89e8beb17de0f844ed89e10bfa26a2119c36502360004178866305f6053423582330a5e149489e8bef078a0d52119c46b06ca19a4333849d094208cc22f8bf1088a) (ReplayFast.packedGroup 6 0x2e409f41f5865633020edc32320b506ae081861708c9038e07184d2828f12ec25f84c1097a051a0c0c161030a07d20bac331220505ce08184d881b33cfc389409d8b1e16444134053813a395a01dc03b01b20e0427b84ef0682060402981ab071605d42b9864b0342074c3228e9b1c663a742f5806502e506ae0298181007603641c084f709de0d0c1a081751d1615cc32581d903a61914748822b1c623a4c14782ab0842218c0d5887c80a700ec06c83810032004c1c2839700a602220e0ce59073a392a0c0c34306820a820bac343068205d474783a31d1505d61c8838b1d3100ee1a080d90462060411381d3007638d40ec822b03b608b40d081751d4d00ee1a081810462036411381d90456074c0d08343070600ec71d80650542088c3258ecd1d9607047cd4181868603641a08e8d0462060471c81d3046506061a183411d1a08ec6fa82310342036475983991d7a076c72b80e103020f8c698423b86860d04746823101b20764119cebd07323aca118c0d9070200640098088845f0e1c727422d9cc20e0c727422b86860d04701819c844f089c74b83871d91089e1c683831d41085e7f2843a841f041c08587e283ab132c25240d981b207520ffc8c50b1e23b20fdc26d019e46c20afc4cd02bd07561a1834103aa339c678838319ed07561a1834103aa0e3c1cd8e8c83ab0d0c1a08e9707123aca0e1c4c1064a481a0e0c76d1ad106ae8fd8f5280a703641a1834103423a2c1ce8eb503b206741a183411d160e7475a846b0542192c1118eb71d720a3c2f5805282e73e6c15586f70eae1bba06cc0d906860d040b9418181c2036c69881fb1ab105f61d0911e82f713f427b84ef0a02429c0b1886282eb01941a0864b04463a8c752851b1f361bcc3748d1901c234b20b9c17319c60e2c6724173872e0e1467740d9873e03620b8c76109ad059e12f8f5082c709bc0b0821c82bf0d0c1a39022828f0d0c1a387e320461fc208dd01d078d03ae39d83ea81c711c423b88d081b30d0c1a083a507263a2a04ece75089a3682048c3a70a1e00bc1a98f8d008d018e27484f30b550166155822b02f9014e28d803b02be1e2a023c053074e01f201ccd4120e604ea01ac30d0b2212b433940018cce19a408d8035068214c42898039000231d43b98227186a011c63b80591f22116a02cc05908ce04ac5ca40599842070463190450ba631fc2a98c7a808f024401a4001808e00e40008c76808f00d41de8dec800300e40238c7d0a1a0002023c03902cd00062b08039006a144c29a80010c0a14c408d82f105f617d414f875b18c61dcc7c28227172a445402c8fea807300e41178035076a075201cc039008e00d4289806302c631a4619854b0baa31b2031c039008e151401a85130aaa0db201cc047007200d42988001029a1afc6358b9d01d6150c1a78c8e808f00d403183650cd200d41a086670a6208cc01a8513008e2e2c0c085d51736152c5cf40478072046c00080470bba17540718c991852027410b900f01b1038e01a8513023600042a58c8f184a085c8078bb6808f00e401a85130a6a000408d8c3b042e2ebc01480e3008e3e22071c54b187a444c6c640d9975e091c5dd40918a2603ac048409d987a06ac6144063844e1dca023c079222900e600080350f5e1dcc25184970b0602c42004035800200e401a8d3d00ee05cc01c806301d6011c04e82a4806b018c01c80eb006a011c08d809d18a63094017851507c2015c1a987270d8606bc03e409d828e018e01c80eb068600d408d86690cce05341078c55191e00bc0318c990aaa141c2978c9b013a309c29e81b300ae01f47e6877918250276107803900c632640758c8f008e000403b8e070bba30ea031c20f0072000417e82f70b66018c6138d3d1fba083c01c8063184e000469e85b302e1018e107804700c631541f18bb9007203ac6478035005e046c0d98d510ba62f4406c8c3a80c700e4118800105fa0bdc0a6806318aa07fc29582450b66150c61880e304963074115899c80c700e4075823100c600d40178079007203ac0238175079a08c47bb8f2b0eee0274287817b0236070c3658c26838705ec01c8035023605342a1852f19363e94013837f0ae905ee0e2803482eb00e407580350462046c00084a3139e038c1228c8f0366309c69e855d00ee381c11d915081c7038c01c80eb006a053461c8c3b036614ac2a18c1a81c700e407580350462070c031c09d191d00e601a8079008e08c401c811b000231240318c690792038c6358217048a2ecc61983e30386273a071c0391892018c6348047006a01e41e48231023600041f081c5139d018e01a8039189201e40238231023619a4333814d0a4a083c63583e10b9a31b42a58507115231cc32883c6806b00e401a80eb00c630cc02382310bb602746354063806a00e40758047046219a4251849d0cca091463585cd048231b201ac039006a2e4c07380470072151463440358462018c0ba8035013a2e7201ac20f06aa05ec0ff80e3041e32140a686670cd20d0c64c85550a0e14bc64d843300da011c08d80010cca00d42ee85c91876102c1128e0717a2309c02e8256841f08c404e41ff868619a4333814d18aa315c29585550a0d05ee2e8804681c701b4020800101c505d60318343008e08c408d80010cd20bf433382f7029a323c6298b9b042e)) (q (ReplayFast.packedGroup 6 0x100e196905f08e23dba1fcc4bf1a950fa6195867884af02b410c41c3820e070a01dc46b0076095a1f3c8f511ca06f6196905e834b069c0d281bd1c8906ee0e281bb19990f7678781b5034638a21e1c56504c6179a1abc0cf08250d563588672868f0e341d38ce2868312c421380fb1b35095e23b88ac841f12e40ff42098992239a0a3cf1d1c39027619092208027007c0094023a43a135a009c01309ee13f42e48343068a0d04067879b04ad004e00984f709fa17240a3846b0b660d0c1a280cf082212ec2648023013906b61968cc0813b04dc1ab84d304121d7c30b8efb0d0a229c47a809d0fe1008e34f8013828e06b42648013070211fa00ccf2f1d51004e27e84f7035a103426484bb092217240a385b3026e0d1c331846b09fa13dc27780230032004c323864d06321a042d581eb022e09ac0568219027603a407c807906aa021c08088ff181e092418d820f025a1b5c77f8efb07861a243f843558032004c45b87d72432464c0444347863211ac33e864323b608261a184d30ebe3bfc77d8209119a0d1c20f8eba8413330470e8208868f229c46687f111ce136420f844d1dbd08e61898dc6835b13dc27e85c9068a0d0c0d6420986461f520c0c4bf09821fc200fc01f026d051e09b803b0b660d0c1a0801f028e22dc45383c50ae20b5440e4147841204dc0a3803b06860d1c70e832d0f6a1b8c39e81410206482c0c0905f116106061a1832d026e051c0a180b90f360d041a183c7026e051c8388181068a0d0407083fc841304dc0a3801f00760d0c1a283410fe21f5c3ea83c5064615842b886890f761ecc3da87b704ce1ad439e86b70bc241c489785830fb6475c3f64181826e12fc1a183470fb60cb40a081032416417c45f415f896a16a208dc3071c19007e01180190236007c08a8403099a057c2608343068a0f0c3708eff0e0e1c4c208840f0172033c2d98181058e21bc11c88388303216411c883682bf1f3416387c6803f42dc0af869d0236422c00f87c30fda1f1c3ea87e3030212b4185831f097a11c41f9401fa116008c00c815f022e18b427b83430682082400f8651057a066c7e8847e803f00ec00f81091161007e1a180230032004c1a0801f078e021c22c82bc8413130434e908b099a057c33283dd1dfe1d7c10480e3095a41fa104d0b509a5057e34e862d023619941a183470996057c234846b02060d541ab908b07ce130410483dc87cf1f1c16887d487bb130426c8141065220fa0c0c7c304be1f5208dc31107ba046c33284fd09ee13bc01180190026007c198862d04663d4c13c811702be193414e88ff0302334a08dc69d0046006408a8403099a046c328847f06860d141a0901d0791046e2668343068a0d0401d811b116a21cc3eb83e711610dbe1b787da87bb008c00c83f907ba0cc408a8403228a133400c8023022a199427e84ef041e0fa41aa82cb0b4e21d4440858f1b81100e1a18347099618ac23443fb9e023d421fcc343068a133406f841087d31f5444a886f11420f9e23884ad24450f761288f35099a1a5c266801909ee008c08b82331e7a199410780230032045c1a183411b3a36bc6d68dab1e2201940d481350d4e359c6dd81290c9236da107c20f10ee04243e643c39ee20f0c190886e87873dc482f8876872712b418385c2870f439c38a42478d3a42da04ec4ad09821ac427e84ef0cd6169c25683071f7219cc706825504be02744228315048d0dfe1ca8ce486ef1cec3b2436f86420d5c45f836d88e204246bb4357895a12ac4644355896e3c421a9c11705790d3e26683258b92104a123c0ad1e2d09162b285e683ff040409d417b868a0d041924137826e05ec4768307113505ee44d822d0cc604dc27e84f709de1404181830510c6429c3f484cd11e205ec26488e082f704dc16b810d20be21f437187290f6a43e44264137913605ec11684b9063204dc431860f228a47fc47881ff015a04ec3f4824504aa099c85c8cbd102d091619183370e26132477f824483ff13f427783450682095c2d5413782f6226c1428319097204dc27e84ef00460064009801f02020a9409d88c101ca02b441885ab04ca164c6bd417b82f60a14476813709fa13bc01180130a02235430a85fd048e169c0ff81011b05091e27e84ef0046004c1a28341096e02bc20185a9020218da0bdc8ed068a0d040bd8e0d118a12dc05784030b0642b446a417b91aa218c3d586b711360b2c43e82790f4a1d141a28341048e05ec192c4b704af02bc1fe417b90c6226c165887d09fa13bc2d3825711e20c8c91090f7026205ea12bc01904663eb433285050032007c26591e4848f23b42588311026e13f427782a5053e169c0ff85f51b0e3bdc34f864d02be2382122d21111c108ee13c823a844f1e6c09d4137848e04dc07c8343068a0c44070813b0922407209bc0f911aa03ec4318311054a049c122881704ae12e409b84fd09de089c2d38162844f231427e84ef0682089c2d78cb519d60f8c67d425781f2235407d886306220a94462812709fa13bc1a0813b015a039444d88310b56099412b42a5896e02bc09d42a1863204ea12bccd919ae0f8466e424790c603ec46a4245834243dc44d417982f238f2120c4b5203d08ee3078313053d08ce13c8331225508c630b8798845b198c25c8f1084573a7c1f48d32844f23b42cb8830827f) (ReplayFast.packedGroup 6 0x4c34c423580263c32118c0130a8108b600986ce8453004c859421b8026427a0fec0130c6906de009900282ff004c841415d802618c209cc0130c1503de0098d488187004c813407780263e72033c0131f2101860098506804b004c0124059899618ac3494055895a12fc1aa40518962366a016c02d0cc6199434f403d9b1e3e346f5403780ae1bb2016c03d174a016464b8037005a31cc20b8060805b000460c8511037200b41ca8fb502561ddc64686e900ed00de0008c1900b2325c288805500a200f45d281b9196614e401b806718e60e547da8123024e1dd46068bf31efa03bc8309006806f01646598653192e000460c803d174a06e461781e1052208b437983a10dd2318401b8dcd17e5016601e8ba500b204ac646405980b219246594059802601540288001183200f45d281b9005a19a417d84a10c9e32c46b486e70e360a44617814f0aa23cdc392405580aa016463980678aba00f45d28123025630346aa8c8c80b3004c02a814f007a000460c866905fa199c17882fb00ce325c2a8850700b21484291851f23c6074465880f7194e310c10d828f03fa2832033c03d174a019c030407781860572033c53b00023064288803d174a0e5402881b91f6a049c3ba8bf31efa03bc8038443022d01561538001183200f45d281b9005a0bdc17d8c2f05720adc20b807680a3000460c803d174a06e401682f705f60144153805500ce30bc15b807500ef31cc6e586f30dd235a40958cb1191a19040619167192d019e0288001183200f45d281b9005a19a4333818900ee06546398f9900b2325c1ca8fc280b3000460c803d174a06e417882fb0a42148c8f18cb101ee0a3c4d3405585ee0bec15c80730575014601e8ba500a201cc03040518026014400b86690946127424b8c2f00b232cc0338c7300ea01542f88c0d191a051432d852d0552325c8218c6080cf30bc2a480591966000460c803d174a06e401686670cca04ac6468643196235a4373871b02fe1c8c606806f08ae2f5c31e82350aa632b202ccc2f00a2000460c803d174a06e401682ab1f361bcc3748d691962019c03a8c7300b23d32033c03d174a01860918c0c80b33c2407b403d8002306417e849d05ee0bec25080e7188606d401e806700d601b40348bd7049230bc6398c0d056e08a41548231196611a42268a6a807b0bc417b849705f6016403081b70272192415c82bb03a63f2c832803d027506de0008c19051e193c658413980c201640008c1901ce310c0da82f105f6193c658829d027241943be8bf31356318209cc0130c9232cc33482fb0942074c79b8ffb185d030e0008c19051e190c6584061992e039c62185dd190101666468059185e030c15a813900c2053c0db8542856b016461780c30446016461780c3191a04e664b83a31901030e64680c3029e01842a18509082e04e40dbc5210ca904e665980011832039c62181b5192e3ffc3bb86e9036e00dc5df813117e50186009814f191a000460c80e7188606d4178866905fa199c24e84a118e6018409c82bf08be156c66482b50a0e074c32d85270a5a325c653821b18c207f460b8a1b058628a215fcc8d18e6018409c80011832039c62181b506d632cc222918713a504e664680c3824a3032030c013029e19a43338391070a325c63085510a46141a02ccc8d000230640738059181a018463982bf018501860098c0d00c20aa417b82fb02ee0adc3348667027215641778223058a21c428342ef82ee32340008c19188606d43348c9703be196c82187fb0bda318209ccc0d02ee32340008c19188606d424e84a11966118c224879d03be1cb202cc0e71886016437986f70dd21d5c17784171966151c1558659000230643ce84430c42137409c80e1177d0bbe0738c43191a016437c873118e635bc15fc38b190108c6000899914ce088c7d14059800230640da805918e6152470480db17ad01660008c19036a105c659854700b23824656840b17ad08b617b82fb0c2e0ae47bd420986f21e62102c2f905de0a6a0acc54d02b215ca055c1570409028600980a10155029e00980a71eb506ae0d589e708e227920d5c47708de27b209bd1dd026d0606009852b200505ee0078fc0826f2cec2378b4081c711dc522403b83d609ac127401f9dfe3bec26c81ab1ad9004e00f81370462004c44688a7095211dc25f84d30ebe3bfc11687d5065a417c2648894802708c409b822d0076004c46e87f108ee0c846bb8109041100ee0bd91da802704dc0c0803b0ebe3bec77f81370302004c1a184130172033c816840e8077004c1a29067007644440714231826e08c48f48343068a22344538477097e134c3af87d51dfe0cb482f8431112908c609b8181057e47a41b78231060e1e8c1f3817b0fb50f9e19083070f4610341f98d7724460f9c1338103110620743198eee881b11dc0bd88ba87cf0c841838cc107e617542e784da846347a4009834311b223d43f684770646382c6bb905b0172040c118436f830247a4071875f1dfe0dbc1f387ec86df0c1c3d1817b06dd0afe8f48181057e10cc12f80e30ebe1dac77d86b71a963d4447a42bf8302211c3e18477081a0afa219d1e9063e097c21988dd11ea1fc423b83071f7110ce00983450b723304888803a8863132479f440f8fe2352c3e1440d9dfe0d0c1a28851065a3cfc82f84c91091))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53488046598c9e05440a683172009193e27f84f10b4e16ac331861586a6185224ec4ff09f2104c2d8823f093a13343528f18803b039c32780e50342053c00880170042053400e8ccb0c96004c06f86590d3e040410746598cca18c432c861504e119661a982708c9f039c0a7814d0c9e19640d78dd08cb306e4327c14d029e48ec66a4597829e165a31ec31f06421efa31ac4b30899165e7248e3f1a5208041f2882483670c346ef85971289069e0ce8d2707ca387a0d2c1a5034e37440d98e1a84a70f44129907b0fca1f243ef861b23f918c60a781510666448230cc6650c2b0c5478c4613895a425a159cefb1dfe131c15981408c170c3c6694605820644ea2ffc323089917c6256844c8b8b3bfc77d915b0567348c83440d3830e034c12642b1896a1a02076c2b305620bfa02dc0ed00b61a82004c05b011600222e1c62705020aea2dfc6550446196a2d7c31923f114960208d1e83af152c29281d70ae5142e19092210a16487a219c2d1135103de19781eb0492063c3318317086645bc07b4433862e198c19781eb1eaa10ca2c5c0b9020643b22c2c4cb0c561a7419986968aeb0c1c36e8eff1e061c4c3af91a9066e176c26a435d86ba41ac25484a70642130418c80af054a10f44c685750d0248843898eff0286417c05c89e509fa44e22bac321095241ac21e898d098215d433a92210e263bfc77d81431ee2417c05c89b913ca1bec4f58e1d0b661cca2bac4a7015e3fd224dc3310b890ede24d83b6841b000410640b5896e02d20bec39902f9156e17986c88ab30cbc2ad451184b61562110c3170441114e3168510801f003c229422985ea08a2173c32b0d1507e610081f885bf0b7c17342e984b60ba22b3c315235d15761888bc2858b0cbc16242b589920ad2027cdcf009d156e13690368ab30c34865428f86620a3a114c2fd04510b060a782c08aab0c548f8454d8cc646722a3d21b20e114562a385148a930b2c3e4454784aa15160a6815104ad150619982fe84af0c5412b45158a2a1fd416a88208137190c34940338066026c7bc45358a3a00ba110c151029a08821dbc49f080e117a02bc37100ad094e0a7815104a508862d2822086a70bac0a8814d200a13fc27c823f01be104c2c1826b04de0c6c12a853506620edc1a9831b029a1fdc3dc881b098e352c3db86b7066e44bc18188190ff219d48fd435384de09ac27f84f9047e037c20980e70a6a13c40a78017004215042b9864506e20d4a2a1c5b921ad15060a7814d19950ede41e87fd0fa2228c26385b91a961ecc3da86b50dc617842b2888706e20eda29ac4ff09e20cd4348841507a21a742d3451ba29e387228cc4ad06d9145612a802a8a23053c0a983310571141e2608f7082db40b40b68e1c876f417c4484325895a134a155c4a924450a8623b8358841f12e4150402ba31200ac3258645002e00841558115231200ac322864b239603840a780110042054c0a682b905d647ec198820f0d3d0aae0a78011002e007415e8510805746242b891cb029e05440a680db0a0e00ac1558249051a47ec1db402ba312472c2b8850709fe13c40158f150b5100ae8c491cb0ae2141c0088017003a00ac192851180260ede2888518864b462432491cb01b613fc27c814f02a60ae428a82bd06620edc192402ba312472c2b8850701c219540158223104500ae8c4857109e2004482c81a1029a0d440158f150a3500ae7408ddd1ca6399473883970055141e32080db01c2053c0a880170042054c28382eb0622092415c82ab022a0aa428cc85305a221b2283c4ff09e214d428c85a90a0e3d74298451980220084107450789fe13c42d48f5d0a361464283830b05a2140644b87d10a02222229ac4ff09e2183c2d48f5d0a6214d444b889d0fa2222429ec4c1061a1e8a29ac51b04ca3a12298c8210f7a20cc4168825060e1402155c2ab103e099441e42ab84b6097c41042a985520aaa297c14f029a1dc46f245218d12173426a451b8b22164c463451990be216c2108eda8a2b053c0a98f828a2711e41a584250875144616382cb10ad143e33183191e31142e38984811fb5141e43282d11139094e19782528a0b06147a9450189821e8a127c24f036e092227ec4c906e216c227bc65f09621aa227ac48d087513be0f98d8889b7165c226449786960eb2231c4af226911768768413020616cc86b445b88e2134a22cc47d1f79115e25e835888a7006c00a8012889b0c1c6848336887b12e42d280b71fe90ab677b82ad20bd10de3158607042a105a21acfe5087906060f58180886707ac01d826b0303092478b8181043103460f580a301a23852218c34b07d5105e2658692881f12e46f38f1507ce46ca206c10922450ab63a286de842b17042dd8060807b0e6c01e420d841a085417f42a9855a0aa471642ab9b520aac6cc40579f163ef2017c02f0736015c7f14099811602646f9417f89e609e427a84e902fd0f9e18b919f0cf63cb42cd806087af15dc2aa8060872b0c1c13391d086b312a426940b586b202d41fe436f89821b6c268436b899a0f5c2dd841486ab1dbc7d24049809235041b1852d0d01004e00991d4868b004c84a43438026476217dc0131e810bde00990a285e3004c86040bf802602fa177c013232d0b160099148857f004c2df42b78026423215ac01319410a46009903c851f) (ReplayFast.packedGroup 6 0x3ee43f740eb9e2a17d401c8339067e03ac15f88df119e22f43f084a90872412c3a482fb10550afe78a81718812379a075cf151bce149c0b68892807300e434e88ef083e236c2558339067e0cf407583eb0b0616bc2fa84391fca135a075c73902e100e61ed83190972379c78a85830bea00e41f280eb08121f8446f84c1057d03ae1ed83e506720cfc19e88ef11b610e420f80eb0e8d1026293816c864b130419243e7869e21821f2c3b311a612bc46143b3895212ac45c4325825e0cf419f865f095a1aa43b08324869f12c41d942e5867e0cf409781ce857f0ce419f833d18be31740e7406d80da1f741a7888a80930c6425c8049041e013483983630a5216ba036c06d057e1f9a036c2e50986110c19c833b09520f940368c4f188a11fc1dc8409171901b617283e50952130c221833b07ce11fc632806d08122e5a1f3c2e507ca12a4261833b07ce10262698339067e0cec3af87610e961d0c227811f08750f9e1f38c65077e2e421f3c3b1076a2e5a036c06d2402119a1f2c4a90986198419f833d039d0b9615f82e507ca1fbc258833f06761f9c25e83b308ae1f143af874b089e040c08582330f950f9619c833f067623ac47984bd09520d643af87610e961d0c227843b0206042c07d887f0466219a172c7e70fde12a425e8339067e0cec34e8f151bce17d429384390e821d2c227810b01161f2a15fc33f067a04bc1a784c502120afc3a886b30dca05041728753095222621f0c4b108990f5e178844920d10ece19c833f1ac617f47c343a1863e0c843e0435f898e1c321a9c3111a6d0d462fa85ae86870ce419e8342869f131415f8f6b24210d0e18384b30b1e1024706401184d6004217dc6b701390bc6097833f067a123c372814085df413c88842c58c563ef2160c37108b90afe19f833b0212113a08ec3130c1e047215bc1312356040215ac54f082506be68281af1c890abe3608f4e85230cf419f86a8851f0cbc770405188ee358c02887a909121cf4150428d80860f047b3425384d20a3211fc4bf098225da11ac0b10a0218dc25b9138845704a465c4221809645aa10dc7190e7a1c4c77d8323097e12b429085f0842b0ccc13587ac8403163c31a41fd8aee45920e5c1cb0a4903de29385790039004600880f6836b00441eb41a9802208520d3c01107cd05fe008840e82db004421b415f802205fa053c011014d028600880a082bb00441a1415b80220bea0a9c01105e102fe00880be82a30044177414f80220b120a6c011057d04e600882b68187004415a40c180220a42045c011051d0186008823480bb004410d403d802207f2019c01102b900ae0088138804b00440614021802217b200ec01100c1005e0128011807a053c0a98011057200ca008c017029e00740a683dd0056192c17591fb00660cc400b8151029a095c0a7801d07ba00ac32584ff09e20044010869f0b5e16ac08082a4807b005c0a7801d029a0f74322802b803a053c0a6802b035206d46e84037835206d46624033803a0b54166886c8057007400b852e803b005c00e8545005500763fe80370f72007440d84c7007a0c8400b814f066e1c4c77f8efb02da1a242dc87f6803b00cc01e87b90642005c0a78037066e1c4c77f869d003a204c71787fb09b20abc3ff8e890c56203201ec01702a2053418282570fe900de1328514803b0cc400e403390321ee43fe8321102641ac019921f0fe900ce00b81f70a2a11342c18554805f1adc910401d8df618b4160401789fe13c400e801701ce039406f803704de09b4060802f011616aa017c255029e05341a8803300ba22244128843060a0c7c19b87130e0a00bc724803d1c3d00be0f4858d0b9a08dc0ad8201199a00bc6f8415b9a4e32dc29a8d2e80bb0d440a681a70b2e00f41f283e11a5d00f66b28d0b1a723ab402e803c818313c40088363006e13c406f826d01ce004482c83b309fe13e41a785b08117057c2f740339a6606746ad8e9f1db6022c28e8201045600ca01bc0e7002e007427c84f10022088401b835f0ae6200400ccea900323b541d08cfc806f007400b80e5044208fc40380df01ce09540a783811026107c71f8d331ab633f401b805d0116353c35e86bb0dd21b340ad80c10bc613042a3423f900e13c4008814d033a349c1f183631be1088600e8813047e039400e82550a021ff413885830c7a08842f88818847f007400b825504d63cd43fa87fd10360c1419183370e261c5477f8f03102600d42878818802f03942298353096a3fd42818253003a1ff41a98453096a3fd42f780e701be13e427f823f07a2005c24e425388a60d4c25a85ef1fea0f4407384ff09f2005c1298531047e037c24ec49d22a20ece1d991d28a630d4c22984b51fea140e33186771e31094e1a98453096a3fd433b85310cc613e4278850302a609c4116801d019e18c440d832308a60d4c29887f5060a095419b87131df613fc27c823f065e094c39987fb021a2032287c50f065e1ee440990630ff514c6058822086a714c41a986190d3d14c622984ff09e216a4280c0af21dd114e327869f0cca1854327869f0cb2114c44e8821061a1402229c64f238e095431e869f0a620cdc38c84530e7a152430988c711d2197626090708c27184c90f4659819e18c2327c01d0cb2193c07385af0a1e19743fe8271065e0b2c3fd465d829e)) (q (ReplayFast.packedGroup 6 0x380227bc93312ae01444ae44f19dfe3bec81690df1c39139e23a83c489cb19940f5854082430dc488890e302420f2a270c21f043a012c03b44df80de3cea268c4c10d7104f6265813c87e3044c0888016834f12e431783f1034d0d3e2d1859d003909a60f58269043106be1a781ae893b183c29b440187fa4134200448f84f218ec1a2448986f6056a149c00105250dfe799817d06fe3a2a0ffc493085607fa23ac5690ada0072232c3790c5e11921f8c6250c7e0fc222ec2cb05a22aca028c0fb00a10fc61d985ae8147028c1f84437895210da22acb35165e358c55b445388ee2cba21fc47d003d10e625484ab12cd10de2558b6287ff086410e851f07fd103e30b918f049904060b08f13043a19d48584015802a002c08043ed8a960932078c1eb056e03c42a64377895611d41a584d106ee0fb2204c30508ee0fca203c4a909562d721f8c0b3002d0f9e13f801687cb1a7433d81a7233e04e4314920887af1a740d343bb89721a7411a43b38b42166c00e43a18c1e42021afc5b50b0e178a1acc4ed1bd10b2632a85bf0592196a16ec32305b90bbe17785b70a7217921a9c4ad09aa3c9c6ef434f838a45621a1c4b123510cfe3338f54867b0c8c190897c85e317ac02dc6210eae0bc2001c00300b5002600180088677000c3574339800640ca192c00309cd0bc6001875485df000c30e42e586420c7c49442e3861a423a16ec31f15390a0618587a2841b11dc26b41819e2e08640c0828104190b6e23b8b7081831a7433d86970c460302160c32304be3be46a5421b84be086c0b3429184be0c7c2424235a0a2069a10bc279090d073e10d912e82db0bd41dd4007800e0072090c523035100e62358038821f05b46c281a881ef0a0437540f38cfa124c16240b58c5e189400e402f8646352c01787b6800f10a4855400584be1132001c00511a6000c003846f11bd001e00288d3000e23ac25887e7000611e445980b511de199444c832101e6230c03ec4b700f903ce44c88eb0b1e113412f8c9d109502d6002800311a611e4459800711d61f9c097846b067e0cf4263832d09ee1ec400f4007800a198c25c80070006234c23c88b308de237c03ec3d1099213f405a84a5019203342158016800f00143f3812f11a60ce419f833b067a230c1f2804900fa237c262800711de1a7478a8de701e6181c3068eff0e1a311c0da8f590ffe21ea003c005000601f446f87e7098a0f94003407d87ca00143f3812f11a60cfc19e80f70d3a23bc33084c7065a1c243da90690c2e01f4002800308d611941b88479116503de1f2800511861f9c469800308d603cc07b80eb11dd03de097833f067a19841af40f39bce160c78a85f506720cfc19e87370e820fc421f809301f2083a06cc315015a04ea003c661000d01f608182f080733d2483d401f86e21a2434385b30c2e0bba002c07d0006036407984bf000611ac01c847b08ee11c445587dd119e0dc400f82c10ebe035c838820f000a22e2079c00301e611dc46d40f3800601f406c846b01d7133425c86630d3a02fc78a8de720a20124303860d01ee06a40b684a50d2610bc320801501e6083c06b80e1079a454206cc47711ad01f6001807d08ee1f7203ec4ad0cbe04bc26082910dba00e4036c12509b100e623b888a800f0cfc19e812f0e9e0cb41eb400380da00e411a8003000e1984256840f0fa612b419f8339097e134c3b08743087217d4330821701f20d3c20782cb0f8a0d4c3e54007911612b419f833d0cc212fc0e782db09a61d84781867105c6416c27284e109be0b4416587870c05000e01c82350cc201b400187e101d6103a001c039046a000c25f866111ae12a417287ea800700e411a84bf00da048407c82dd0006085c002c7dd015e0c8c25c84c9087a0f447fa85ef105241341b880d92441000e07c84bf0cc20ce419f833d0006001425584cf0ebe1d84386873907d6160c2d790731895000e07c84bf0006001610b88b8800712ac20d84bf0cc20b942728007000a000c27084d303b61d8c16582d50db218843cb86c30daa01f4087812c85bb048407c8039046a12fc10b888a82430b7401c8235097e198419c833f06760cf41d98049039e313c6228bdf08aa04845fc42dd86320a9210bc339067e12a410b8358846b00e4036823505ba2184307889905960b5443d881504f232f43f3882f098e121c04e884b22fa1c4a16ec2d1113108d646f88eb086e449446984b111320c8c16582d5243e21ec40a882f0c6609e413780ad1e26058c867857b06c2062c00e413d8c7219fc203846881d712a4467403980da00e4075813d113e2264256865f067e0cf420487d2827b04f4471862b11d61fac260872111ae213c254825f05ca0b747dc413d86720cec19288df027a230c1a1858f083a22cc23e82c506e2127c214910f1d1a3afc29481a8827b1f9c09e8103020e21ec469823307cd04f6285882f027a3534425413d8a1620bc19081670e263bfc11a813d017213f2192c325083e0d0a192c3250fc218ac3ec85010e42160c3e083a104be17c221bc861069e234a075c06d007203ac479440f867e0cf4204c12f0982073a075c8ef064a1fba01cc03901d61a7446587ef0632236c47784c106720cfc25483590ec21d0c21d80f9054903ae01c84b9047203ac47788cb10d2236c254904b106a0c2445288ef04ca) (ReplayFast.packedGroup 6 0x2f426084d50ebe1dac77f86b71ee2165c16a817705a2038c0b38aea82ef15a452840e3862202b40b38b2113ee09e40b0826f219e101205ec31f130602f44b7402387d2008a033d12504120eca011c0bb063e000c0bb84c109aa1d7c77f814102061dac35b82d105aa165c7b891bb0172008c56b8ab31362285c12f806704de012456f918b1599008e30785af0b06071c51380e304be18cc01185b30279071e264860f0b5e3c5489283b306f23e2c1ce417787d205dc0bcc2d1128105de4bb847709ae1dac35b859705aa0b2c48e850f0742254205dd1ef0175016e2ca85f900b504f63cc91250626183c13c9019053a34f40b280c281770fa40018f3909aa1d9435a87350dfa1d843a187390ebe3bfc4af8b37065213447b8814101722be4081863320f202ec5a5863309aa1d84781869f0b1e1e8c1408f7f060216842fa82790ca64064690829c817718cc0819079165a11ec59b80bb146a164c2b685b30f322cfc1b2811f86960eb41f5811f09e902ee596847b167e0d2c05d8ac101f6110421d85f5091a1d642d740bb862e183c1d0827920320a744e6817702aa09742b2807b038d019e1b8813c8007000c05d84c10642019c0bc83a909aa1d7c3b08eff1e060504081906305a20a44534823314b10a46168811b041b29bc1198a6082f3019c05d800302f23da419084c109aa1d7c3b58eff0d6e050483182d10206062e0b38b0b04662b520bcc067000602ec26084ab09aa0c84168875f1dfe418c0a081030c56132c0bc867f0b6613543af870504be0a4416c817f8e1e40620bcc4ab09aa1dac35b907902ce12ac26a876b0d6e0b542cb8a2515622c4c58089bf009e11dc1a5826f02c2097c72a8e4f04ae1934858410fa44227ea05dc003017624940bc896d021e059a0bcc4f90596251a087c7190e7a08344b340bb800602ec087892d060e38343d4873d09ae11dc493410f89f246f205dc00300ce05e418f825f0176043c48d876b0d6e165a0bcc25f063e132c05d810f0ed61adc16a82d105960cdc483893f129e0c04137827902ea058465e867f031615142aa410f89ae11dc4ba40bd84be02ee2c785f080cf1a742da9051006316ec0bf4003821e470c0018a751246130426a875f1dfe3dc453284c114fa1e8c14082d714aa050408182328007043c8e184cb000619fc31c85b300ce0ca426084d109aa02f405d875f0ec21d9477f8f030d6a0504081823320f2390422a8179020a1504018856d146505e6081863920f2390411984c109aa1d843a18739099619fc2d981050a8205e4018c4d50eca1ad43b08f030e861ce42c782811efe177c42a8ab90bee17ec2b1834b06ee0fac24683cf08760c94018833a82f308cc19886390df62afc59e80fb069610ec18a80ad091a10941f5858320320aec29a82f904de087a033c4cb0cfe16cc332895512ba15f4488831509ee09e48928cd3219e019a001c10f238605e419484c10a9e135405d875f1dfe050404b800303ef13048e184d50ebe3bfc04b87611e063dc40cbcaf71bbe286204bcf7115dd000e0fb81032386130426a87610e861ce43af8eff1ee22bdc435858f15e211dc315907915da0f141bb83eb091a10ec01880030d8a025a0bcc10f12ba25540bc89111bbe1ea439e85b709ad05e6087895d12aa163c8e1862b032e122c05684f712ae449423b84d70ec21d9439c8f030d6a0fac7bf834906960d342fb895302f20dc423e85bb09cd065e08791c312aa18ac4ae858f09aa0a043b0876512663c0c35a9125015a3dfc4ab85f708ee17ec0bc85b30b8206a401185df02d609542d18561226105e64a187cf09961a0c221869b05ea16fc1af82ef1cd609bc0cb817911f916fe12a8f130b45043e0878a75124612ac26084d50ebe3bfc7b884f914c9043e27c810f0b7e13042da85b30b9247bc26a45c98ebe1d9477f86b51ee228642b68aee8b7f2554488859304b616d42d980230b6f11dc4ab45b58d3a0162087c69d021d168e12e88fc8ad30c7c12f81670be21c642c785688b430fa4560419984de06622cbc31f04b245022b6c5930ad9163606481528b0f44cc21d457d861a096c3c0456d84b6178a2b4c73d09ae157e23b8b628aab4494308801c83bf19440ef454f89a246ec8df454d82a6083a0dacfab036915065928b2b00a22ad20cfc6d3033e482a020c5b321b900fe020803f040a43fa29ac197099234f433f8557218615020fac5b903e9067e369819e8a2b18bc2af446986e2132486e85351f1614520ffc1ff08d115260dd8d048a8f15dc2a585c88547149c151454583de42ea2a0c4cb0d1a11a20eac66503a914de28f90888823132c33f413d899214d420984111f1611a409e863b0a2914d61b8879a845735e4095822a89c713a4271453199b6049465f452f9cc6149476885d31dad14962e785d91da51016202821c833305848588f12832f1b4c7418cd1032e06648794521896e02dc878851d9a4a17ba0fec4a3043e07f42d345158afa1722287c90907d223e2251c21f0a560862247c18f02264062230c4a3222200b21d4c4ad09562a3a1cec4690c8e11821b7c3a9073a339211ac47b06dd043e12882f300b218ac33d810f04690f165788aef06962bb21adc3c500860f2a033c2f503de123c0338360809f0d6c296804e8a070c8c18e895089ff0d3c849415d896a057227cc4cb0d3a))) (q (q (ReplayFast.packedGroup 6 0x1d843b58eff1e061adc7b8841f03ee136409e809d23760b440bb8a25141212e42c291ff144e287c2c1801f08ee0d941b8811f143505de05c810309821d7c77f8f71083e0c540f580ad04d6095c78b84a30b0607f425c83e5034e083c025907905de44940a6817685df13043af8eff1ee212ac5598aab154e007c23b8365023d07f678b81eb094602e42d38ab10aee3c4c12684c91e5207f20fbc0ab09821d7c77f8f71083e3bec255800306b607dc50c85930b0a2be470e85b3046a39041778af086b702ac260875f1dfe3dc420f84ab00060c540f580ad04d63c5c251858306be12e41f2835a86bf160c260875f1dfe3dc420f84ab0b4e15dc7af835b95f22bc423b82ef8ebe3bfc00f915b06ca0dc408f8aec8157130405590708303033c01d40ab81560c8426080030ebe1dac77f86b709b2050c1688103017200ec3198eef181e488416a898480770cbc18a81eb015a09ac0c0803a81571304838800305de03c427c86330eca1ad40fd80ab146a273420f859304c6178c2f385b30aca08d459640ab8eca1ad43b087010ebe3bfc31984ab044a456c816801f020604141b28371181e39041ad85930156107c08f835e8157164c4428ab50156270208fc7650e6a1d843a18739023d0d7e4e283c316490d6e50582d3130d0d361368185010e45e2055c263012b02ac004c095001103c618c8663065e02b4135872901e2083a178c0c701960f9a177c4c100060bc483887611e0632745a5841f098212ac1a9834d05de28d41888cd31de2126c7af434d865e0c540f580ad04d60cfc78b84a30b06093c33980b905ae1342178c4c1000641c431984c10ebe3bfc6ff915b020607ec83c8c0f0a82106c1778abf05a6272a177c3530502282a155d071193a3ce2148c95d0e3a244211ac0cf21b905c682e81708413106c11a418b88ee0aaa05ec9831bbe2472036c5572185016e8f5890a80930de400f404188f611dc541401f9df63bfc2648f3f22b641a424f86048007012402080bd0006062c00f8f6900b60bc41af906719821d84781806d0b9a46a2036c5b9151d007e02080bd0316016c02483711ed211f410484bf003e1ed4371873d20ce0a840368966841325bc2af8208831701240018041017a0a4408782ef06b63da41a682d103160d7e23d91e083170a9c26084d31aee1dac08186b703150d6e2108960869b10841658afa86830b2c1688aa8813300a404c40bd87b602f20dace0f03690a5e2ed852485270a5c14940c1899a030219dc46d08ad0b1623e82c4867311bc1a043258642140a07bc62701ed094e0f58252857f0cbc282415f865e057a0fcc65f03f1012605e804100060afc02d804905de0bc42108b4d0b7211dc71342f188422d4a177c4211501012615f847d02e2012406d90e2857f1a7415f4291863e0c8449242099c16162c6bb4171a1ba11a42a9805682970c7c1918321125d016e18f8323152100e626087b10dba1d848348e1d22b640b426986170b66040c05c80388083000c02080bd08422c8a020c00300b6043c8e1841f14ea255459b832908a6010206bc31102a6035c09d410f89920dc423e91a70c560b1483c904f00ae10ac888806f0b7611d41ad80c9002d03ce4ae922315ed02ee55b8051165d01067eb8cc10172010202dc05b0176000a05ec41f000502ee20f8a75166e12fc1fc87b50e7a019e1508b2e80b7000c34e825105d6108420f8b2302e211f40794023a3de488a001c0030046016c03380bb017a043a0a4c5890b2a0bc205ec3a9222e130426a87611e0602f454783930b9e46a205ec3a92382445c29f86610642130426a875f1dfe050408282d11ee21d84781812f088602f418391a921d216242ca85eb0c421e440a5833902921c2a05ec3a92382185c88b85b30642130426a875f1dfe05048dd81030eca1cd477d80b9152e11dc091843f0f3202f454341778f323654244413d8b1e46a2087c3a909821354168875f1dfe3dc43b08f03152229c45318aa304f20d4c8748a070bea0b5465e89a481770ea4492892f125a12fc26a83530ec2242c78180ad23520b442c1891f05aa058c47c406780b6008c00180bb23da0b440338a6314b2445c2d9832109821354168875f1dfe3dc452986330282040c3b28735237602e43cc907914b60d9452b84770696048c1d640678642130426a875f1dfe05048dd81031ee21dac35b80b9063212e430791ff02ee445c8e085b30c2e019c09e810e82ef29c413c9221053a281c0b082d5134902ee02d80230006249449784ab064612fc26a876b0d6e0b4448f922112160b2c16a8921074223e202dc0230006110c53f8f3914ea20ec491832d09563d8c82b84d50a7e1d7c3b08eff1e063dc453280bb14fa05dc52a830b0ce619c42c4805a82ef29d41a989fd015a0cb425584d50ebe3bfc0a081030ec23c0c82b86171ec616cc26880b904f235d488282f50b1e3dfc3cc8d950bea0dec00940bb8046248c0018a7f065a3ce453a84ab09aa1d7c77f81411ee229943b287350ec21d0c39c810314fe0cb425590570c2e3d8c2d984d101721e641b2837114e611ec09e8a5514ee0d2c07d83ab0876172c8994023800602ec0118f6902ee10da0e3c2d1159d05de25484ab0902129c0bb82c106062b3a0bbd1ff0b061e0a011c3e9004502f61b284968047008c05d80030179038e16a8908817b) (ReplayFast.packedGroup 6 0x11c483387611e06076c30b82ef035607f425c8269121507f616a81fd057e04f44c941fd827a28120d5c4ab03e9052609f8095000605240fe8323244212fc51090710ebe3bfc7b88916829307f400880950646000c0a48477244228fa0a4c2790646052411184ab03b606ac30b84b904d30afc3079162835712ac83387611e06076c30b832304d20afc0d591411bbe09844f7426987862802111d221140106ae16a898e827f004404a84ab000604fc0d5847105de076c833861b0ebe3bec16a83f9061e02b449088fb02c209a20d5c4bf095602b4170875f1dfe3bec16a83f9076607ac1358f13137606ac9118902827f04fc3318011012a12ac001822305de1ca425582d5083e0e8428742e1897e41c2111c6630446052625f83f902921ed2111c2d507421ca44cf413f812a000c09f84bf0956088c23882ef03b6186c16b894e844712fc16b82cb163104fe0088279012a0c3c2558003044611c417790670ec21dac3a186b7015a04fc86783a9080a0a7414d826f0bea03e477b82d513d1088e25f822305af0c1c3d142238956107c1f482d5153627bc103c1eb0ab104fe83387611e06076c30b912f04aa04fa0fec4bf0e32052639e9070827f0c3c18391c50ce617d42c18d37001e087c27082f506c201cc6ba409381260f7c1ad4011812a000c09f82d1002212ac23890670ed61adc1778323034e12ac23881db0c360bbc498841f07d203c448f401185a20c8c25f84ab083e0fa48388a5d0ebe1dac0678eff0d6e48845088011155a3dc449d413f812a12ac001814908e2076c83386170c361d8478182d1027e07f420f83e905aa29840fd89ae83fb12ac83387611e0604f20a4c41f097e12ac8e084d5222e14fc3b08f0305a221745718307059619cc0a486708387186c22540d380e6045a04ac003012a3e845a284710956107c26787630db21d9435a87610e721c043af874b1dfe07f44af836d0212488c7b982e106360b5c57c80b90f4600ec5a58a3509720c642c980d301f204ec04980e5040e0fbc131848d139a114430b91b081a70424238812d00f2070c4e6826d030a45e406981e304462cb20e1c2631e0902560018095097e12ac20f81c308e20bbc2678943052344643af41c392b2070c5794095800612fc255841f012a11c417784cf0ebe3bec1fc8923019e00ec14884b906320f1447e82d3126609e43079160878b09b40c2840f2361025620f84bf09562564447832d1ec241c41f484d11ec6185c3af876114f202e42d98eff0e0237fc8ad8a2f020604142c9917b138e098c607809515750f0e6ef8a9a876729ac7b88928875f04dc91143ab926646944ab439d819a020604080e885df0cb41b6423f85422ce2033c2db00cd07f64af8a7f00962d1204bca7f0096257a033cb1b244625f2025c32906d9000e0018c9d0006019c02583ab047e000c0258067012e0eac25f82ef060a244c0fe82a114710bbe25f804b00ce000c04b83ab01fe0bbc23b84a905420fcc0fe839c875702ec31981fb052b0b5421940ff86460c844b740bb8c660cbc188815f04f24494607848f202a0074088814f227a03fc00b829d03e20a4a04bc003012e16147af85bd01a1025e00181eb015a09ac033804b017603c404b40bb83d602b4135869f012e07ac056831504d6087c068857709e60d4c000832f0c66464417f82950ca6195423e9008812f0b4416a82cb15523c4c4db407b863a0c844a3406780962554001804b098201ec04b8eff00cd01ee26086330176161459b81fb23de2cbc4e18477054206b43af87650b66007c39a823506ca2c8c210856500f60eba05dcb35238602ec5158035193a3c0c1d540bb966a017405d402380462bba033c75f00cd0eb68e1922315dd0eae01c8b3685df0b2c582423f85962c320fec75f0ed63bfc35b8097013a244c7b88a1c827f04f4558411f810e03a2069c1851dde0ae4081813f0ab502ae1978f928097000c0fe823f023e02ac0018c9d0095034618a80ad04d63c5c1bb85a68097107c3b586b7064a0b443b08f030e861ce43af8efb009603440d3860f05aa488447b891d04da12fc344800f0b66034c053842d0a99069e910890c81a31d8478180bd097e0aaa025c0cf09560c54056826b1e2e03441a983770b0646a41d5804b224a15340a683b303260932025c26b06a602b4107804b034e12ac49c8e6708ee0bbc83c834b12690eae49f83a985aa0584483439d85960e4e132890e86ef0c540f580ad09450d4e0f5825685570b2c4878353129d08fe001823f05550d7e79c82a112ad08fe08f80ab1286000c3af87611df61ce43a18c9d12be3ce4193868912ae000c2d9823512a60d2c7208f39083e12ac11f82ef1222164c1bb83eb012612341adcdd7041d0bbe18c80ad04d63c5c107858301f2161a11fc0030b6608d472080cf1e72107c27b8291224a0c440f580ad04d6128c061411f8006047c0fecc9d20e208fc23b8177883e135a08fc0ab0956000c3b087650ed63c0c35a86b7023e107c09e82d50c6607f407884f902ee48842c982650646178c48485b31dd505de47b82bf02ed07f631981fb120d07de15f916282ef0b44486411f8eca1ad43b08f030156000c20f8633023e257407889110b2607ec47e82630bc6179c2d98565046a254a08fcddf1c1a2444185805d126502ae26090710156130425580030ebe)) (q (ReplayFast.packedGroup 6 0x26a102c26704be26820f6c1ed1b2907f670c879e838f16e40a341c3823236aa0d3c62d02a106661978185006646520cbcd3d0172442203dc4b300f506561358f1681d7105420983d906ea054a04dcf15099a026c0754179895e0d2c2c18351088105de74c8ec9073e33e209ec4c7058104ee20282f9054501ee12c831f09b5019e18a84e4802303fc011914500ce0044001817708e204f403d82cb161614644a3402380ce0044001813b08e20d040118954827b0eb44aa413b960e0b1c56840f3895a46a2033c06704f20c4407f80030c5a08cc0ba8073022e3eb4007913d0c120542033c067095200440e38b2e80cf004409d8003002203fc0bc806701a21d843a1875f1dfe12e4908813d07ca03ca0bcc011032a000c008806701a21d7c77f8179032e24dc19c8966832f03443af8eff01fe0044845813c832b12b48e182d115a9019e0338b3082f325b49088b34827b48440258a7481ff04f4008800316ce2cdc4b780ff086e0db209ec13d0022000c0ca8176821711c425f83270c36042c241905a82ef05e4598413d827a065c238801102ee0c8c0cc81a70872076c66086170b72249416a82bf1201069e08482ef21ae0b542dc835d042e47b20ccc01105a224dc08481bd1f7e435c77f86170b721c4c52c809d05aa03c40fd898a82ef11c425f8955021206f417790d70dbe120c2d985b90d66113c0bb8a74832f00440018b3112d20c8c008800305a22b442038b5d08ee06b46bb81db0b72040c30b8c0f151504ee09d8954832b004423884bf032a120c25481970216251a0cbc10d1609065617780d10522251a0bcc2cb160d04f600884bf000604f424184ad23922d9408481bd08e2435c36f85b30b721acc547844f02ef0d941ab413d802204f423882ef01a225b43b08f0312aa0c8c0e791a902d7173c660413d8022000c5b28969065a2cc410d81cf243e0b2c545826714762c1c8c989dc82171c4408581c282770b4449b406785a22b4202dc2c715e500f60a9813a802312ac0018011007a016c38a8f03027a1c6439e806701d611ac0bb40678956034432e897a80b7000c008803d00ce12ac0b584bd01a21d7c3b08eff1e06484402d91450d3a065479a90b72371016e255841f027a0aac845805a82d705e4335869d1e6a05aa0bcc1790596059c0cb908b05ae13044a5419785ca088a0cac2d1034d05e6524809d12f5016e48d859700b505ae168816b228a28442cb8a5c82d729242cb8a9a80cf00f400880030776019c1dd84ab1a9a05ac38a87191e061cf432e817882d70b440b59071098225ec0b3892882d712ac3b08f0302d605e609e897a82d71d84781875f1dfe12ac83184d9020604f457182331631019e25584bd08e2134c3af8eff24221d84781874305aa0b4403382d70129019e09e806681a312f422d4067920e019c49f40c184ca242a033c31500cd02ce12a9052812b0b2c4a7400d801a002c059854c80cf09a44ba403d802200f48a28066807b019c01e80110956000c1888095097a11c426987611e06034413c82330c5a05d40bd80731f5a453414f82bf0bea03042c7866c81a312ac068409592b228bc29e8b4280cf0044255803d00ce12f423884d30ec21d0c04a80f380061a7478a8de70bea18342d585771eb204641d5847106da042418d8db70c861a5204ac4ab00ce12f423884d30ec23c0c01e8011012a422c068c0f3032e377c911891080cf00f400880031576256451784c101a22d0c0338331083e41c43b286b505a6271c09f8a790ada16cc34e90c8827f033c13681851de903462608280817b039c0f0403d807a02f400180ad23ba00442558067097a134c3b08f03228a03cc09f81eb066609ac1bb80d11e2608c4279909a827f12ac09f92230b1e19b42fa8149859a066447e40bd807a004400180671a9a12ac05e82c7027f2994025894280cf2bcc25583af12b100f6008866500ce1ca403381ab00220cc4332830f04f20bfc0f6803d046605d414d90c3032a054a01ec1ab015a0cc4332830f04f20bfc0f690d102d600f46ba8f53218606542ab8153217e1a6a060ca7d00962572033c0671a9a0042033c0110006019c31680ad012a1a7425c83d7041e3d6400a855722a5025625580950179019e0338aba817b24cc0258a54812b12ac25e847109a61d84781809500960a0453e4095a31a2572033c9590662130406082811685004600880950956000c05e806681c70c141818a1680cf0c94033836d0596254205ec011012a12ac00180e3027e05e40a484bd08e2134c3af87611dfe3c0c9088279065e0c4480a80bd0972053c8ff915d22c5052613c8a4b242a0524255833d12fa450413089f11f5e0d34081820916ad05e607184ab02f212f423884d30ebe1dac77f86b7242207f20bcc4ab14962a7416e9215060a096420f8484827f000c04a8011095605e409f41fd923a165c49740e3895607f425e847109a61d7c77f921101c60812134c27902c20a6c89f8cbc81c706ac071420583fa12ac0bcc4bd08e2134c3af8eff242205e20fec2d115ca06ac16a89f0835702b413781611e2608140f6815300fe06246a241498e321cf41508b70827f0b445724011812a12ac0a4847120ce1dac35b8323027e004491084ab08e2076c30d82ef121d004604a8149095611c4833876b0d6e0c8c910801104f2025409f81490956) (ReplayFast.packedGroup 6 0xf2403a811681e318b41988657079a14b40d385c302f60d8a023c1a101e2021c023847d07960f34369851703c1011e85781191a2e36c46dc8cc3025600a46da80df0c8e193469f80271b7a0d54023417981ce05e4138800d216e00245b4817f00b2094431584cb05d606340f085170031063636985571e7a002c03981fe82f309c40048b69001a42dc078808701e2063428b81791e4506360f086d3079605e623e817882ff42bc08c8db11b720e9c6614179a15e04646e0416f94f62d1c0f481b282032ccc20e8b2881e32b2457f82c3165101c613785ac801b0024006851f0b4e037c1b5400d8012003413784e300e2024a054c2d305aa2af2038c26b04de084c054819b1a7a00540388226815308440bf409382de2722006c5ad0013002421e800c805702a4848400d812643ac00480f1020209bc0b080ad041e00346f38f1501fa095c2cd802b00ee01fc0c68d4482030024078826f015a0402049c0f10012024c3318728823b08140bc409381e200241d0809312b60b544824093801203c4307831704f20a742d782110b0604741d08093001202b407882d513ea268426381ed0f061534167839d13a9024e0498b4882f329ec12e89c881e305e40fd8abd001203c414a41fb82f200240788c14829b033c0a6824c82f305e48ba8c1502f305e44ad824502f305e40fd8093966629ec00480ad041e03e42dc8e4721ae1ec408181090e721d0c5a0863320f22cec0498b2883f705e411a832d098e16e41608e4705a2435c16c87b3020604243838ae122e607ea0bcc179048e2d220bcc2470449024e049847902f108d61688a5e844b0b4457441fb84be08da0b6ceff02da0acc8168189017202841ea801683ef1324278417f81ce332a0b7c2d11359043606784c903ed03ae12d8d3a80c7145c0b7922a8013002451882810012256c0bf806315ea2d2487a86e30f6a1b743a18739020e12e48ff85831c8e29ec08690d7168216cc11a80cf16762ca439980931665018e0bf80090502256c0048b490972089425c91ff0b06002459d8b49098e198c53d825b03d216e40fd8b41099208ec17382cd0e6e1d0459980631e0e024c7d880b901d62ca20fdc10921ad05fe0048abd052a00241408b4912b60abc0048abd16920024319817f14f607ec16989c882ff0cb412d81e91c8e16e43d990d70e0e040c0bf42d7859a0a92157c95b157a2d040de86e30f6a0cb459d840d0c2e0b4c4e481fb1c8e29ea140d145050212d43318319015e0a94156c4cd07a20abc1fe428180122af41408295858e2bd2140c0090cd63cc416e41f787a21ccc2528429029904161e88104836b183c13c803303ed04168a184c90e6616c40da837b020903de00e849901ed075626584b50cc60f4480b85b122860dec050902f035210a40ea415f899a033c8ab410581423fd2004c00912320ab452782cb020a288a004c3190972198c1568009054a02bc1fb92210e263bec14089810a020b34817859912f2130c38890f90d121a1c4a6892b0b66185c0fd80cf0932241407b82d3003a057c49e428189720c641fb92210e263bfc152866320be0a0416690af22b62de2140c4b906320a9433182cd06320fdc91087131dfe417c77d80af054a0c145bc828120d238748ad902d0c2e16cc08180b9085a3c6c8bd818f13da054c1698ae0801300244b582ad00122dac18284b9098e027416582c10e262c245468eff1df6033c8ad90691c3a040c30b85b322f6089414a42ad817e0ab2166c0af07a201f420042ad855a00241658b08855b02fc16f42aba05e05420aec59f02b9026e0f48597205245a2004c00901360b2c511409b8012026c5278919020b12e40828a03044a0b44509422584f2183c10b9162820b131c191825f1c8e16e416087b321ae0b643838103021208dc8b98a4681370f6c34e91451e2a36fc5098919148217d402c80fb064212bc1568a4680130b84112918324421c4c38a8eff1df61ce416680090209024e257809b08f20aac24680928013391c00442cd85962c7a155c41d08610416165894c8013164c87a905f22b640b48348879162e040c082861720f22c4400482d685231074231422585220b841fb8319097209942c9830507b6198c91087150e021d0c11282790c1e47fc11d912501760a7403180f922c605540b28fb122d200740f4857912560aac54a4225844a0916168893c844b0b841fb92210e2e1ad438a87390e263bec1488633088609942c982e5044a07ec17f82d315d238742d9824505990bfe77f859313ea279c408915b205a007c082837113aa0026004809a85cb0b8416882a2855712bc2649111094a144c155429185c20fdc18c82650b260c1433192210e261c5477f8701052209e430781e7053a0cbc0aa916903d22a8449581bd15310a4617083f724421c4c77d8eff060a0a444c08979127a43e426182d31256241406783c48523417c1408b7915c240b405c829085c30f6c01842df8d3a0b766df8f5885af2bfc87a8b5a859b2b8411a8ac885572d6c09e8a8485030a0454c42a394be284c574830502790a465bc84c70d0e456c70e8617020616cc169917b13d90a0609e8b7884c30be413e824e848b107412242318cea44da111c5b904be3a1a0b6c2f902d9086e38282df0e150826198919880db0cc47a98d7500da1a6a04dc41d21b500c634e90510062)))) (q (q (q (ReplayFast.packedGroup 6 0x198c221806f057a0624050815280df3eb4076806f22f2078c23f85471aa500a6011802f06524514001804b20be12a477f86e30e261ed40148255011e0b2c8a08a1e811f0fe459f4029a28a12e40018471004600bc194905f097a042402584830dbe1acc22783650db23db425491ff01fe166419a8443023208e4307831301360a9405780f9005204b43288079037e03a4047829303ca0d744e2409b8c2e19ac2218da700a6180423f86511f3e0e046d182a50eee143407c8fff038a04b2017c4b9228a183c8ff85830626000c011804108e200bc13c829d02aa05fc04d891502f224720bfc95702f2257a017c023097a042c165802e8217250c085895e805f243c017895082e30ca4221804b0212120c7b686171aea483c7a94029865212f4025810920be120c68a8da10dbe3bfc7b686d90d661d7c096844f09ae00a40df838f201505b621e801082d711942b940a181423652016c4b70a0202bc28e40038022000c011802d02d605c412f8329062212dc7a582a5015e03f40b685010a4207b4817858302a617c4066837516de41fc3bd8b7b02f312a40fa416d815e12dc12f832907a214041fe902f0b060d642d485f1085e19a45b7907f07ea12a4266816c82e3127412084c102e205b42548a3f005e2dc20b8c2db0b72049486b416d84be07d47dc8305149505ae0b58b43095a0ca409b81f51aee488c5a2810304662bca0b5c4c104822d1472387b50e7a08fa016c02d12f6256412f831f02e617c2016c959093a090448b9215005e25f2001c003005a198c0434075895a12a44ba402da24a0c441528501010e01d41a784a1005a18bc22c40878622021a0a8c5b90a35043e2c8830d038d0416058821c8167132433184b503aa041204cc4c91d5501d625b82cd0a02199485284608083097c12d8910804701d448f8a550642008c52e809906d9008e03a891f14aa008c19084c10166298c05780eb14c212b40e7857504aa099c0a1899702de02e408f804081d712dc331831905ad02ce03a8023123e12dc190866501662984256921f13f203061668636816701d448f84f914b6062c5294075802201d405980eb018213040a8846b0082043c23b8a77152e0c842ba817082a31304075922309a61d84781815102d605b407981738b0614020b6ca7f065a0bbc0b78a7882d729f453782d50356268a0a8c4c109a61dac35b87611e0605ac0a8830701e63ee401a85cf0bb6445c503416b94fa027450240c181d6248c496892f124e0c1c0a581cf08ee05ac02a40b386220a9407e84b71e96198c24e823923fe02cc0b684a908ee03020b6c4b714ee27fc04e8713059a3bfc9088a928183130424e922309a61d7c3b586b702f209e411880c114fe027450340c1865a05b2059c923125e249c485814b018201f625f84a9081101d60088f4b0622199412082a501fa03ac03a80b3008201f408740b38982488c269875f0ec23bfc7818173016608cc6698175020601cc26c807702a300d44fe40b38982134c3b586b70ec23c0c9118a6502a20c8418380f305aa47141f98583133217d4059417394fa05cc106407586220a9407e82411e96248c16589210466334c0ba862d00e601dc03a417982a229920b7c1ad219a3f5a075c4ad01d5055e13284a91f71054604e89fa822f12a455c406d8c5a01b2087c47108ee2a4a078c4ff003903ae2548a96815312b42548adc813312a452d40938cbe0c240f4832905161442038c309065201c203ac4b7015e14041ac82aa80c708a4125400d80ea018c1358a7b12b62af40048b47061600342c18093169216e40a384b116750036280800c81271994031800d0162024a031c0df001203ac34f8075157a28c404c826d1392055c5a38591001a03940738063033a02a42d985d107a2104c7ea8e1b008a0ff2075c09902be0032054ce211c3e08f478f81a48133003403a8abd12b628c453d81e904e206840048b470b220c2c1ed825501ca039c06f80a9202e12ec266869f169216e464f86ff1e0e146c68683a7013102a600484b70a023e9c2f7407581e201d4168893d054601d41688a5f001a0024573893d142612dc057832104aa487c7a884cd0a0217bc24087131f4e3bfc82e901680e307a42c8865f00e20a1c0fc80ea812718dc25b82ac810f12dc16b407b896e0b32038c65f1c0a0a247db8202801b003412a800900e22b9c5698abd15d212cc04385fe80e301d400680090d3e02a412a809304de01c45b48ca519460b445188b3314f62d245a3807b0612377c0f4832b03f901ee518816f1665011e013807a801b03940064027804e0dbc0bb4027872e0e8c1d28ce8801b0034023856f03a2009c080c3310c5a46540a8400d801a03c61378046810f163c573407b99fe33da006c00d00eb09b4023c0a90125003612a8179001a0e040048027008e13345188b331e622af408082090612385a023c2d115ce284c569807b14bd009e60a9174801b09c40048027010e0032013cb59146e2a145a7807b16510036087800d00122da41388179008e0cc4316807503120724078864d004e0a9c0d0868301be05fc0bd8e67022e0a0c0c68533034d06361b18509031a14e47ff87750ef240c47e6861f0bd6358469a8df31a0d063668181271b0105fe31683310b860aec176827f02fe14cc0a8417f87623d3c113407583c20af415c851704fe) (ReplayFast.packedGroup 6 0xb444ab404b80720014001804b02da24e2025c011009603ac168895c8097012c1688958809700c423882d102fd00e60028003006225040838005006225dc2548005000600c44a0801101d6025c4be4005800a012c0598011095a0cb41b6802300a20c2c54980391e0605cc33940b3800a012c19680b3019504b623b816e8197008c00880cb01d60b4453e40cb80460b4453c40b380460db416884a914ed012e002803100460b4453f40058096001400180cb095a0bbc0598307028a2ae2065c30b095a0bbc059c011095a14042c186731e06357401c8142800b012c1948003002214042c180b3095a00c40028ac0816700c402880ca8097012c2608003025a05240b882d1000600441fc825f05821ed416c873d22520a8405c80b315b905c61688ad902db12a40a24149825a00440a180eb167a477c0a2c47703e9050e59c813702f104b608485428097000c0258011015e00c40a182d115ca04b45754143802202bc0188b4b168a04b6331807b041d012e018812d05a2012c56f412d80622cfc025c4a90095041e4c1805112ed03069118aa48063041c01840bf8666199425b810a806300c401180c1063e0044001812d017e24fc256921f00822432096c0c10062008c00180bf0982004418f825f025a3eec19b87131dfe050c05c84b7015e0dac3378500825b0044020c4b70c6e02c402040bf817e0042060c031004619940088003126602fc55f84ad00962aec266862b00f618dc060410b862a036413581eb1e8a0ada018c2d100610266254833b084e11b421a4031806218ac2658011050a042c04c80c1896e02bc28080410bde0a947d391ce813300c400884b70cca0302018c1370062477c04c8011050a134c3af87611dfe3c0c25b80af099a140402085ef0b0618dc1528fa70602082433991cd12b9042e00884b5063202bc1528011050a01062f791ad0081041e0af801081e3036c04240d3858e2bda068c0b10b4a0c5c0ca409785a2025a065c2d1167d031e77f8efb0b8a40b40cb8e1c804f11ac01340b789da066204ac321012900c605f8030816b09ac1bb40ab84d60d4a050c02314bd000e1428002813f027c0f64099897a13044ac4095865a0ca453f408784ca099c4c24081967e45fc5a2407d8142079a03ac229049d01be192833680cf15240dc81bb1c3500be332833304f6019a00fc01f005e19941428003066609ec008806780ce0c3c0f5826b01620294037821f094604b400b402f803e0044142800304d60c3c0f580b1043e16742518f13014a127434f84b70c6e159c0178153059211fc0659125016a03c4329819307d900d6660905b1fae43646bb402f814a00a405781530196020200fc011005e00a403e8075095a021c07e8f4b0622007c1428003006a0cbc13c9015029e02ac14e81f1002e063c6b881751ea6040c83a869f0c2e00cc0a281af1f7e05944ca850b139900d625684c1006a03441508b0e806b1d7c3b08eff1e0600d451092111431021e16583ae80eb01f401480fd005e3d2c188801f20fe01d41428003065e09e480a814f01560a740f88017031e35c40ba8f53020641d434f8617006605140d78fbf02ca27da03ac07524462bdc0438b1280fb0a140018f4b005203f40528099002d01d625491df05962c4a017c02901f2007c03a8311050a000c04a80b700fa05243b087431e0600d4017891712220b2c77b82d5121e17d447b832f04f20afc80a829d02ca00ca05bc285000602ec05b89110596243a05bc0350f521eac39e86b7193a031c1af4095805203f400f8075050a000c4ae891b12ea09941828477012a01f41f98323063a260c4a7823301a605d204ac285000602ec04a407d82be485200fc01f00210126842802c803f12d405b828500060c4c30782b10b3206d41208663005203f403e801f00920b2c0438b15143e2c3c0ae81bc810f0c8426084a905420db43b582fb1441012609b804915e62bc457c84a905dd012628392230dc612a43da8b390e222cfa00fcf4b224a00740438f4b0596007c58a8a1f013a0124389401f898212a423b82a11c161d7c3b580b90d6e455404e8017144e0df400f40878982021c5788af9054201243af40878982041c2838eff0ebe0a8459f816d21ad01f6043810b05960c94487895112920e4c03e416d8b660f441bc84c900c210620aecf010139042e085895882930a840688970818f0c94910409981960262052c1f1018e0292096c0cb04c103b606784fc816f13a4275815c815709e405580a180020a7204dc24d0492152c114408fa3c642a203ccf4b05ed01be13581eb061e3ff2020c665099a41ba017c035122900a618882a48007000c0118029005e0104037804b095a12a416a82cb13d206ac589406f80ea03443b0876b0e861adc16a830f02ce0b2c4ba890704d2253a020c4710022110c05b863723be03e402580d112ae05fc3b087431dee17d40208233241e05d2020c149128500be0b680298006008c014802f0652417c77f875f0e26012c19d84ad23be165c521402f80ea010406887610ed63c0c35b91b7122200d44ae4029805208ec011802f0652451400180ff08e2012c82f817109523bfc37182f50e261ed4037825500f2450487c8a4480f343e459f406f847603e4084832920be1b7c36c812d00f212e48ff83130c1e09e414e852b0b3200cc00782390462)) (q (ReplayFast.packedGroup 6 0xd940768385072239420b4c1b1034209dc3d78e22808b0584022408986f602220acc307061a03ea09cc00900ce00e2031c3330272018a0abd125035104ee18882790662334c31c841106c20aec2ab813b0afe01cc0cd8555000e0a720a5c035045904f673c85cd1cf504ee1218360826f006413840ed9cde08bc72b40e782860b1c0e840e58296028c195808681b308d402540c785a204da04ac2d105960782015c30f003200ac0b4813b0431022e168815680cf0b2c0e7405180720b54068404f86520802022c30f04fa182414e401984de00640b982d501c50066006809f061e002407380df01ca09bc1358241003e00648788f4b054a12dc81782110b3a054c0458049009e151c89381a4803f1a7c266806c8033006400f80450ee60904004826f04d6014485b804e808b09bc02283bd01b101460738066803f0064120800d0012039c137826b003e0f2469e820b02ea06bc027401f84820034004826f04d609542b0801f041642dc02782d50072028c0438171018e16e42c7877f0bc1013e06980ed01a2032c183813c803f158400c8241001a002406f826f04d6095469e8f570826036403985b308fa08cc04a801f0e261dfc027803902e2163c2f0404f866e0b5418380d0803f3bfc063905f03150066006824104f2002407380df01ca09bc1358245009e014400c8d3d082605f42a5910b0ae5006613c801f041600640ac8f53219e08ec2b981d705690146059816f012e0144183823c841705d434f401f84160844107860b0d3e007a06cc0e701be1e6c1e583c701b2148c82442459e9600b2120c26f03f508ee17590e082fb08ec1bf817d068d08fe08c912d08560b1211ec387072908ee1bf823b07360e0c679423b99d20e3c74741f983f2028c1948172844b0894133826301f508e611c80fb04be07c211cc25b04ca028a04dc1d3013508de34f811d1d0d08d6168816e846300240854149826e0b8c0a442298a4e0a72113c4e9228d06d60ea8479036903f607e8028844b034c13280ea800f059400342138596045a107c4e32011083614b852f0baa177477440bf85da4432017c02f017d000e00190bc823b000c08e400d80060032004c0030011081600190ae8407000c1fb41ff8006468a0fec00316d107ee00190ea83f3000c84e41f580062c5a0f8c003140507b60018a9e83cf000c21141e580062db20f1c00314d907860018aae83b7000c58441d580062bfa0e8c00315e9073e0018b1c8393000c58f41c780062d7a0ddc00312e506d60018b10835b000c59d41a780062a520ccc00316e5065e0018b74832b000c523419380062d520c7c003168106360018b768317000c5bc417f800625920bcc003129905de001893c82e7000c4ad417180062cca0b7c003165105b60018a1282af000c569414980062b6a0a2c00315c1050e0018abc826f000c573412d80062ba208bc0031445042e0018a4c820f000c48c40ff800628f207dc003146103de0018a4081e7000c4d640ed80062682075c0031321038e001890481a7000c4e440d1800627ca065c00313e9030600189e68173000c4ef40b380062752054c0031531028e0018a7a8133000c4bf409780062d62043c00316910206001898080ef000c5be407180062a8202dc003149d01560018b5a80a3000c5a7404b80062b22023c003150900e60018b46806b199c334801c806304bc0384027808e009c018817707363a82018c3a723e9008e18a80770146086200fc003003206944ea40118962487a002d18d08a9000e002801f006203fc001801108e211dc23d8ad901da2b12008c01f000a00e40088fbb0152008c0018035097e0c8c0ed8cc107e6185c2d982cb04aa021c1478a09243e2ac201ac0110046001400f80348023007c0028039015200c407f80af096e000c0088015065e160c0258023000a007c83387611e0603cc49f92231561012e011801f0062117201cc03101fe000c0688023000a007c01a83230072012c254893924421c4c0758eff24222b62025c023060a0c8c25f826507e500e601880ff00060344002801f121a283c25482ef01d6284201ac0311282285c071815715bd008e002801f00462afc2568031158203fc0018ab908ee00d47dd80b2806b2ae423b803101fe12dc0088933065e0302011c005003e045c00f8005006203fc4998ac105de03ac55d400585a2001401880ff000600e409b4005800a0c2c02580550b060014028803101fe000c2c880af145a005618a8194800b0054002803101fe016c07580d2802b001401880ff002a012c01880ff065a008c8ef8b3d025a2d0a011c03101fe008c0758136804700c407f802301d62ce2011c03101fe02bc025832d096e000c254803519823f5c0c885b3017213bc011401592ba03ac4ac400580960b1c002894305de12a45784005809600c407f84b70006001459e89570212100c05790d7084216cc59284ef019e0dcc01140058886012c00f803101fe000c254800505de17d44ae85af0632167c2cc82a505a600cc00a88fd1f5a3bba025c04b00a200c459f404b806203fc25b80af1696083c07c8f3901d617bc5a2834908e22cfc25482a11fca020201cc0ed1c81008e81780f6802302ac000810a800b03ec04c4003800a000c01182d11245000e01c80050006012c0088097127224cc23b8307016705cc02a409780a2) (ReplayFast.packedGroup 6 0x16b40fe8e84803b395472f80b719c1006604a80e6802f09f4304808e8023005c66380110256376200bc0111bb204940948d8b1ad601a479d80111bb204a46b581251b1603bc00c801d0782376c1da8dd50a76007c3978135026601a402180231cce04c439887790eae005c1a4819d054e09e414e852d20e6404439585770042378c37784dd0bd243ec0db8168803300646e9401f803e041400e4019803e067400e80f101b603846a18d1b07c600641b88dd48033017c00c80f4803f110c078401d8022376400e8dd5017a067200ec19d0022376401880931ba6411c6ed4011803a01546ea80111bb60674205872a803b350c00f80111bb6013c6e980551baa0ee46638065033a00740484065803e01546ea83b9198e00440e28dda80ab013c6e9819d00220d9402a8067010a028403e80111bb60194062872a80cb00446ed8afd0e3e3df429d801f1b8a019408d407d8022376c03e87771e562bf4050c0d51a3501f60d080110f42376a033c04f00220d9402a84431ba606746ed80671a86017c7fb8dc880cf007c22180111bb614ec06a8d1b15fa1c7c7be8104809f007c0088ddb077e331c09181271b1635ac027847d1f2d013e0ce80e90bae35046ee401f8022376c00f8cc70142067200fc0111bb6067407680c31ba6375423385290bae377200ec3e31a36049c0988d6a80331cfc09040118ca23792006c71323a1002e00580f7003e002400581ed00fa02642cb87131dfe3bec90880de8017013c258801f00fa002c004801903fa00743d3870302760034008801f00fa0c1413c825500cd01f600f800b009e006412a823101fe12c4118858f020e0c84226401f803203ec00480390032002c00481fd009e12c418686730f4e1c0c006801104f2095400f80a300cf0cbc1889015029e01f200fc173001a0c4400c800b001207f402784b1061a19cc3d387030a2205543d287450022043c13c8087000e0a7407c829a802300440b98011059605e2008c25500320034027800b026e052400f800900ce0ca4008401f801207f40f48329025e00e40b8865f0962043c18686730366021c3cf87a502aa1c2c3a282730622007c14e800701f303e42fa8ef7031d052609b804f001207ec13681ed0146000c0084137803208c407d8321001603fc12a820081ef0024136805081bf391c0c6800700ed002e00680df096e02bc00480190a0217bc8178fa70b52002c2bd83d50079013e00680090032013c0cc80f7035a06ec06f850b0212091427e81e4809f04dc1368255009d04ee001921e809f00240cc81a7035a06ec02781c68103062c04091b500e104de0d682d5018100862a9802082430e040f3411b87023e52082c38106cd03d61c08368808f159402340ed8732011a06ec473008d030e1c68046817b0e2c02340b78712011a050c3a7008d024e1d1804680170334005408b8032041200ac0ad0029022627d80b680d7006412b4049825e024a005c00b0091013601a834480630e5c023402785a205da003cc9d0012001c0268038800f00c400380250062000c01380070082097c100808a8063009c003862b028600c420881ad0bfa358c3d287a70e8a1cec02081710b1e0a44023847d1f7a015c1db842901b60482018c00701cd009e01381730472028c07d80090072001c0188142804f001c013805985a205b2013c003000e002450a802700b2096419b80090e2a3c0c174814880b30024026c007018d009e003802585a2028200ec11b03fa0d0c0e34007800e132c3158c9d004e1a6c17982eb0536007411c8161023900763158027082e132c34d82eb000e0bcc14f864b227a0a6c8f982f5082232740049125004a011c6f68029009a00742c085ad0032058488280ed011208aa026c41106f2119407a8514804f001c892802721ca06a2013cc9d099601b40fd401f801200e432f80fb02b2377c0f4879f036643143854007800e04ec00f80258c56437411f9078803f001c23e862b218e055a003cc9d224a132c0b580270352001c09b81650276007c6a380bd0da6060c2d8401f82ca02f481c86d300a9001e315816b004e17042dd85550cae44940d480590d1e001c00f8533009a351c06181df210e44c403580251ae9030e0048166803f00242c180dd003e33441ee80c281bb04ec8d040c38012007c08e80d10182034c0fc83e0800f00240038166804f18ac0b58059224a132c332869b08220bcc013864d23f607ec0048165197a030c06f817d01b1009e89286570c220a646e680c3004e137c0fd80dd08ca44c20b5c059224a132c31586650c9619440b7869b08220bcc17582f523f6478c06184df02d632f4004808f0ad6001c2c0817d80f616b20b7c009224a06a42b78167803e07ea02cd1250c56016412882f305d606a48f190a0827b11e4023405380a6111c2228da8822b367c02984491cb90366106852f027a14bc2e885d71cfd02ce298812b23cd009e01383cd008d025e08c82051b4901561e4817d008d012e1a58046807b0c4401e404782de036402a8009012e04540bf83210096064c82f82d51dfe02cc389813f008d012e08a80d900aa0b4409d804a808f059c02340d98012025c183817f0596075426380d905aa09e405984870582011a079c0f305aa0b4c0a140f381a60b4407940ed834a070407641158596075207ac4cb00e6067c07a8114834b))) (q (q (ReplayFast.packedGroup 6 0xb400180230012042c08381f1032a0fec82f402d803e422c0048213005a0814017850b010a13140c6402f804600b4109801f0016002404c8591012e057c2d6402d993a007a011c265042608e4112813f003f0004007801f044a08e41328107042e016200fc0090d3e002c00f80090d3e006e05784b70016004473e80090a0217bc7368fa70ba23a1a00bc5d3028d004600d8019003600442a880170ade00d40e980090002008c003807d0472061c19980810b5a16a405281f300f1008e0088551002e07342b7800b015a01ac05f82f5008a013200dc0170022061400d82390016074c0118ce1001200c40c485510ade00d409181271b5635f403d8fac8047005c0088185003608e40c481d300160024328869f000e08ac7d680b28037005c00881890aa215bc01a81cd0016002418a80ad00d60ffc10e82f5054a0d3c03d8fad0b85005e07980110aa2002c00480170d8e48cc0cd8d3d218609e4119869f00360e74056855c802f00740088551062207ec00b8279065e478c0a5401d80ba3534000401b80221544005811d0ae6148c00e4011804600bc016800b0022038429b80db00360c5401d8070805f00dc008402383f6006e008802f006e001c08c802d03b2020c03f800b0012038418a802307fe006c0ad8040805f00440ec856f005a0004019806a805b004401780530086020c2b8800b005a406403382bd011a08e43248e5f1cee02f4736402d802200bc0298043010615c40058055022218cc01680612361015602980430022002c004907500aa0bac19782a500610156008802f00a6010c04185710ade002c037802d01b6026a016c00b001200b401840378c5a0cc400380370579014e021802f0ad615bc0058001000e015411c833300c63d9400c4043802200bc32280430c96194403f856b0ae215bc00580090d3e001c04682050232014c11c80630506029c199808900ad014e00582a900a607d202bc6450c96194400483590be60a3402f90d500ad0226008802f0c8a010c004869f000e046410286510ad615c42b782ed05f2022484c80188113002c0318239055206d46d0404380120af434f8331000e00de15c827f1fe500be0fd8011005e140425b80af0012147c11385a90ae615e41e083fc805f002c004808f02ea03ca008c00b001200bc0218089002209d468881751e96023a008c09100860224112800900a200bc0058011006e03ac07180d31d0a142c3228d128123010c0448225001201442c1851f0b5a16a405784b707a60ff43d7801101c6034c060832107c10226021802f001602b429b8089023a02440ba90b70ca200cc115822100d502460218089001602b429b8315005e01c603880e5023a002402885610016160c2a382370122003c22685b90962069a048c0a302e605440434089830200ba021c02f0086081c02180ad00160c54017856f0066087c6a2800902021a7c2a38089014605cc04385430b72048c686408980121a7c00580250446003a021c02f001607740448043000e18b40ba82bd02f63b62021c00b00121a7c01880af096e010c28b85ee811300bc005856f01120532017c001000e00bc03e811d0472351400c407d8232002c02a8651016500be000802f0102147c03e40818002001c08c820500120204045c50103f902066e08cc30ca204ac6da402f801200540178215016a1bc203ec00b0012089c1ac8062806f0024068858f0b2202e404580ea8023002c01b807d002100de0df803680fb068c0dc8cce80e300cc10f406f8c4e4652033c00b1f5e0bc48bb405b801201a40c7400f801e0b54065400f80ee00040378071001e020477f871300ce165c0d5805a801f0004007806680df080c067825300b6487c2588196800307ec00080090d3d010e057800b048a00a408f839d0b19000603e80430162140431b806f00f60bf4000806a80df002c102811900aa36cc2ea85dd1b8636ec2a380ab03b24032021c043010e01f400580090a0201bc85280a304724612037c0cf001602bc08f824501cd015600582050385010e03e82cb00ee056403781790392045c263805503c609642cb80430e2607dc102405580de01dc00582650a16487c6218205094e02bc02a407d80de01dc048807d0126045c0ed84b3243d024e165807d80ee02440ac81d100fa05c2048c091001600240738161061e02b405581632342101203ec07d1c19024604882cb03b5024604882cb0032058412f80ab03c50246037820100ef00240328009027201dc04c84c7001e06340cc80910212109c23786df21ae1acc2d9844f06ca104c24a80c9019a035a048d211037a021a047c69f044a007a042c32102ba050203ec79f1dfe0b2c04390f502e500ce0f7803306c101be0ff820302e5012e060804b017101a60d68143067200e2033c2d102590196063803880bf04f406e81e480a7014c08a405783fa36d202ad02f0219013e25881ba801b48441838eff0019010e80d806e801f1324319800f009e0dc483c847d0226044402b845f014e0324249803c801f18cc0048007062209e414e915f001e010c34f86550ca611f4690404f848a002c05d8009000e0c4413c86110d3e00c405681ab013e4414202811d07e237ec88d81cb2031010e319901906c2044c1f880a71b2900860f685970e263bfc010403183fa16b411c8e84804307b48da818c803f) (ReplayFast.packedGroup 4 0x8cc03981748023004c001801d015a007c3b9801700420474008800b00121a7c73e8e55073a011c0254013800602b400b8021023a007400d800b0012054c011802b0456004c3268d7d024e3382011c003015a006c01e84a70922005c010811d0012014400e800b007e056c00985f51bee008c03680e50d3e3c2c6958e6d1caa0f8c0b840238002001c08c402180060044005816120fa038400fc01d00060c3c0058009043a02fc1148404803b000c058801b001600a4122839d02a5006e04f8002802f0074001c0030b06002404540038006007c00d80cf0016002400b822706b2008425b8001205e0cbc03a4021815e000a00bc5010007007c00485ad00060044005803902e605c434f808702b212cc74280171dd9007e00d8011001600242e3815f0b5a036200dc01f000608e4051801b0042000c0b98007099a07a4194812f001200e42c881590cbe002c2d68171012e3834198862d04121e7c2d9821a804313340018007031e199400484b70a020f44252835900d203f4217401b8472002c004869f0035007e00180fa8037006c0184003805a000c00f80070046008401782050a1600ca010c00900420262017c01f000e008c0168003005e00ce027921e805f1644003809d0a161c4c38a810302121c04781823301523e0402481448047)) (q (ReplayFast.packedGroup 2 0x440a184c70146352c3d88f031ac606b2006c00700ee00440078307001a009416084c7004d00360088027000e003c00080110006464c0794007800e00440048064800f0044003802702e5001e00682d1000e004402d400d800e004c0088143028a003412f80f3027e0092009c019002300840fd80110026) (ReplayFast.packedGroup 1 0xe000403b80110006002c004800d02e6021c0a18315001e07ac1978efd1bfe005419f81910f3e0d3c002400f800e0034043807702e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28552 : (runProg 6 (evenMask 217) (s28552,get4 s28552 0) p28552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h56 h64 h72 h76 h78 h80 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4274,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,Z5425,Z1114,Z1114⟩,⟨(R Z1974 u104 104),Z6268,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2969 u60 60),(R Z7540 u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u72 Z174 72),Z4508,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1293 93),Z5542,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2297 45),(R (R Z6628 u64 64) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,Z7679,Z3209,Z3209⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5199 u79 79),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1500,Z5670,Z1500,Z1500⟩,⟨(R u113 Z2518 113),(R Z6868 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3528⟩,⟨⟨Z960,(R (R Z5306 u79 79) u112 112),Z960,Z960⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨Z2731,Z7278,Z2731,Z2731⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4326 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1146,Z5448,Z1146,Z1146⟩,⟨(R u56 Z2047 56),(R Z6420 u104 104),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3023 u60 60),(R Z7563 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4548 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1357 u92 92),(R Z5580 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2323 109),Z6684,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,Z7748,Z3317,Z3317⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5223 u79 79),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1556 29),Z5707,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),(R Z6951 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩,⟨⟨Z989,(R Z5335 u112 112),Z989,Z989⟩,⟨Z1834,Z6020,Z1834,Z1834⟩,⟨Z2778,Z7336,Z2778,Z2778⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4384,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,(R (R Z5489 u106 106) u112 112),Z1184,Z1184⟩,⟨Z2162,Z6488,Z2162,Z2162⟩,⟨(R u124 Z3080 124),Z7614,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4602 u112 112),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1412,(R Z5607 u96 96),Z1412,Z1412⟩,⟨(R u45 Z2386 45),Z6770,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3357,(R Z7781 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z747 u16 16),(R Z5246 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5738 u96 96) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z7082,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3707⟩,⟨⟨(R u28 Z1007 28),(R Z5363 u96 96),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1860,Z6108,Z1860,Z1860⟩,⟨(R u103 Z2830 103),(R Z7391 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4199 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4451 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1212,Z5519,Z1212,Z1212⟩,⟨Z2237,(R Z6568 u64 64),Z2237,Z2237⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7660 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4676 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1474 29),(R Z5638 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2497 49),(R Z6828 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3464,Z7825,Z3464,Z3464⟩⟩,⟨⟨Z920,(R Z5268 u79 79),Z920,Z920⟩,⟨(R Z1762 u106 106),(R Z5800 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2628,Z7164,Z2628,Z2628⟩,Z3759⟩,⟨⟨(R Z1039 u92 92),Z5388,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1936,Z6196,Z1936,Z1936⟩,⟨(R (R u56 Z2862 56) u64 64),Z7509,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,(R Z4231 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4280,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,Z5431,Z1121,Z1121⟩,⟨(R u103 Z2019 103),Z6284,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z2976 124),(R Z7544 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4518 u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u28 Z1311 28),(R Z5552 u106 106),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u45 Z2302 45),Z6644,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3235 u64 64),(R Z7687 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z519 12),(R Z5207 u79 79),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1505 29),(R Z5675 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,Z6876,Z2522,Z2522⟩,Z3555⟩,⟨⟨Z970,Z5317,Z970,Z970⟩,⟨Z1822,Z5980,Z1822,Z1822⟩,⟨Z2742,Z7307,Z2742,Z2742⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4343 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,(R Z5454 u96 96),Z1154,Z1154⟩,⟨(R u109 Z2121 109),Z6436,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3030 124),Z7572,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4556,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 Z1368 28),Z5589,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2330 45),Z6692,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,(R Z7758 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5229 u79 79),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1567 29),(R (R Z5712 u96 96) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),(R Z6970 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩,⟨⟨(R u28 Z994 28),Z5343,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1838,Z6036,Z1838,Z1838⟩,⟨(R Z2782 u120 120),Z7341,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4400,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,Z5497,Z1195,Z1195⟩,⟨Z2199,Z6536,Z2199,Z2199⟩,⟨(R u124 Z3086 124),(R Z7626 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4616,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u28 Z1418 28),(R Z5612 u112 112),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6798 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3375,(R Z7797 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5251 u79 79) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R (R Z5746 u96 96) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z7088,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3715⟩,⟨⟨Z1016,(R (R Z5368 u96 96) u112 112),Z1016,Z1016⟩,⟨(R Z1867 u104 104),Z6136,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2835 u120 120),Z7492,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4467,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1228,Z5523,Z1228,Z1228⟩,⟨Z2241,Z6580,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7664 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4702 u112 112),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1483 29),(R Z5646 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2506 113),Z6842,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z7833,Z3489,Z3489⟩⟩,⟨⟨Z926,(R Z5279 u79 79),Z926,Z926⟩,⟨(R Z1787 u39 39),(R Z5809 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2662 124),Z7202,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3763⟩,⟨⟨(R u29 Z1044 29),(R Z5401 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6212,Z1943,Z1943⟩,⟨Z2893,(R Z7523 u104 104),Z2893,Z2893⟩,(R (R Z4236 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4293 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,Z5437,Z1134,Z1134⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6372 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u124 Z2987 124),(R Z7551 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4530 u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u28 Z1323 28),Z5558,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2313 109),Z6660,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3247,Z7738,Z3247,Z3247⟩⟩,⟨⟨Z554,(R (R Z5211 u79 79) u96 96),Z554,Z554⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5688 u106 106) u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2526 49),Z6903,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3613⟩,⟨⟨Z980,(R Z5322 u112 112),Z980,Z980⟩,⟨Z1826,Z5993,Z1826,Z1826⟩,⟨(R u56 Z2749 56),(R Z7312 u104 104),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4352 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1160,(R (R Z5459 u96 96) u112 112),Z1160,Z1160⟩,⟨Z2144,Z6456,Z2144,Z2144⟩,⟨(R u124 Z3034 124),Z7588,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4568,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1400,Z5596,Z1400,Z1400⟩,⟨(R u45 Z2335 45),(R Z6708 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3331,(R Z7767 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5235 u79 79),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1592 93),(R Z5719 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),Z7002,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩,⟨⟨(R u28 Z998 28),Z5351,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1846,Z6064,Z1846,Z1846⟩,⟨(R Z2786 u120 120),(R Z7372 u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3882⟩⟩,⟨⟨⟨Z88,Z4420,Z88,Z88⟩,⟨Z1199,Z5508,Z1199,Z1199⟩,⟨Z2212,Z6544,Z2212,Z2212⟩,⟨(R u124 Z3095 124),Z7646,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4652 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5619,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R Z2457 u16 16),Z6809,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3385,(R Z7803 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5257 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,Z5759,Z1734,Z1734⟩,⟨(R u113 Z2605 113),(R Z7094 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3724⟩,⟨⟨Z1022,(R Z5375 u106 106),Z1022,Z1022⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6152,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2846 56),(R Z7500 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R (R Z4210 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4474,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1249 u96 96) u120 120),Z5531,(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R u12 Z2249 12),Z6596,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3181 u64 64),Z7668,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4708 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),(R (R Z5656 u96 96) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z6849,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,Z7846,Z3498,Z3498⟩⟩,⟨⟨Z932,(R (R Z5292 u79 79) u106 106),Z932,Z932⟩,⟨(R u103 Z1796 103),(R Z5842 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2674 124),Z7208,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3771⟩,⟨⟨(R u93 Z1082 93),Z5407,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,Z6228,Z1949,Z1949⟩,⟨(R u113 Z2933 113),(R Z7530 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4252 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1142,(R Z5443 u96 96),Z1142,Z1142⟩,⟨(R u103 Z2029 103),(R Z6400 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3012,Z7555,Z3012,Z3012⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4535 u96 96) u112 112),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1353,(R Z5572 u112 112),Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z6676,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,(R Z7742 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5217 u79 79) u112 112),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5696,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2530 49),Z6946,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3618⟩,⟨⟨Z984,Z5328,Z984,Z984⟩,⟨Z1830,Z6004,Z1830,Z1830⟩,⟨Z2768,Z7320,Z2768,Z2768⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4376,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,(R Z5474 u106 106),Z1172,Z1172⟩,⟨Z2157,Z6472,Z2157,Z2157⟩,⟨Z3044,Z7598,Z3044,Z3044⟩⟩,⟨⟨Z300,(R Z4595 u106 106),Z300,Z300⟩,⟨(R Z1408 u92 92),(R (R Z5601 u96 96) u106 106),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6752,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3341,(R Z7774 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z5240 u79 79) u106 106),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5732 u96 96) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7030 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3672⟩,⟨⟨(R u28 Z1003 28),(R Z5356 u106 106),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1853,Z6084,Z1853,Z1853⟩,⟨(R u56 Z2796 56),Z7383,(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4428 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1203,Z5512,Z1203,Z1203⟩,⟨Z2230,Z6560,Z2230,Z2230⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7654,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4668 u106 106),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1470 29),(R Z5632 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6821 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3434,(R Z7810 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z895,(R (R Z5262 u79 79) u96 96),Z895,Z895⟩,⟨Z1751,(R Z5781 u112 112),Z1751,Z1751⟩,⟨(R u113 Z2615 113),Z7138,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3739⟩,⟨⟨Z1031,Z5381,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6172,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2853 56),Z7505,(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4219 u79 79)⟩⟩,⟨⟨⟨Z141,(R Z4493 u112 112),Z141,Z141⟩,⟨(R u93 Z1281 93),(R Z5536 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2257 12),(R Z6612 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3205,Z7673,Z3205,Z3205⟩⟩,⟨⟨Z459,(R Z5194 u79 79),Z459,Z459⟩,⟨(R u93 Z1493 93),(R Z5662 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),(R Z6857 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩,⟨⟨Z941,(R (R Z5298 u79 79) u112 112),Z941,Z941⟩,⟨(R u103 Z1808 103),(R Z5856 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2713 113),Z7231,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3799⟩,⟨⟨Z1101,Z5418,Z1101,Z1101⟩,⟨Z1969,Z6253,Z1969,Z1969⟩,⟨Z2953,Z7534,Z2953,Z2953⟩,Z4262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4276,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1117,(R Z5426 u112 112),Z1117,Z1117⟩,⟨Z1975,Z6272,Z1975,Z1975⟩,⟨(R Z2970 u60 60),(R Z7541 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z179 72),Z4512,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1299 93),(R Z5544 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2298 45),Z6632,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,Z7680,Z3211,Z3211⟩⟩,⟨⟨Z512,(R Z5202 u79 79),Z512,Z512⟩,⟨(R u29 Z1501 29),Z5671,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3531⟩,⟨⟨Z962,(R Z5312 u79 79),Z962,Z962⟩,⟨Z1819,Z5960,Z1819,Z1819⟩,⟨Z2734,Z7284,Z2734,Z2734⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4330,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1147,(R Z5449 u112 112),Z1147,Z1147⟩,⟨(R (R Z2052 u8 8) u39 39),Z6424,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z3026 124),Z7568,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4550 u96 96),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1358,Z5586,Z1358,Z1358⟩,⟨(R u109 Z2325 109),(R Z6685 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,Z7751,Z3318,Z3318⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5224 u79 79) u96 96),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1557 29),(R Z5708 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2551 113),Z6952,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635⟩,⟨⟨(R u28 Z991 28),Z5338,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1835,Z6024,Z1835,Z1835⟩,⟨Z2779,Z7337,Z2779,Z2779⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4386,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1187,(R Z5492 u106 106),Z1187,Z1187⟩,⟨Z2189,(R Z6492 u64 64),Z2189,Z2189⟩,⟨(R u124 Z3081 124),(R Z7617 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4603 u112 112),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u28 Z1414 28),Z5608,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2394 45),Z6774,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3359,Z7789,Z3359,Z3359⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5247 u79 79) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5741 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z7083,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3708⟩,⟨⟨Z1008,(R Z5364 u96 96),Z1008,Z1008⟩,⟨Z1864,Z6116,Z1864,Z1864⟩,⟨Z2831,(R Z7394 u64 64),Z2831,Z2831⟩,(R Z4200 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4452 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u56 Z1214 56),Z5520,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2238,(R Z6572 u104 104),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7661 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z391 72),Z4687,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u29 Z1475 29),Z5641,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2498 49),Z6839,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3465,(R Z7826 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z922,(R Z5271 u79 79),Z922,Z922⟩,⟨(R Z1763 u106 106),(R Z5801 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2634 56),Z7165,(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3760⟩,⟨⟨(R Z1040 u92 92),Z5389,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1937,Z6200,Z1937,Z1937⟩,⟨(R (R u56 Z2864 56) u64 64),Z7510,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,(R Z4232 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4288 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1125,(R Z5432 u96 96),Z1125,Z1125⟩,⟨(R u103 Z2022 103),Z6288,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2979,(R (R Z7545 u64 64) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4527 u96 96) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1316,Z5553,Z1316,Z1316⟩,⟨(R u45 Z2303 45),Z6648,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3237,(R Z7733 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u12 Z522 12),(R Z5208 u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1507 29),Z5678,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),(R Z6877 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩,⟨⟨Z971,Z5318,Z971,Z971⟩,⟨Z1823,Z5984,Z1823,Z1823⟩,⟨Z2743,Z7308,Z2743,Z2743⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4347,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,(R Z5455 u96 96),Z1155,Z1155⟩,⟨(R u109 Z2122 109),Z6440,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3031 124),Z7573,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4563 u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u28 Z1369 28),(R Z5591 u106 106),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2331 45),Z6696,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,Z7761,Z3325,Z3325⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5230 u79 79) u112 112),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1568 29),(R Z5715 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2555 113),(R Z6981 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩,⟨⟨Z995,(R Z5345 u106 106),Z995,Z995⟩,⟨Z1839,Z6040,Z1839,Z1839⟩,⟨(R Z2783 u120 120),(R Z7342 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4403 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,Z5498,Z1196,Z1196⟩,⟨Z2206,(R Z6537 u104 104),Z2206,Z2206⟩,⟨(R u124 Z3089 124),Z7643,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4619,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5615,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2420 109),Z6800,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3378,(R Z7800 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5252 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5752 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z7089,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩,⟨⟨Z1018,(R Z5371 u96 96),Z1018,Z1018⟩,⟨(R Z1869 u104 104),(R Z6140 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2841 56),(R Z7493 u104 104),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4207 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4469 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u72 Z1230 72),Z5526,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2242,Z6584,Z2242,Z2242⟩,⟨Z3158,(R Z7665 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z406,(R Z4703 u112 112),Z406,Z406⟩,⟨(R u93 Z1484 93),Z5652,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z6843,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,Z7835,Z3491,Z3491⟩⟩,⟨⟨Z927,(R (R Z5280 u79 79) u112 112),Z927,Z927⟩,⟨(R Z1788 u39 39),(R Z5810 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2663 124),Z7203,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3764⟩,⟨⟨(R u93 Z1070 93),(R Z5402 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,Z6216,Z1945,Z1945⟩,⟨(R u49 Z2895 49),Z7524,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4247 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4294 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1136,(R Z5438 u112 112),Z1136,Z1136⟩,⟨(R (R u103 Z2026 103) u104 104),Z6377,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2990,Z7552,Z2990,Z2990⟩⟩,⟨⟨Z247,(R Z4531 u96 96),Z247,Z247⟩,⟨Z1341,(R Z5566 u106 106),Z1341,Z1341⟩,⟨(R u109 Z2314 109),Z6664,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3258,Z7739,Z3258,Z3258⟩⟩,⟨⟨Z558,(R Z5213 u79 79),Z558,Z558⟩,⟨(R u93 Z1533 93),(R Z5691 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2527 49),Z6918,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3614⟩,⟨⟨Z981,Z5325,Z981,Z981⟩,⟨Z1827,Z5996,Z1827,Z1827⟩,⟨(R u56 Z2750 56),Z7313,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4362,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1165,(R Z5462 u96 96),Z1165,Z1165⟩,⟨Z2150,Z6460,Z2150,Z2150⟩,⟨(R u124 Z3035 124),(R Z7589 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4571 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1403,Z5597,Z1403,Z1403⟩,⟨(R u45 Z2337 45),(R Z6712 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,(R Z7769 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5236 u79 79) u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5720 u96 96) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2574,(R (R Z7015 u64 64) u104 104),Z2574,Z2574⟩,Z3651⟩,⟨⟨Z999,(R Z5352 u96 96),Z999,Z999⟩,⟨Z1847,Z6068,Z1847,Z1847⟩,⟨Z2787,(R (R Z7376 u64 64) u104 104),Z2787,Z2787⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4422,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,Z5509,Z1200,Z1200⟩,⟨Z2223,Z6548,Z2223,Z2223⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7647,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4655 u106 106) u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5620 u112 112),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6812,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3386,(R Z7804 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5258 u79 79) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5760,Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z7100,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3733⟩,⟨⟨Z1025,Z5376,Z1025,Z1025⟩,⟨(R u109 Z1905 109),Z6156,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2847 56),Z7502,(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R (R Z4211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4476,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R Z5532 u96 96),Z1254,Z1254⟩,⟨(R u12 Z2251 12),(R Z6600 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3182 u64 64),Z7669,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4731,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1489 93),(R Z5657 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),Z6850,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7847 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z933,(R (R (R Z5293 u79 79) u106 106) u112 112),Z933,Z933⟩,⟨(R u103 Z1797 103),(R (R Z5845 u106 106) u112 112),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2677 u120 120),Z7209,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3774⟩,⟨⟨(R u93 Z1083 93),(R Z5410 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,(R Z6232 u64 64),Z1950,Z1950⟩,⟨Z2942,(R Z7531 u104 104),Z2942,Z2942⟩,Z4253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4310,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1143,Z5444,Z1143,Z1143⟩,⟨Z2041,Z6404,Z2041,Z2041⟩,⟨Z3018,(R Z7556 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4536 u96 96) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1354 u92 92),Z5575,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2319 109),Z6680,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R Z7745 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z562 u76 76),(R Z5220 u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1553,Z5697,Z1553,Z1553⟩,⟨(R u49 Z2531 49),Z6947,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3619⟩,⟨⟨Z985,Z5330,Z985,Z985⟩,⟨Z1831,Z6008,Z1831,Z1831⟩,⟨Z2769,Z7323,Z2769,Z2769⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4377 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1180,Z5475,Z1180,Z1180⟩,⟨Z2158,Z6476,Z2158,Z2158⟩,⟨Z3045,(R Z7605 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z314,(R Z4596 u106 106),Z314,Z314⟩,⟨(R Z1409 u92 92),(R Z5602 u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2382,(R Z6763 u64 64),Z2382,Z2382⟩,⟨Z3351,(R (R Z7775 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5241 u79 79),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z7039,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3675⟩,⟨⟨(R u28 Z1004 28),Z5357,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1854,Z6088,Z1854,Z1854⟩,⟨(R u103 Z2827 103),(R Z7387 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4192 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4430,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u56 Z1205 56),(R Z5514 u106 106),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2233,Z6564,Z2233,Z2233⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7655,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4671 u106 106),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1471 29),(R (R Z5633 u106 106) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2490 49),Z6822,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R (R Z7811 u64 64) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z906,(R (R (R Z5263 u79 79) u96 96) u112 112),Z906,Z906⟩,⟨(R Z1759 u106 106),(R Z5782 u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2616 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3741⟩,⟨⟨Z1034,(R Z5383 u106 106),Z1034,Z1034⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨(R u56 Z2856 56),Z7506,(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4495 u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1286 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2260 12),(R Z6616 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3206,Z7674,Z3206,Z3206⟩⟩,⟨⟨(R u12 Z475 12),(R Z5196 u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1495 93),Z5663,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),(R Z6858 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨Z957,(R Z5301 u79 79),Z957,Z957⟩,⟨(R u103 Z1809 103),Z5862,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2714 113),Z7233,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3800⟩,⟨⟨Z1107,Z5419,Z1107,Z1107⟩,⟨(R Z1971 u104 104),Z6256,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2963,Z7536,Z2963,Z2963⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4277,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1118,Z5429,Z1118,Z1118⟩,⟨(R Z1976 u104 104),Z6276,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2972 u60 60),(R Z7542 u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4513 u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1307,(R Z5546 u112 112),Z1307,Z1307⟩,⟨(R u45 Z2299 45),Z6636,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3232 u64 64),(R Z7681 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5203 u79 79) u112 112),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1502 29),(R Z5673 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2520 113),(R Z6873 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3536⟩,⟨⟨Z967,Z5314,Z967,Z967⟩,⟨Z1820,Z5964,Z1820,Z1820⟩,⟨(R u56 Z2736 56),Z7285,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4334,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5452,Z1148,Z1148⟩,⟨Z2083,Z6428,Z2083,Z2083⟩,⟨(R u124 Z3028 124),Z7569,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4551 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1359 u92 92),(R Z5587 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6687 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3319,Z7752,Z3319,Z3319⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5226 u79 79),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1565 29),(R (R Z5710 u96 96) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2552 113),Z6953,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨Z992,Z5339,Z992,Z992⟩,⟨Z1836,(R Z6028 u64 64),Z1836,Z1836⟩,⟨Z2780,Z7338,Z2780,Z2780⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4388,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1192,(R Z5493 u106 106),Z1192,Z1192⟩,⟨Z2197,Z6533,Z2197,Z2197⟩,⟨(R u124 Z3083 124),(R Z7622 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4604 u112 112),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u28 Z1415 28),(R Z5610 u106 106),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2395 45),Z6793,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3372,(R Z7790 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5248 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5742 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),Z7086,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3710⟩,⟨⟨(R u28 Z1009 28),(R (R Z5366 u96 96) u106 106),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R Z1865 u104 104),Z6120,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u103 Z2832 103),Z7489,(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4203 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4462,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 Z1216 56),(R Z5521 u96 96),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2239,Z6573,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7662 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4688,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1476 29),Z5642,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2502 49),(R Z6840 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3467,(R Z7829 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z924,(R (R Z5272 u79 79) u112 112),Z924,Z924⟩,⟨Z1765,Z5805,Z1765,Z1765⟩,⟨(R u56 Z2647 56),(R Z7166 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3761⟩,⟨⟨(R Z1041 u92 92),(R Z5397 u106 106),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1940,(R Z6204 u104 104),Z1940,Z1940⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7511 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,(R (R Z4234 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4290,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,Z5433,Z1128,Z1128⟩,⟨(R u103 Z2023 103),(R Z6292 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z2983 124),Z7546,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4528 u96 96) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1321 28),(R Z5554 u112 112),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2306 45),(R Z6652 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3242,Z7734,Z3242,Z3242⟩⟩,⟨⟨Z531,(R Z5209 u79 79),Z531,Z531⟩,⟨(R u29 Z1509 29),Z5679,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R Z6880 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨Z972,(R Z5320 u106 106),Z972,Z972⟩,⟨Z1824,Z5989,Z1824,Z1824⟩,⟨(R u56 Z2747 56),Z7310,(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4350 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1156,(R (R Z5457 u96 96) u106 106),Z1156,Z1156⟩,⟨(R u109 Z2128 109),Z6444,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3032 124),Z7576,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4564 u106 106),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u28 Z1370 28),Z5592,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2332 45),(R Z6700 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3326,(R Z7762 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5233 u79 79),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1569 29),(R Z5716 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2556 113),Z6994,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3645⟩,⟨⟨Z996,(R Z5347 u112 112),Z996,Z996⟩,⟨Z1840,Z6052,Z1840,Z1840⟩,⟨(R Z2784 u120 120),(R Z7361 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4404 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,(R Z5501 u112 112),Z1197,Z1197⟩,⟨Z2209,(R Z6540 u104 104),Z2209,Z2209⟩,⟨(R u124 Z3090 124),(R Z7644 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4620,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5616,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6805 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3382,(R Z7801 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5253 u79 79) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,(R Z5754 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2603 113),Z7091,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3719⟩,⟨⟨Z1019,(R Z5372 u96 96),Z1019,Z1019⟩,⟨(R Z1870 u104 104),Z6144,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2843 56),Z7494,(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z4208 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4470 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u72 Z1233 72),(R Z5527 u112 112),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2243,Z6588,Z2243,Z2243⟩,⟨(R Z3179 u64 64),(R (R Z7666 u64 64) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4704 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),(R Z5653 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R Z6847 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,(R Z7836 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z929,(R Z5283 u79 79),Z929,Z929⟩,⟨Z1789,(R (R Z5838 u106 106) u112 112),Z1789,Z1789⟩,⟨(R u124 Z2668 124),Z7206,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3765⟩,⟨⟨(R u93 Z1076 93),(R Z5403 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z6220,Z1947,Z1947⟩,⟨(R u113 Z2921 113),Z7525,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4248 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4295 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,Z5441,Z1139,Z1139⟩,⟨(R (R u103 Z2027 103) u104 104),Z6379,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2997 u106 106),Z7553,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z266,(R Z4532 u96 96),Z266,Z266⟩,⟨Z1342,(R (R Z5567 u106 106) u112 112),Z1342,Z1342⟩,⟨(R u109 Z2315 109),Z6668,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3259,(R Z7740 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5215 u79 79) u106 106),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5692 u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2528 49),Z6925,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩,⟨⟨Z982,Z5326,Z982,Z982⟩,⟨Z1828,(R Z6000 u104 104),Z1828,Z1828⟩,⟨Z2751,Z7314,Z2751,Z2751⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4367,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R Z5463 u96 96),Z1167,Z1167⟩,⟨Z2151,(R Z6464 u104 104),Z2151,Z2151⟩,⟨Z3038,Z7590,Z3038,Z3038⟩⟩,⟨⟨(R u78 Z291 78),Z4584,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1406,(R Z5598 u96 96),Z1406,Z1406⟩,⟨(R u109 Z2363 109),Z6726,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,(R Z7770 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5237 u79 79),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5723 u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2575,Z7028,Z2575,Z2575⟩,Z3656⟩,⟨⟨(R u28 Z1000 28),Z5353,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1848,(R Z6072 u104 104),Z1848,Z1848⟩,⟨(R u56 Z2791 56),Z7378,(R u56 Z2791 56),(R u56 Z2791 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4425 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,(R Z5510 u96 96),Z1201,Z1201⟩,⟨Z2224,Z6552,Z2224,Z2224⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7651 u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4656 u106 106) u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5623,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6817 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3430,(R (R Z7807 u64 64) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z883,(R (R Z5259 u79 79) u96 96),Z883,Z883⟩,⟨Z1736,(R Z5774 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z7111,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3735⟩,⟨⟨Z1027,(R Z5377 u112 112),Z1027,Z1027⟩,⟨(R u109 Z1906 109),Z6164,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2850 56),Z7503,(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R (R Z4212 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4480,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R Z5533 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2253,(R Z6604 u104 104),Z2253,Z2253⟩,⟨Z3195,Z7671,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),Z4732,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),(R (R Z5658 u96 96) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R Z6855 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R Z7848 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z934,(R (R Z5296 u79 79) u106 106),Z934,Z934⟩,⟨(R u103 Z1798 103),(R (R Z5846 u106 106) u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2682 49),Z7213,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩,⟨⟨Z1091,(R Z5411 u112 112),Z1091,Z1091⟩,⟨Z1956,Z6244,Z1956,Z1956⟩,⟨Z2946,Z7532,Z2946,Z2946⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4312,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1144,Z5445,Z1144,Z1144⟩,⟨(R u56 Z2042 56),Z6412,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3020 u60 60),Z7559,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4546 u96 96),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R Z1355 u92 92),Z5576,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2320 109),Z6681,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3291 124),(R Z7746 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5221 u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1554 29),(R Z5700 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),Z6949,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩,⟨⟨Z986,Z5331,Z986,Z986⟩,⟨Z1832,Z6012,Z1832,Z1832⟩,⟨Z2770,(R Z7331 u64 64),Z2770,Z2770⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4378 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,(R Z5476 u112 112),Z1181,Z1181⟩,⟨Z2159,Z6480,Z2159,Z2159⟩,⟨Z3051,(R Z7610 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z317,Z4599,Z317,Z317⟩,⟨(R Z1410 u92 92),(R (R Z5603 u96 96) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2383 45),Z6766,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,Z7776,Z3352,Z3352⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5242 u79 79) u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5736 u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z7054,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3677⟩,⟨⟨Z1005,(R Z5358 u112 112),Z1005,Z1005⟩,⟨Z1858,Z6092,Z1858,Z1858⟩,⟨Z2828,Z7389,Z2828,Z2828⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4445,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 Z1208 56),Z5515,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2235,(R Z6565 u64 64),Z2235,Z2235⟩,⟨Z3105,Z7658,Z3105,Z3105⟩⟩,⟨⟨(R u72 Z385 72),(R Z4672 u106 106),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u29 Z1472 29),(R Z5636 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2492 49),Z6824,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3462,(R (R Z7816 u64 64) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z907,(R (R Z5266 u79 79) u96 96),Z907,Z907⟩,⟨(R Z1760 u106 106),(R Z5796 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2617 113),Z7154,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩,⟨⟨(R Z1036 u92 92),Z5384,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1930,Z6188,Z1930,Z1930⟩,⟨(R u56 Z2859 56),Z7507,(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R (R Z4227 u79 79) u106 106)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4496 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5540 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 Z2276 124),(R Z6620 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3207,(R Z7677 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z5197 u79 79) u96 96),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1497 93),Z5666,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3512⟩,⟨⟨Z958,(R Z5302 u79 79),Z958,Z958⟩,⟨Z1811,(R Z5868 u112 112),Z1811,Z1811⟩,⟨(R u113 Z2719 113),(R Z7237 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3823⟩,⟨⟨Z1108,(R Z5420 u96 96),Z1108,Z1108⟩,⟨(R Z1972 u104 104),Z6260,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2965,(R Z7538 u64 64),Z2965,Z2965⟩,(R Z4270 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4278,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,Z5430,Z1119,Z1119⟩,⟨(R u103 Z2015 103),Z6280,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z2973 124),(R Z7543 u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4514 u96 96),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u28 Z1309 28),Z5549,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u45 Z2301 45),Z6640,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3234 u64 64),(R Z7684 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z518 12),(R Z5206 u79 79),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1504 29),Z5674,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2521 113),Z6875,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3540⟩,⟨⟨Z968,(R Z5316 u96 96),Z968,Z968⟩,⟨Z1821,Z5968,Z1821,Z1821⟩,⟨(R u56 Z2737 56),(R Z7286 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3842⟩⟩,⟨⟨⟨Z35,Z4336,Z35,Z35⟩,⟨Z1151,Z5453,Z1151,Z1151⟩,⟨(R u45 Z2084 45),Z6432,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3029 124),Z7571,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4552 u96 96),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1360,Z5588,Z1360,Z1360⟩,⟨Z2329,(R Z6688 u64 64),Z2329,Z2329⟩,⟨Z3320,(R Z7753 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5228 u79 79) u106 106),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1566 29),(R Z5711 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2553 113),(R Z6958 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨Z993,Z5342,Z993,Z993⟩,⟨Z1837,Z6032,Z1837,Z1837⟩,⟨(R Z2781 u120 120),Z7340,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4396 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R Z5494 u112 112),Z1193,Z1193⟩,⟨Z2198,Z6535,Z2198,Z2198⟩,⟨(R u124 Z3084 124),Z7625,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4614,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5611,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 Z2398 45),Z6794,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3373,(R Z7795 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5249 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5745 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7087 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3712⟩,⟨⟨Z1012,(R Z5367 u96 96),Z1012,Z1012⟩,⟨(R Z1866 u104 104),Z6132,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u103 Z2833 103),Z7491,(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4204 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 Z1219 56),Z5522,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2240,Z6576,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7663 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4692,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1477 29),(R Z5645 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),Z6841,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,(R Z7831 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z925,(R (R Z5278 u79 79) u106 106),Z925,Z925⟩,⟨(R Z1786 u39 39),Z5806,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2652 u60 60),(R Z7187 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3762⟩,⟨⟨Z1042,(R (R Z5398 u106 106) u112 112),Z1042,Z1042⟩,⟨Z1941,Z6208,Z1941,Z1941⟩,⟨(R (R u56 Z2866 56) u64 64),Z7522,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩,(R (R Z4235 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4292,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R Z5436 u106 106),Z1133,Z1133⟩,⟨(R (R u103 Z2024 103) u104 104),Z6368,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u124 Z2985 124),Z7550,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4529 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1322 28),Z5557,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2312 45),Z6656,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3246,Z7735,Z3246,Z3246⟩⟩,⟨⟨Z538,(R Z5210 u79 79),Z538,Z538⟩,⟨(R u93 Z1531 93),(R Z5687 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R Z6882 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3596⟩,⟨⟨Z979,Z5321,Z979,Z979⟩,⟨Z1825,Z5992,Z1825,Z1825⟩,⟨(R u56 Z2748 56),Z7311,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4351 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R Z5458 u96 96),Z1158,Z1158⟩,⟨(R Z2133 u106 106),(R Z6448 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3033 124),(R Z7577 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4565,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1380,(R Z5593 u112 112),Z1380,Z1380⟩,⟨(R u45 Z2334 45),Z6704,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3327,(R Z7765 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5234 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),(R (R Z5718 u96 96) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),(R Z7000 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩,⟨⟨(R u28 Z997 28),Z5350,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1843,Z6056,Z1843,Z1843⟩,⟨Z2785,(R Z7369 u64 64),Z2785,Z2785⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4415,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1198,(R Z5502 u112 112),Z1198,Z1198⟩,⟨Z2211,Z6541,Z2211,Z2211⟩,⟨(R u124 Z3092 124),Z7645,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4651 u106 106),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u28 Z1424 28),(R Z5618 u106 106),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R Z2456 u64 64),Z6806,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3384,(R (R Z7802 u64 64) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5256 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,(R Z5756 u112 112),Z1733,Z1733⟩,⟨(R u113 Z2604 113),Z7093,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3722⟩,⟨⟨Z1021,Z5373,Z1021,Z1021⟩,⟨(R u45 Z1879 45),Z6148,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2844 56),Z7495,(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R (R Z4209 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4472 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z1239 72),Z5530,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u12 Z2246 12),Z6592,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3180 u64 64),Z7667,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4707 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R Z5654 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R Z6848 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,Z7844,Z3495,Z3495⟩⟩,⟨⟨Z931,(R Z5284 u79 79),Z931,Z931⟩,⟨(R Z1791 u39 39),(R Z5841 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2669 124),(R Z7207 u104 104),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3767⟩,⟨⟨(R u93 Z1077 93),Z5406,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6224,Z1948,Z1948⟩,⟨(R u113 Z2928 113),Z7529,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4251 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4296 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,Z5442,Z1140,Z1140⟩,⟨(R (R u103 Z2028 103) u104 104),Z6380,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2999,Z7554,Z2999,Z2999⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4534 u96 96) u112 112),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1350,(R Z5570 u106 106),Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R Z6672 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3260,(R Z7741 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z5216 u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1535 93),(R Z5693 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),Z6927,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3617⟩,⟨⟨Z983,Z5327,Z983,Z983⟩,⟨Z1829,Z6001,Z1829,Z1829⟩,⟨Z2754,Z7316,Z2754,Z2754⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4372,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1170,(R Z5468 u112 112),Z1170,Z1170⟩,⟨Z2156,Z6468,Z2156,Z2156⟩,⟨Z3043,(R Z7596 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u78 Z293 78),Z4588,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1407 u92 92),(R Z5599 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6730 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3339,(R Z7773 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5238 u79 79),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5724 u96 96),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),Z7029,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3671⟩,⟨⟨Z1002,Z5354,Z1002,Z1002⟩,⟨Z1852,Z6080,Z1852,Z1852⟩,⟨(R u56 Z2794 56),(R Z7382 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4426 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1202,Z5511,Z1202,Z1202⟩,⟨Z2225,Z6556,Z2225,Z2225⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7653,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4667 u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1468 29),Z5624,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6819,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3432,(R Z7808 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z894,(R (R (R Z5261 u79 79) u96 96) u106 106),Z894,Z894⟩,⟨Z1737,Z5778,Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R Z7136 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3737⟩,⟨⟨Z1028,Z5380,Z1028,Z1028⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6168 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2852 56),(R Z7504 u104 104),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4492,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1278,(R (R Z5535 u96 96) u106 106),Z1278,Z1278⟩,⟨(R u12 Z2255 12),(R Z6608 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3199,(R Z7672 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z455 u77 77),(R Z5193 u79 79),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1492 93),(R Z5661 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),(R Z6856 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3503⟩,⟨⟨Z936,(R (R Z5297 u79 79) u106 106),Z936,Z936⟩,⟨Z1799,(R Z5855 u112 112),Z1799,Z1799⟩,⟨(R u113 Z2708 113),(R Z7214 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩,⟨⟨Z1095,Z5417,Z1095,Z1095⟩,⟨Z1967,Z6248,Z1967,Z1967⟩,⟨Z2952,Z7533,Z2952,Z2952⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4314,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1145,(R Z5447 u106 106),Z1145,Z1145⟩,⟨(R u56 Z2044 56),Z6416,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3021 u60 60),(R Z7560 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4547 u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1356 u92 92),(R Z5579 u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2322 109),Z6683,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7747 u64 64) u104 104),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u12 Z567 12),(R Z5222 u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1555 29),(R Z5701 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),Z6950,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩,⟨⟨Z988,Z5334,Z988,Z988⟩,⟨Z1833,Z6016,Z1833,Z1833⟩,⟨Z2777,Z7334,Z2777,Z2777⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4380 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1183,(R Z5488 u106 106),Z1183,Z1183⟩,⟨Z2161,Z6484,Z2161,Z2161⟩,⟨(R u124 Z3079 124),(R (R Z7611 u64 64) u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4600,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1411 u92 92),(R Z5606 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2385 45),Z6767,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3353,Z7777,Z3353,Z3353⟩⟩,⟨⟨(R Z746 u16 16),(R Z5245 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5737 u96 96) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z7063,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3689⟩,⟨⟨(R u28 Z1006 28),Z5361,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1859,(R Z6100 u64 64),Z1859,Z1859⟩,⟨(R u103 Z2829 103),Z7390,(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4450 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 Z1210 56),(R Z5516 u112 112),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2236,(R Z6567 u64 64),Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7659 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4675 u112 112),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u29 Z1473 29),(R Z5637 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2493 49),Z6826,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3463,(R (R Z7817 u64 64) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z908,(R (R Z5267 u79 79) u96 96),Z908,Z908⟩,⟨Z1761,(R (R Z5797 u106 106) u112 112),Z1761,Z1761⟩,⟨Z2626,(R Z7157 u64 64),Z2626,Z2626⟩,Z3758⟩,⟨⟨(R Z1037 u92 92),(R Z5385 u112 112),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1931,Z6193,Z1931,Z1931⟩,⟨(R (R u56 Z2861 56) u64 64),Z7508,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(R Z4230 u79 79)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4507,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1292 93),(R Z5541 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6624 u104 104),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3208,Z7678,Z3208,Z3208⟩⟩,⟨⟨(R u78 Z502 78),(R Z5198 u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5667 u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2517 113),Z6863,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3527⟩,⟨⟨Z959,(R (R Z5305 u79 79) u112 112),Z959,Z959⟩,⟨Z1815,(R Z5922 u104 104),Z1815,Z1815⟩,⟨(R u113 Z2720 113),(R Z7277 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3826⟩,⟨⟨Z1111,(R Z5424 u106 106),Z1111,Z1111⟩,⟨(R Z1973 u104 104),(R Z6264 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2967 u60 60),(R Z7539 u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4273⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28552 ok28552)
