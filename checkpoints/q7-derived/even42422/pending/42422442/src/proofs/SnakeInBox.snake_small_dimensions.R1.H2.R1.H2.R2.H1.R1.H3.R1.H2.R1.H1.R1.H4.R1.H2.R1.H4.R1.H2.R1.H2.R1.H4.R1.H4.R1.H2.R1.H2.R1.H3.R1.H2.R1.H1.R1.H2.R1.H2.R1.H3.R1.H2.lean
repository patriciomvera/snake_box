import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 936857585956028486) (lf 57349)) (node (lf 8707709976289488486540) (lf 131948912312387) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1080973869248675912) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 7674584201973245181964) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13490004103) (lf 3293529) (lf 1107993268392230980) (lf 13490004103)) (node (lf 134702859460773) (lf 1117004869317263404) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610133) (lf 1130517864806744072) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347153) (lf 936849887092932664) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5838659603) (lf 107213926957100) (lf 5838659603) (lf 5838659603)) (node (lf 8389140541) (lf 1135002771931267118) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 137999715860516) (lf 1810525) (lf 1810525)) (node (lf 13798732086116386258998) (lf 1153055654958497812) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12282290311) (lf 6442975267) (lf 12282290311) (lf 12282290311)) (node (lf 127008023044231) (lf 9298059833138968330294) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 140754334384208) (lf 1892455) (lf 1892455)) (node (lf 1720444884832141374) (lf 8781587017975575740452) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1204363) (lf 3408175) (lf 130853695766616) (lf 1204363)) (node (lf 131404458762415) (lf 138555109433468) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747527) (lf 9298122895628379537484) (lf 7449747527) (lf 7449747527)) (node (lf 8855504637150434525356) (lf 738671712278970388) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3020005381) (lf 3228003) (lf 1153052359779008582) (lf 3020005381)) (node (lf 93696104730988573316399126) (lf 9298239971626505338924) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653250196) (lf 1130533258238197772) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662547) (lf 1107994369514717254) (lf 16443662547) (lf 16443662547))) (node (node (lf 1515671) (lf 1135002771931029550) (lf 1515671) (lf 1515671)) (node (lf 516151) (lf 954862082686713908) (lf 516151) (lf 516151)) (node (lf 1585320401323098192) (lf 1130537658029604902) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310323383) (lf 828759098526203926) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11879620745) (lf 139646432993344) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 1135007169977778230) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 140754334629998) (lf 16040911015) (lf 16040911015)) (node (lf 141304358969585) (lf 140749300875302) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 1153029269094957112) (lf 10000343173)) (node (lf 16174686381) (lf 9297942734051098345516) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 1117024663211212884) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 1107967981235650582) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18253709320) (lf 3424627) (lf 9076870070726705397868) (lf 18253709320)) (node (lf 171528109367350) (lf 819750796135940142) (lf 171528109367350) (lf 171528109367350)) (node (lf 135804653068439) (lf 1130494775867523092) (lf 135804653068439) (lf 135804653068439)) (node (lf 13724904574675183108148) (lf 6124994653782087483412) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 19193643030) (lf 136351521988660) (lf 19193643030) (lf 19193643030)) (node (lf 565315) (lf 8855355988668131672116) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1130517868027969592) (lf 1876163) (lf 1876163)) (node (lf 141303956283577) (lf 8560181045397803286550) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3154485291) (lf 954875282128011340) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 1080976068271767616) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016103) (lf 7305658325498614562824) (lf 16712016103) (lf 16712016103)) (node (lf 3350935) (lf 8781541983078813581350) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 7674737355146901635140) (lf 4765048839)) (node (lf 31339638464533) (lf 9297978762848117375020) (lf 31339638464533) (lf 31339638464533)) (node (lf 7718215763) (lf 1144046255204073568) (lf 7718215763) (lf 7718215763)) (node (lf 1657386792662171752) (lf 1044926382545371174) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182981059645083369476) (lf 3441021) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417835) (lf 7896125293534955274286) (lf 417835) (lf 417835)) (node (lf 1549291054346960968) (lf 1130511268676403222) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 139104664330421) (lf 1098975076034707476) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11611185285) (lf 1080971125167358006) (lf 11611185285) (lf 11611185285)) (node (lf 112713432342661) (lf 1117024661063729204) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1130537660042870852) (lf 7047258149) (lf 7047258149)) (node (lf 2056427) (lf 936845490522816548) (lf 2056427) (lf 2056427))) (node (node (lf 11068532865973856059404) (lf 136353670258772) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1053954476615417994) (lf 16643784768) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 8707754990291166740488) (lf 15906726091) (lf 15906726091)) (node (lf 3490065) (lf 891813893100847160) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 286727) (lf 3326245) (lf 1071965574777389126) (lf 286727)) (node (lf 61027123585063) (lf 16644595808) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724033677) (lf 1117024662405906504) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091621) (lf 140749300662284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1646729) (lf 3440987) (lf 1153051260133146692) (lf 1646729)) (node (lf 9002857885867424759956) (lf 9298113870836938735660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 1130533257969762312) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314353) (lf 140749837549624) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10256777044238822162438) (lf 94564442988588) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 9372026949020989390894) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1130537657895387172) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538391) (lf 7674584207470803320854) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8486322024707295297670) (lf 131952334995520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 8855355989767643299894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 138005084799064) (lf 7047274535) (lf 7047274535)) (node (lf 141304358953151) (lf 1044925280483475492) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 140753059053672) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 139654620758083) (lf 131403384971407) (lf 131403384971407)) (node (lf 183625824469066) (lf 1135019264605683788) (lf 183625824469066) (lf 183625824469066)) (node (lf 1957999) (lf 891794099609845780) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 3178857) (lf 1107999865461997648) (lf 13758472331)) (node (lf 135801968418967) (lf 810743594733699118) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 137998776778774) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 1071971070053826640) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416360585) (lf 107214463828020) (lf 12416360585) (lf 12416360585)) (node (lf 1040447) (lf 136351521964084) (lf 1040447) (lf 1040447)) (node (lf 193520556769360) (lf 138001864065092) (lf 193520556769360) (lf 193520556769360)) (node (lf 9372063017957968363702) (lf 96767090294806) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15637717129) (lf 963880284506996808) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745221) (lf 1135043457754038326) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 1152998479547695112) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304291885304) (lf 7305793449980110340134) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 8707800052675719594040) (lf 11074117765)) (node (lf 7717969971) (lf 7527082324569524437036) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192777) (lf 1144050659022061652) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 828752500919566372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 149538950184968) (lf 3342709) (lf 149538950184968) (lf 149538950184968)) (node (lf 136901614297269) (lf 9371765740242601426990) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553951382) (lf 1130512368053829652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641320629) (lf 1153011674492731412) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 107214598045750) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 954862083492184116) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1130534360702631992) (lf 1892547) (lf 1892547)) (node (lf 9445854497302812360888) (lf 1153030366324899862) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745468587) (lf 112163273048140) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 963886874261880896) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835899593) (lf 7305739390291907379208) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 936839987864404006) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 8781541999571487998020) (lf 13355786375)) (node (lf 93089501971846011145191444) (lf 954857684640202796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 1135043461646352496) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792527921232) (lf 140748629590054) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14295408787) (lf 3359103) (lf 14295408787) (lf 14295408787)) (node (lf 1548459) (lf 9371864819434403758126) (lf 1548459) (lf 1548459)) (node (lf 1558312547454173258) (lf 1130531059885998102) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 9298276040563618382004) (lf 9002839851673342902292) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 99517413499013) (lf 1135007169977540662) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 9372080995515052818484) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1130517868967493702) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050675216444) (lf 7674674287159932289060) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 130304007577771) (lf 1135023667417153620) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 1135039055815114816) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 936823495189987336) (lf 1941613) (lf 1941613)) (node (lf 3195157) (lf 1062950678941237304) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1044949474571255888) (lf 1138821)) (node (lf 1360147564766552102) (lf 139646433230883) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 121509793800333) (lf 7896161338824648720460) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 882782498684698636) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476770955) (lf 3375457) (lf 8781587036667273412678) (lf 11476770955)) (node (lf 31339772796967) (lf 1117010366875484204) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 140754333794312) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 1044942875219787844) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429642887) (lf 1144008874291871788) (lf 14429642887) (lf 14429642887)) (node (lf 16980091053) (lf 819754092523339828) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1130504672680280102) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672183) (lf 7674593214670058078230) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15637733541) (lf 16644333632) (lf 15637733541) (lf 15637733541)) (node (lf 48933166964805) (lf 8855392018564662329398) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 1130534363923857512) (lf 7986798631) (lf 7986798631)) (node (lf 140204310388927) (lf 828759099599945766) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 1108016362028974190) (lf 2483101701)) (node (lf 8781505959783715651750) (lf 6641611587432091074604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223437) (lf 9372026965513663807564) (lf 6510223437) (lf 6510223437)) (node (lf 7584210991) (lf 747680011045355542) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758734477) (lf 3342697) (lf 1153055658985029712) (lf 13758734477)) (node (lf 9076653869361651925158) (lf 8855247898978539700270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 138001058480184) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 17181032536) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1548437) (lf 918833290969448500) (lf 1548437) (lf 1548437)) (node (lf 139650796011694) (lf 900818887963639860) (lf 139650796011694) (lf 139650796011694)) (node (lf 827427) (lf 138004279984232) (lf 827427) (lf 827427)) (node (lf 9372058511608756486326) (lf 1098975076168925206) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15637880969) (lf 1080973874818842696) (lf 15637880969) (lf 15637880969)) (node (lf 48933703852041) (lf 109957605818432) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282160193960349040712) (lf 1153002877594271752) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162371) (lf 8707745999584586399782) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 140749837107256) (lf 13221798021)) (node (lf 12282388627) (lf 8855247897879028072492) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 1135024762163822678) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374702) (lf 90169483657252) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12013707411) (lf 3277175) (lf 12013707411) (lf 12013707411)) (node (lf 1515701) (lf 95663954591790) (lf 1515701) (lf 1515701)) (node (lf 53332287348821) (lf 1130534358286712852) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028069) (lf 8560036929110215540756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1466531) (lf 954863187500105782) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 891820486613844036) (lf 1925283) (lf 1925283)) (node (lf 1153058410180968632) (lf 9076861016248450646038) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 15772016811) (lf 136353132675139) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249731208) (lf 1135023662652096576) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712081641) (lf 7305793433487435923464) (lf 16712081641) (lf 16712081641)) (node (lf 3260681) (lf 9002947947960004640806) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 936856480538820676) (lf 11208417415)) (node (lf 134702591025331) (lf 136350985093164) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929188018558074372242) (lf 1130484879457419272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363561) (lf 114361021612112) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1745045) (lf 3473791) (lf 1745045) (lf 1745045)) (node (lf 2056383) (lf 9298113871936450363438) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1130538756467507222) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 1153029266679037972) (lf 2023543) (lf 2023543))) (node (node (lf 56628540203047) (lf 109964249595968) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 100062001102902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1130534361642156102) (lf 15638241477) (lf 15638241477)) (node (lf 141304224719069) (lf 1153029267752779812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 130304007577765) (lf 117660831187030) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 1144052852273938496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 1062924286098604040) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277079) (lf 891820490170613828) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1107999869354557520) (lf 1138823)) (node (lf 105015240155303) (lf 136355548889155) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 9371900864724097204300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 140746884317196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 909820592747806859) (lf 3514795) (lf 1107994367903858758) (lf 909820592747806859)) (node (lf 65424767508503) (lf 136350985355308) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 138000521592844) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986913395) (lf 108861181329478) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237141) (lf 95668451147822) (lf 1237141) (lf 1237141)) (node (lf 4362592303) (lf 819754094670823476) (lf 4362592303) (lf 4362592303)) (node (lf 2072797) (lf 137999850078246) (lf 2072797) (lf 2072797)) (node (lf 140204310421719) (lf 8781397859094644441110) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12416508041) (lf 138549404860480) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874311) (lf 1117010367546572854) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1130534364192292972) (lf 15638257863) (lf 15638257863)) (node (lf 9445881521099197104318) (lf 96768164036646) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 7305793459875714990136) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 7895990184446622285868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663625) (lf 8855401042256591503444) (lf 663625) (lf 663625)) (node (lf 8523735087) (lf 936831195395260438) (lf 8523735087) (lf 8523735087))) (node (node (lf 95667109314694) (lf 3375473) (lf 140753863868504) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 819750793988456494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 138005219229814) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329169461) (lf 1108016359747272814) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14832279693) (lf 98962489499700) (lf 14832279693) (lf 14832279693)) (node (lf 175926223028284) (lf 9371846808334429126708) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 138005219508342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956300009) (lf 7305793441184017317910) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1044936279761125512) (lf 1135017068199903304) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614661) (lf 1144024264971190336) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803303) (lf 7231862342004387381256) (lf 136905372803303) (lf 136905372803303)) (node (lf 3252619) (lf 7674737338654227218470) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1153051259327840312) (lf 2617319431)) (node (lf 1482805) (lf 7527091331768779194412) (lf 1482805) (lf 1482805)) (node (lf 16107839688) (lf 9372026971011221946454) (lf 16107839688) (lf 16107839688)) (node (lf 62129856946281) (lf 882796795959738406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 1144009971319963694) (lf 516157) (lf 516157)) (node (lf 12691792317210438565960) (lf 1130493676490096662) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905641205941) (lf 96766956077076) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10773348923200854310916) (lf 100066497658934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 1080962874132398132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 107760394633284) (lf 1876069) (lf 1876069)) (node (lf 1007731) (lf 7674593222366639472676) (lf 1007731) (lf 1007731))) (node (node (lf 59926403915789) (lf 116559172075604) (lf 59926403915789) (lf 59926403915789)) (node (lf 614411) (lf 136353803845696) (lf 614411) (lf 614411)) (node (lf 1925227) (lf 1153029265873731592) (lf 1925227) (lf 1925227)) (node (lf 3293453) (lf 140748629147686) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1153035866970128452) (lf 1122313)) (node (lf 101716973625493) (lf 1117002670293975084) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076869) (lf 138000521560072) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507191877809) (lf 135251742539894) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295670933) (lf 810742501865848876) (lf 14295670933) (lf 14295670933)) (node (lf 1126004373065187498) (lf 9298122879135705120814) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 1130504672546062372) (lf 1728715) (lf 1728715)) (node (lf 69826975162423) (lf 1153035863748902932) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10847144912192639614982) (lf 116559171977280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6912811079) (lf 1144014369366474806) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 138002668650576) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513900345000124) (lf 1153030367264423972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 130303739076749) (lf 1135024762163740739) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 954873078608461896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 140746615881736) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440927) (lf 1062957276011003972) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 108863463030854) (lf 155653)) (node (lf 8707709974640019669132) (lf 131954482479200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 136352864403528) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 6789149493632830849036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13490004103) (lf 3342681) (lf 140750642413636) (lf 13490004103)) (node (lf 134702322458773) (lf 9298077842039919706156) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327672045637) (lf 74775045799944) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347121) (lf 101164599935032) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3691175943) (lf 900827139401121836) (lf 3691175943) (lf 3691175943)) (node (lf 4094074925) (lf 1144009971320225838) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1130531060825522212) (lf 6510321749) (lf 6510321749)) (node (lf 13798700558169410289718) (lf 6125057705276382412822) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15503646887) (lf 10939531328) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789314) (lf 9371846809433940754486) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 138004279394392) (lf 7449944167) (lf 7449944167)) (node (lf 1720444884832075838) (lf 9002947946860493013028) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1335435) (lf 3457327) (lf 134152230699096) (lf 1335435)) (node (lf 131403519221903) (lf 138555109113923) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449698375) (lf 9371909871923351961676) (lf 7449698375) (lf 7449698375)) (node (lf 9298240007368015970476) (lf 747678911533727764) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5167751181) (lf 3260771) (lf 1153055658313941062) (lf 5167751181)) (node (lf 135802102669479) (lf 1135043457082949676) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1130537656284774412) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 140750777073734) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416376969) (lf 1144009973803499566) (lf 12416376969) (lf 12416376969)) (node (lf 8523341879) (lf 963869282075672628) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098192) (lf 1130538757541249062) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310192311) (lf 882802294054748182) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15637815461) (lf 139651063988288) (lf 15637815461) (lf 15637815461)) (node (lf 48933703852101) (lf 1144014369366736950) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 1130538762775740532) (lf 16577781959) (lf 16577781959)) (node (lf 141304224751857) (lf 7305739406784581795878) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 7674737348549831868472) (lf 11074084997)) (node (lf 131953275027628) (lf 9371729710346070769708) (lf 131953275027628) (lf 131953275027628)) (node (lf 62128917192781) (lf 9298239993616737894484) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 140747555848214) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 149538950184968) (lf 3195253) (lf 9076897092324469669996) (lf 149538950184968)) (node (lf 171528109367348) (lf 8855256906177794457646) (lf 171528109367348) (lf 171528109367348)) (node (lf 135804116066455) (lf 138000521658388) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101521842143284) (lf 792716007721582612) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 2342974) (lf 1135006073083625524) (lf 2342974) (lf 2342974)) (node (lf 581699) (lf 1117004869854134324) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 138001058037816) (lf 1876131) (lf 1876131)) (node (lf 136905641238713) (lf 8707754997987748134934) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7181017131) (lf 954875276826345539) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035269) (lf 136353132675136) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 1153012773199069192) (lf 15638257865) (lf 15638257865)) (node (lf 3416479) (lf 9002902911963730853926) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 891820484265033796) (lf 9597689991)) (node (lf 64325255864357) (lf 9371765739143089799212) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718232147) (lf 138555109113952) (lf 7718232147) (lf 7718232147)) (node (lf 13577312605488510992464) (lf 1062940781054885926) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243039680132456452) (lf 3473789) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 11585104751533025017898) (lf 8855355985369596788782) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761931) (lf 1130512368188047382) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 1107982275289464852) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15369347237) (lf 136351656992822) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 9298239976024551850036) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 1130538759554515012) (lf 7315693637) (lf 7315693637)) (node (lf 2072701) (lf 96768029818916) (lf 2072701) (lf 2072701))) (node (node (lf 90673421238057828838834188) (lf 136353669611587) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 138546787385408) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 9002902895471056437256) (lf 16040943819) (lf 16040943819)) (node (lf 3358995) (lf 936849889374634040) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 1107994371796418630) (lf 548871)) (node (lf 1360121175480811558) (lf 138549404860512) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 130306960662733) (lf 9298239987019668127816) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823949) (lf 7674674273965792755724) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1138699) (lf 3473755) (lf 1153055658179723332) (lf 1138699)) (node (lf 9002839869819446395028) (lf 9371900847131911159852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 1130534357481406472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 891820487888912452) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159251) (lf 107213927219244) (lf 12282159251) (lf 12282159251)) (node (lf 1548469) (lf 1135043457217167406) (lf 1548469) (lf 1548469)) (node (lf 8389369941) (lf 1130538757407031332) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538359) (lf 792724803948953622) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11879637157) (lf 131948912074816) (lf 11879637157) (lf 11879637157)) (node (lf 1035945575395639430) (lf 1117004869988352054) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 138005219033176) (lf 7986864231) (lf 7986864231)) (node (lf 141304358887647) (lf 140748494929956) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1099008063262589036) (lf 1089541)) (node (lf 105015105872015) (lf 139654621323390) (lf 105015105872015) (lf 105015105872015)) (node (lf 183625824469062) (lf 1144026463994642508) (lf 183625824469062) (lf 183625824469062)) (node (lf 7584211047) (lf 936830095883632660) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835723) (lf 3211625) (lf 140751447720016) (lf 112711552835723)) (node (lf 135802505322663) (lf 7527082325669036064814) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 137999716302884) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 1098992667818098768) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1515657) (lf 900818886352863267) (lf 1515657) (lf 1515657)) (node (lf 12819292335) (lf 1135006070465888308) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 138001998282822) (lf 843877) (lf 843877)) (node (lf 9372063017957968232630) (lf 1044931880640380950) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12416589961) (lf 109964249792584) (lf 12416589961) (lf 12416589961)) (node (lf 48933166948361) (lf 1144050657008795702) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 96766553817096) (lf 1908841) (lf 1908841)) (node (lf 141304291885296) (lf 7674728331454972461094) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1153035866164822072) (lf 13221601413)) (node (lf 12282405043) (lf 7822230229749414133804) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 9372081013107238862932) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788374758) (lf 882795696448110628) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1543675923) (lf 3162487) (lf 1543675923) (lf 1543675923)) (node (lf 1515703) (lf 918829986595995694) (lf 1515703) (lf 1515703)) (node (lf 1108003719927611542) (lf 1130517865612050452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664576213) (lf 792724803814735892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351843) (lf 900819991971561526) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 8855392017465150701620) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1130537659237564472) (lf 1892515) (lf 1892515)) (node (lf 1153058410315284664) (lf 936831191771381782) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11611234443) (lf 1080976068271767587) (lf 11611234443) (lf 11611234443)) (node (lf 936859236700815496) (lf 116554675683392) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712016101) (lf 7674674271766769500168) (lf 16712016101) (lf 16712016101)) (node (lf 3383707) (lf 8560226090190170095654) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3539277) (lf 9002902928456405270596) (lf 10134610055)) (node (lf 93091568025198314593337380) (lf 963864884029161516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 9372081028500401651824) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 101166882078776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925139) (lf 3383707) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 954858784957300782) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 1130533258909286422) (lf 1827037) (lf 1827037)) (node (lf 9150688575524852891828) (lf 1153022669609173012) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 918834384642506806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 138001997561926) (lf 6778560549) (lf 6778560549)) (node (lf 14020088513050138345532) (lf 7305793448880598712356) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 95119232770189) (lf 1144030864524427348) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 1144046255204073536) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 8560226073697495678984) (lf 68726792478797) (lf 68726792478797)) (node (lf 3277077) (lf 1098979475960266808) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1062963873080770640) (lf 1204357)) (node (lf 97318524510375) (lf 139648916504672) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 8855392030659290234956) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 1153030365653811212) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624254603) (lf 3408225) (lf 1153035867104346182) (lf 13624254603)) (node (lf 34638441930791) (lf 9298122878036193493036) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 1130484879725854732) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464106941382832) (lf 1071964472984059972) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14429905047) (lf 810743601377476654) (lf 14429905047) (lf 14429905047)) (node (lf 2072765) (lf 7379517383576880857140) (lf 2072765) (lf 2072765)) (node (lf 1810645) (lf 1130511269750145062) (lf 1810645) (lf 1810645)) (node (lf 136905775440087) (lf 747680007421476886) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12416589991) (lf 16643547200) (lf 12416589991) (lf 12416589991)) (node (lf 57729259987013) (lf 1117009268034928694) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1130537662458789992) (lf 6912794663) (lf 6912794663)) (node (lf 9445881521099734106334) (lf 882802295128490022) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 140753461706862) (lf 4630585349)) (node (lf 8781442908838841073806) (lf 6715398563727063498796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965261) (lf 1135043459230433356) (lf 7583965261) (lf 7583965261)) (node (lf 8523735147) (lf 96767090737174) (lf 8523735147) (lf 8523735147))) (node (node (lf 918828891447050372) (lf 3244397) (lf 140753058463832) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 1116991675311751214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788998) (lf 138001863786564) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 64329148440629) (lf 140753058775144) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1548429) (lf 918841538447507508) (lf 1548429) (lf 1548429)) (node (lf 1441187619047702584) (lf 8855337974269622157364) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 138004548419692) (lf 942183) (lf 942183)) (node (lf 141303956300021) (lf 1107982275423682582) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 828759099600830600) (lf 136352864952392) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874249) (lf 1080973869248479296) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 6124994647185017716744) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3187075) (lf 8781532975879558823974) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 9003056044246666379320) (lf 7231862348606289805445)) (node (lf 16308953267) (lf 1116991675177533484) (lf 16308953267) (lf 16308953267)) (node (lf 14027423944) (lf 1144031961552781398) (lf 14027423944) (lf 14027423944)) (node (lf 1144046262788341934) (lf 1044925283033743396) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013723795) (lf 3342711) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 1080959575597252654) (lf 16711622837) (lf 16711622837)) (node (lf 48934106603593) (lf 1130537656821645332) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104933028053) (lf 828759098391986196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351717) (lf 954863182198366262) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 963869282746941492) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1130512371275055172) (lf 1990851) (lf 1990851)) (node (lf 2056315) (lf 1153055655092715542) (lf 2056315) (lf 2056315))) (node (node (lf 8633859947400709554314) (lf 1135019264605519939) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 1144030862041055296) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 7674728314962298044424) (lf 16175145161) (lf 16175145161)) (node (lf 3293449) (lf 9076734924254977064998) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 8560226106682844512324) (lf 13355901063)) (node (lf 99517816152213) (lf 1135001672419377196) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1130485978969063432) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 11812323416) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295670933) (lf 3506559) (lf 14295670933) (lf 14295670933)) (node (lf 1466539) (lf 9371900848231422787630) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 140754333909014) (lf 1827027) (lf 1827027)) (node (lf 69826975260759) (lf 7674737328758622568468) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10846928735012479320070) (lf 112161125400640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 1080963973643763766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1130537660177088582) (lf 15638241445) (lf 15638241445)) (node (lf 141304224522429) (lf 7674737337554715590692) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103915728511117) (lf 1080981571400237142) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 8855355999663247949896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 1071931485487562760) (lf 62129722466349) (lf 62129722466349)) (node (lf 3326231) (lf 936856486444400708) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 140751448440912) (lf 1204359)) (node (lf 97318524477583) (lf 1135039058432458864) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 963882476886474828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1153049057351761932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 3539297) (lf 140750776631366) (lf 1155085)) (node (lf 65424633258007) (lf 1135001672419639340) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653364884) (lf 1130504670935449612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852679251) (lf 1044943974731415622) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659209) (lf 107214061436974) (lf 10134659209) (lf 10134659209)) (node (lf 532543) (lf 1116992775226048564) (lf 532543) (lf 532543)) (node (lf 17114587351) (lf 1130531060959739942) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421687) (lf 9002758787979561713686) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637880999) (lf 138546787147840) (lf 15637880999) (lf 15637880999)) (node (lf 44535120453641) (lf 9371909859828724056118) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1130537662727225452) (lf 15638257831) (lf 15638257831)) (node (lf 9408965512754617893054) (lf 1044931881714122790) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 7674728341350577111096) (lf 4630683653)) (node (lf 11879702701) (lf 783720899605282860) (lf 11879702701) (lf 11879702701)) (node (lf 7584096337) (lf 9298122900026426048596) (lf 7584096337) (lf 7584096337)) (node (lf 110621361578709332567834670) (lf 1044917586452348950) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11678113930) (lf 3408241) (lf 140753998102616) (lf 11678113930)) (node (lf 1515577) (lf 7379517380278345973806) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 17181925518) (lf 135804116164759) (lf 135804116164759)) (node (lf 64328208916533) (lf 140753461428334) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 120958896734348) (lf 107214464090164) (lf 120958896734348) (lf 120958896734348)) (node (lf 175926223028280) (lf 7822338320538517733428) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 17181925552) (lf 1892581) (lf 1892581)) (node (lf 141303956299961) (lf 1153029266813255702) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1044936280432230536) (lf 1135017070347386952) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128106595147973) (lf 954875276826345536) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 7305649318299359805448) (lf 132506789404873) (lf 132506789404873)) (node (lf 3285391) (lf 891803991590617126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1153052358839484472) (lf 4764803079)) (node (lf 31339638579237) (lf 7822239236948668891180) (lf 31339638579237) (lf 31339638579237)) (node (lf 131955422757064) (lf 1144050659156279382) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946257) (lf 891803995214495782) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243022085866012676) (lf 3375485) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 499755) (lf 7896107279136445759534) (lf 499755) (lf 499755)) (node (lf 12691792317210438565960) (lf 1130494776001740822) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905641074869) (lf 1044931880506163220) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10773348927598900822020) (lf 107214598307894) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 136351522226228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 138001863344196) (lf 7315726437) (lf 7315726437)) (node (lf 2072827) (lf 1153012775078117412) (lf 2072827) (lf 2072827))) (node (node (lf 11068316684945203691532) (lf 116554675683395) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 1135024762163740736) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 7674737322161552801800) (lf 7449976939) (lf 7449976939)) (node (lf 3375377) (lf 9076861025044543668262) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899020807) (lf 3178841) (lf 1044942872669519940) (lf 4899020807)) (node (lf 134702591025317) (lf 9298059827641410191404) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133264076821) (lf 1130504670667014152) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303419347177) (lf 17181311118) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117110136283269) (lf 878300894926897196) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548349) (lf 9371909855430677545006) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1130511269615927332) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 1062930883168370708) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12282355879) (lf 116553870237760) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 7896107283534492270646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1130531063778312272) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513899808129212) (lf 936838888352776228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6936768500368374268044) (lf 1135024766928781398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 1117010368754532424) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 9076861008551869251592) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473695) (lf 1071964475265761348) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 1044943977013116998) (lf 90119)) (node (lf 1433647) (lf 16644333664) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1135017065582428232) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639725) (lf 1153012773467504652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1122437) (lf 3359067) (lf 1153049061109858372) (lf 1122437)) (node (lf 6936804533563976614036) (lf 8855392013067104190508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 137997836812296) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057660081) (lf 1044936278150021176) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838659591) (lf 954857689941966892) (lf 5838659591) (lf 5838659591)) (node (lf 8389107765) (lf 1117024660661076014) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1130533259848810532) (lf 6510321741) (lf 6510321741)) (node (lf 13798732086115580952630) (lf 792723704437309462) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 100617059360903) (lf 6442999872) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 7822338321638029361206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 138004547862616) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544902529086) (lf 9076734923155465437220) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597579) (lf 3506479) (lf 135251742343256) (lf 1597579)) (node (lf 96218744414351) (lf 138555109695612) (lf 96218744414351) (lf 96218744414351)) (node (lf 1504262754050588742) (lf 1080976068271931468) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 9298226494919463764140) (lf 96766956519444) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887797121270128132100) (lf 3309923) (lf 1044949469739286608) (lf 9887797121270128132100)) (node (lf 135802102669463) (lf 1144050656337707052) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 1130538755796418572) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 114358739468368) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220745) (lf 819754099167117364) (lf 1220745) (lf 1220745)) (node (lf 516143) (lf 98962489475124) (lf 516143) (lf 516143)) (node (lf 193520556802136) (lf 140754334040102) (lf 193520556802136) (lf 193520556802136)) (node (lf 135805189939383) (lf 891809493309505558) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416491657) (lf 918844288233209928) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 9298239977124063477814) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 140754334679156) (lf 16577781927) (lf 16577781927)) (node (lf 1157564759124410608) (lf 7674674288259443916838) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 891813887195267128) (lf 13221568645)) (node (lf 1466419) (lf 810742495222071340) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 9372026969911710318676) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735727) (lf 747687707626749988) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18254266380) (lf 3277173) (lf 18254266380) (lf 18254266380)) (node (lf 12416639157) (lf 1116992774823395374) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 1130504671472320532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028083) (lf 7305649324896429572116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 19193643030) (lf 1144013272338382900) (lf 19193643030) (lf 19193643030)) (node (lf 614467) (lf 9298077846437966217268) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1130531062167699512) (lf 1925351) (lf 1925351)) (node (lf 141303956185273) (lf 8781541974282720559126) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3154468875) (lf 963882483530252364) (lf 3154468875) (lf 3154468875)) (node (lf 114912455598217) (lf 1135019264605519936) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 828759097586679816) (lf 132506789388489) (lf 132506789388489)) (node (lf 3482023) (lf 9076689888258703278118) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 8560181070686570725444) (lf 10134560903)) (node (lf 64325255864341) (lf 900814488306450476) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 139654620758112) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171728) (lf 1071947980309643302) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1220755) (lf 3506557) (lf 1220755) (lf 1220755)) (node (lf 1564861) (lf 1117004869451481134) (lf 1564861) (lf 1564861)) (node (lf 1007709) (lf 1130517865746268182) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513108) (lf 140749300727828) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12148056197) (lf 136352529563702) (lf 12148056197) (lf 12148056197)) (node (lf 117111478853765) (lf 9372026952319524274228) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 140750642700356) (lf 7315693605) (lf 7315693605)) (node (lf 14020088513050675347548) (lf 1062946280089419812) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11068532865973856010252) (lf 136353670520916) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 42336231399437) (lf 139646433230912) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 9076689871766028861448) (lf 16040943787) (lf 16040943787)) (node (lf 3522835) (lf 101166881636408) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 140750777352262) (lf 77978150488493595035746308)) (node (lf 1360147563759878182) (lf 138546787385411) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 130306155323533) (lf 1135043458961997896) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 9002839847275296391180) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 3539291) (lf 936857580050448454) (lf 2885787659)) (node (lf 9002857885867424645268) (lf 963864884700430380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 1130537656016338952) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419117745) (lf 936856484162699332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14429642899) (lf 1135001675037114412) (lf 14429642899) (lf 14429642899)) (node (lf 16980091061) (lf 1144050656471924782) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 140754334023716) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672231) (lf 7231871356900223533078) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12416508069) (lf 131954482479168) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 9298077847537477845046) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 17181925464) (lf 7449927719) (lf 7449927719)) (node (lf 141304358887615) (lf 9076861023945032040484) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3424567) (lf 1108015262517346412) (lf 872488965)) (node (lf 131403384938639) (lf 1144052854756982908) (lf 131403384938639) (lf 131403384938639)) (node (lf 183625824419910) (lf 1117024662674341964) (lf 183625824419910) (lf 183625824419910)) (node (lf 8523751535) (lf 1044916486940721172) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988677) (lf 3260777) (lf 1153049061915164752) (lf 11610988677)) (node (lf 135801968320663) (lf 7822230230848925761582) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 137999850520614) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 1107999867072856144) (lf 2007157) (lf 2007157))) (node (node (lf 101165137297544) (lf 900818892459933748) (lf 101165137297544) (lf 101165137297544)) (node (lf 17114325175) (lf 1144013269854847028) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 138002669371472) (lf 942181) (lf 942181)) (node (lf 9150697582724241866934) (lf 1062946279149895702) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15637881009) (lf 1080973872671359048) (lf 15637881009) (lf 15637881009)) (node (lf 57729259970569) (lf 918844280247222336) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 936826796946096136) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 141304291852528) (lf 882796792335859750) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 1044936275599753272) (lf 11074183301)) (node (lf 12148170899) (lf 7896017206044386557996) (lf 12148170899) (lf 12148170899)) (node (lf 7583965257) (lf 1080981565830070358) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017710) (lf 891802895702868004) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10109185075051545919507) (lf 3211639) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 16711622839) (lf 954858784151830574) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553853078) (lf 137998642118676) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664576181) (lf 7305658332095684329492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368227) (lf 900827140072210486) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1117009267900710964) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1130538758749208632) (lf 1990891) (lf 1990891)) (node (lf 1121531563521933496) (lf 1153035863883120662) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15772000427) (lf 1080976071694614604) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 1080980466318344256) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 9002839845076273135624) (lf 15638241481) (lf 15638241481)) (node (lf 3178761) (lf 8707800042780114944038) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 9076689904751377694788) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 94564442964012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1130480481410842632) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 107763951845444) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (node (lf 1564851) (lf 8855392014166615818286) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 1130534358420930582) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 7305793440084505690132) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8412526040113556504708) (lf 1144021519950659638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 954863182198341686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1130531063107223622) (lf 15906709733) (lf 15906709733)) (node (lf 114852565098911132447113276) (lf 7674728330355460833316) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103915728511141) (lf 1144030866671910996) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458639373) (lf 138555109113920) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792478765) (lf 1153035862943596552) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293461) (lf 1107986675215024184) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 1071971072335528016) (lf 1335429)) (node (lf 97318524510351) (lf 139646433230915) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 1117009269511323724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 936825694213242892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 3473761) (lf 1044943972181147718) (lf 11476787339)) (node (lf 31339772698647) (lf 9371909854331165917228) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 1130485979237498892) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818463007429755056) (lf 1107993270003089476) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118209782145171) (lf 95668450885678) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 7527091336166825705524) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1130512369261789222) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440055) (lf 8560036930209727168534) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11879637129) (lf 16644595776) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 9298113876334496874550) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1130538761970434152) (lf 16040927463) (lf 16040927463)) (node (lf 9445881521099734106302) (lf 891809494383247398) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483134469) (lf 3309881) (lf 140753864360052) (lf 2483134469)) (node (lf 8781505959783715651726) (lf 783720897457799212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 663629) (lf 1144050658485190732) (lf 663629) (lf 663629)) (node (lf 69826438324271) (lf 882787999866716182) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95667109314694) (lf 3162479) (lf 1108015258624950360) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 9297969756748374245422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419557713788950) (lf 138001998004294) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727329300565) (lf 1108015260235645036) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1810573) (lf 954862087988478004) (lf 1810573) (lf 1810573)) (node (lf 1441187619047702584) (lf 1117002670830846004) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 138004682637422) (lf 843843) (lf 843843)) (node (lf 136905775554793) (lf 140749300744214) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1044936280432230564) (lf 136352864206915) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333745161) (lf 136352864206912) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621357445551800392) (lf 7305586267904576503816) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3195139) (lf 9076680881059448520742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1153049060304551992) (lf 1105927)) (node (lf 16308920467) (lf 9297969755648862617644) (lf 16308920467) (lf 16308920467)) (node (lf 131955422757064) (lf 1117024663345430614) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144045712696983726) (lf 140748495372324) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161436819) (lf 3449251) (lf 14161436819) (lf 14161436819)) (node (lf 16711622837) (lf 136351119310894) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348809) (lf 1130538756333289492) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028021) (lf 891809493175287828) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10773132750418740527108) (lf 954870335600754742) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 8855401024664405458996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 936856482887630916) (lf 1990819) (lf 1990819)) (node (lf 1024123) (lf 6789149506826970382372) (lf 1024123) (lf 1024123))) (node (node (lf 1417261) (lf 1144026463994478659) (lf 1417261) (lf 1417261)) (node (lf 630859) (lf 117654187327552) (lf 630859) (lf 630859)) (node (lf 16712016073) (lf 882780299661443080) (lf 16712016073) (lf 16712016073)) (node (lf 3326217) (lf 1153035864956862502) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 8707800059272789360708) (lf 13356032135)) (node (lf 134702322573477) (lf 1144008871808335916) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 1130493675550572552) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419363537) (lf 127555161145448) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925125) (lf 13086752803) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 8855401021365870575662) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 1130494776941264932) (lf 1827019) (lf 1827019)) (node (lf 69826975260727) (lf 891794095985967124) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10847144912193109418018) (lf 112155286855744) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 136351656181814) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513900345131228) (lf 891802892078989348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 130304007577741) (lf 136353803845699) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 1117004871196311624) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429645) (lf 1098953083654438920) (lf 68726792429645) (lf 68726792429645)) (node (lf 3359007) (lf 107763951403076) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 127555160834136) (lf 1335431)) (node (lf 131403519221927) (lf 1135039055815114819) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 8855401037858544992332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 9076861010750892507148) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3020005387) (lf 3162467) (lf 1153049061244076102) (lf 3020005387)) (node (lf 65424633159703) (lf 1144008871808598060) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 1130512367516958732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 111830139851395719213236274) (lf 1062958373240930374) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12416376981) (lf 1080959579020197934) (lf 12416376981) (lf 12416376981)) (node (lf 8523358271) (lf 900818886352961588) (lf 8523358271) (lf 8523358271)) (node (lf 17047478486) (lf 1130533259983028262) (lf 17047478486) (lf 17047478486)) (node (lf 135805995245751) (lf 9076545764274534137878) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15637733513) (lf 138551552344128) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745223) (lf 1080963973644025910) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 140754334613612) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002361) (lf 1071953479478394918) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 882806687940509752) (lf 4630814725)) (node (lf 132503030849709) (lf 8855220876281263800364) (lf 132503030849709) (lf 132503030849709)) (node (lf 794705) (lf 136353669709908) (lf 794705) (lf 794705)) (node (lf 140203907735787) (lf 1062931984961863702) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11678113926) (lf 3457393) (lf 9076861061328427384936) (lf 11678113926)) (node (lf 35737953558581) (lf 7822239238048180518958) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 1130485979774369812) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101522781798452) (lf 140753864081524) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 19193643030) (lf 1080971125033140276) (lf 19193643030) (lf 19193643030)) (node (lf 175926223011896) (lf 7896125296833490157620) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925349) (lf 1130511270958104632) (lf 1925349) (lf 1925349)) (node (lf 136905775456441) (lf 7674737329858134196246) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1044936280432214152) (lf 1144024267454660680) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 110514274869385) (lf 963882476215304256) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 7674584199774221926408) (lf 16175145191) (lf 16175145191)) (node (lf 3293443) (lf 8560181054193896308774) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3260743) (lf 9076897063737167347768) (lf 2617434119)) (node (lf 31339638579221) (lf 819749696624312364) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 136355548889184) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 936839991488282662) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243039678052057092) (lf 3391869) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516139) (lf 1117002670428192814) (lf 516139) (lf 516139)) (node (lf 1549287205854937160) (lf 138000521674774) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 139104664461525) (lf 1062946279015677972) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274414894044026257412) (lf 1080963977066709046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 1135006070466150452) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1130531062973005892) (lf 7852597349) (lf 7852597349)) (node (lf 2089211) (lf 828759099465728036) (lf 2089211) (lf 2089211))) (node (node (lf 11068532865973856059428) (lf 116561319559252) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 1144031961552699456) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 891787498916200456) (lf 7315742795) (lf 7315742795)) (node (lf 3408145) (lf 1153055656166457382) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188989884648439812) (lf 3211609) (lf 1062957271447437380) (lf 1188989884648439812)) (node (lf 134702591025301) (lf 7896125292435443646508) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 1130511267736879112) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856721) (lf 882806691564388408) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 819749701120606252) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 1080959575597514798) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1130512369127571492) (lf 2056395) (lf 2056395)) (node (lf 13798732086116386390102) (lf 140747421188116) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 11745419399) (lf 116561319460928) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 900819987475267638) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 1130533262801600592) (lf 16443547813) (lf 16443547813)) (node (lf 9335178535360133824700) (lf 8560226089090658467876) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8707709976289488486564) (lf 1144031966183538774) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 9298122893429356281928) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091627) (lf 1153055654153191432) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490079) (lf 1107993272284790852) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 1062958375522631750) (lf 155655)) (node (lf 61026049810471) (lf 16643784771) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 1144024264971386952) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 828759097855115276) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004101) (lf 3391835) (lf 9076861041537218084932) (lf 13490004101)) (node (lf 9002857885867424759972) (lf 1117009267363840044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 1130531058946473992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314385) (lf 1071957875914293304) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5838921751) (lf 94568939520044) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 9298239972726016966702) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 1130534359360454692) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 7305649325995941199894) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127005875364007) (lf 13087014976) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 918834385984782390) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 138004682096728) (lf 7047274567) (lf 7047274567)) (node (lf 141304358953199) (lf 1153035864822644772) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597587) (lf 3522863) (lf 17181311064) (lf 1597587)) (node (lf 131403384971431) (lf 139654621061246) (lf 131403384971431) (lf 131403384971431)) (node (lf 183623811153990) (lf 136353132838988) (lf 183623811153990) (lf 183623811153990)) (node (lf 9298240007367613317292) (lf 882786900355088404) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11610988683) (lf 3342691) (lf 1062963868517204048) (lf 11610988683)) (node (lf 135801968418983) (lf 9372080991117006307372) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 137998642561044) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 1044949472289554512) (lf 16577880243) (lf 16577880243))) (node (node (lf 1515669) (lf 98966985769012) (lf 1515669) (lf 1515669)) (node (lf 8523341871) (lf 1080962874132135988) (lf 8523341871) (lf 8523341871)) (node (lf 193520556802128) (lf 138001058758712) (lf 193520556802128) (lf 193520556802128)) (node (lf 9372063017957968363734) (lf 936845489583292438) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15637880997) (lf 954873085252239432) (lf 15637880997) (lf 15637880997)) (node (lf 44535120437257) (lf 9372026953419035902006) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 140754334695542) (lf 15503777959) (lf 15503777959)) (node (lf 1157564759124410608) (lf 1153022670817132582) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 1153030368606601272) (lf 10000375941)) (node (lf 3691421747) (lf 7379508371979579588652) (lf 3691421747) (lf 3691421747)) (node (lf 7583965261) (lf 1135043459767304276) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 96768030261284) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18254266376) (lf 3309941) (lf 18254266376) (lf 18254266376)) (node (lf 12416639157) (lf 9297978763947629002798) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 1130511268542185492) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641320661) (lf 7674584206371291693076) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 100066497396790) (lf 303139) (lf 303139)) (node (lf 680003) (lf 7896161325630509187124) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1130533261190987832) (lf 1990887) (lf 1990887)) (node (lf 1153058410315284712) (lf 9076689879462610255894) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7181033515) (lf 112156629106755) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 1144026463994478656) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 140749300629512) (lf 16175145189) (lf 16175145189)) (node (lf 3514795) (lf 1153030367398641702) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 8707755023276515573828) (lf 11208302727)) (node (lf 64324987297813) (lf 918828887084367916) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 1144052852273938528) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662138960) (lf 1107976777328672806) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12147925139) (lf 3539325) (lf 12147925139) (lf 12147925139)) (node (lf 1548467) (lf 9298077843139431333934) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 137998776336406) (lf 680011) (lf 680011)) (node (lf 9298276040563618513076) (lf 7674674278363839266836) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15369412773) (lf 1135007172595253302) (lf 15369412773) (lf 15369412773)) (node (lf 125908377247941) (lf 1135043457619820596) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 140754334285892) (lf 7852564549) (lf 7852564549)) (node (lf 14020088513050675347516) (lf 140749300858916) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 97318390292621) (lf 1135023662652096579) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 136355548889152) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1153030365385375752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178773) (lf 1044936280431722552) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 114361021169744) (lf 1106053)) (node (lf 1360147564766552106) (lf 138551552344160) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 130306960629957) (lf 1144050658216755272) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 1153022669072302092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 3318163) (lf 8560226107782356140102) (lf 9597722763)) (node (lf 1499191) (lf 8855401020266358947884) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1130538755527983112) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818464107210014896) (lf 107761669701700) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282159239) (lf 1135001672419401772) (lf 12282159239) (lf 12282159239)) (node (lf 1548461) (lf 9372080992216517935150) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 138000521805862) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672215) (lf 7305658333195195957270) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11208532105) (lf 16643522595) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 954863183003811894) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 1130533264412213352) (lf 7986798663) (lf 7986798663)) (node (lf 140204310388959) (lf 1153055656032239652) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 140753327489132) (lf 1409359877)) (node (lf 7010555477762724118670) (lf 1144052852273938499) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 9298239989218691383372) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 738672811790598166) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758472325) (lf 3309929) (lf 9076861048134287851600) (lf 13758472325)) (node (lf 7010591510958326464662) (lf 810743596881182766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 16845766798) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329415253) (lf 140751448162384) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220749) (lf 900827139937992756) (lf 1220749) (lf 1220749)) (node (lf 17114325167) (lf 7896107282434980642868) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 16845766744) (lf 827459) (lf 827459)) (node (lf 9372063017957162926262) (lf 1071953478404653078) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15637815433) (lf 1080973869248479299) (lf 15637815433) (lf 15637815433)) (node (lf 57730333810761) (lf 954873077803057216) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621357445551800420) (lf 140747018928136) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 141304157634800) (lf 8560172046994641551398) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 1098979471933505592) (lf 13221666949)) (node (lf 16308936883) (lf 810742497369554988) (lf 16308936883) (lf 16308936883)) (node (lf 7584096337) (lf 136353803927638) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796782) (lf 936838891976654884) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 963865983540789294) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1130531059751780372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 7674593213570546450452) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1400995) (lf 918834384642531382) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 9298113875234985246772) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 140754334187576) (lf 1925315) (lf 1925315)) (node (lf 1153058410315186360) (lf 140747555405846) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745452171) (lf 1080976068271767619) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747592) (lf 136353669611584) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803273) (lf 1153022668803866632) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211529) (lf 8781587019075087368230) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 1153030369411907652) (lf 13355835527)) (node (lf 93091568025196665124454420) (lf 1080958476085624876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309182611) (lf 137998239858696) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107217) (lf 108863463473222) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1482901) (lf 3441023) (lf 1482901) (lf 1482901)) (node (lf 1564843) (lf 1117009267498057774) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1130537656955863062) (lf 1810635) (lf 1810635)) (node (lf 9298276040562678857908) (lf 882786896731209748) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1368103) (lf 109962102112320) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 963870381587300406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1130533262130511942) (lf 16443580645) (lf 16443580645)) (node (lf 141304224719085) (lf 882795692824231972) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 97318390243469) (lf 117658683703382) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 139654620758080) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1044909887320686600) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162391) (lf 140749837828152) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1098992670099800144) (lf 1597573)) (node (lf 131403519221931) (lf 139651063988320) (lf 131403519221931) (lf 131403519221931)) (node (lf 8117504253868195217548) (lf 9298113888429124780108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 1062926485121859596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 3490145) (lf 1098987168514900038) (lf 13624270987)) (node (lf 65424767508519) (lf 1080958476085887020) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 1130494775330652172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1990771) (lf 936857583674327110) (lf 1990771) (lf 1990771))) (node (node (lf 963870385950048390) (lf 918829992434565166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 7896026217641687826484) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 1130517866820010022) (lf 1810637) (lf 1810637)) (node (lf 136905775308983) (lf 8707610882799672016918) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15637815463) (lf 138546787123235) (lf 15637815463) (lf 15637815463)) (node (lf 48933703852103) (lf 8855401025763917086774) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 140754334580840) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099733975230) (lf 936845490657034278) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 140753998577782) (lf 4630618117)) (node (lf 8781505959783715618958) (lf 7822203208151649861676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965257) (lf 9372081008709192351820) (lf 7583965257) (lf 7583965257)) (node (lf 7449960495) (lf 891795199121473558) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597698182) (lf 3285391) (lf 140753326932056) (lf 9597698182)) (node (lf 9076653869361651826838) (lf 9371756733043346669614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 138004279705704) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329300533) (lf 140753327210604) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1810621) (lf 98966986031156) (lf 1810621) (lf 1810621)) (node (lf 1441187619047702584) (lf 9298059832039456702516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942147) (lf 138005085290612) (lf 942147) (lf 942147)) (node (lf 136905775554745) (lf 1153022669743390742) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1044931881714614408) (lf 136352865214536) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99135164195684672269221896) (lf 1135017065582231616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621357445551784008) (lf 1153003977105915912) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3219847) (lf 1153029267886997542) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 9076861034940148318264) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 819749694476828716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16107839692) (lf 9298239994716249522262) (lf 16107839692) (lf 16107839692)) (node (lf 1974385) (lf 96768164479014) (lf 1974385) (lf 1974385))) (node (node (lf 945853788350218387) (lf 3187075) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2039993) (lf 1135002771931004974) (lf 2039993) (lf 2039993)) (node (lf 53332287332425) (lf 140754333892628) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641205973) (lf 936845489449074708) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773348927599370608674) (lf 963877534855512118) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 9298122882434240004148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1130517868833275972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1040507) (lf 7305658340891777351716) (lf 1040507) (lf 1040507))) (node (node (lf 24741897609229) (lf 963886881576763476) (lf 24741897609229) (lf 24741897609229)) (node (lf 876619) (lf 1080981565829988416) (lf 876619) (lf 876619)) (node (lf 9150666052579048063176) (lf 8560172030501967134728) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244301) (lf 1044926379995103270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 9002947964452679057476) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 900814489917128748) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 1130494775062216712) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419363505) (lf 134152230912116) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295408773) (lf 117660831105059) (lf 14295408773) (lf 14295408773)) (node (lf 2056363) (lf 1117010367009701934) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 138000521789476) (lf 2056415) (lf 2056415)) (node (lf 69826975162455) (lf 1153030366190682132) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10847144907794593103878) (lf 112163272884288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839069255) (lf 1135007169977516086) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 140754334302278) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513900345131196) (lf 8560181053094384680996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 130304812884133) (lf 136353804738646) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 7896161336625625464904) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 1107960283043397640) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408159) (lf 1044942877501489220) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 129754184122456) (lf 1597575)) (node (lf 105015240155279) (lf 1144046255204073539) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1117010369022967884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 1153051256375050252) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5167489035) (lf 3195235) (lf 9076861042636729712710) (lf 5167489035)) (node (lf 93696104730989123407855638) (lf 1117024660526858284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 1130531059214909452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 1071965572495687750) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237129) (lf 136351120121902) (lf 1237129) (lf 1237129)) (node (lf 4228309039) (lf 918833285130879028) (lf 4228309039) (lf 4228309039)) (node (lf 53332555800657) (lf 1130534359494672422) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310323415) (lf 1153012774138593302) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12416589989) (lf 139648916504640) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964745) (lf 136351656443958) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1130538762373087342) (lf 16040911047) (lf 16040911047)) (node (lf 141304359002353) (lf 1107982276497424422) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9002893914660080746552) (lf 9463472261)) (node (lf 16174686383) (lf 1116988376642601004) (lf 16174686383) (lf 16174686383)) (node (lf 925777) (lf 1144030862041153620) (lf 925777) (lf 925777)) (node (lf 132507192090799) (lf 1071939184216621078) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435924489) (lf 3482023) (lf 1153055660595642472) (lf 5435924489)) (node (lf 171527639580724) (lf 7896026214343152943150) (lf 171527639580724) (lf 171527639580724)) (node (lf 122609976533143) (lf 1130493676355878932) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724936101522781667380) (lf 140753998299254) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 2342934) (lf 136351522775092) (lf 2342934) (lf 2342934)) (node (lf 1597507) (lf 918833286473154612) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 1130512370469748792) (lf 1990885) (lf 1990885)) (node (lf 141303956283625) (lf 891795195497594902) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 112156629106752) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 1153011673687425032) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 8707755006783841157158) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 1153055657374416952) (lf 4764917767)) (node (lf 64324987412517) (lf 1116992774689177644) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 1135039055815114848) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 91268995285030) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039680132456466) (lf 3416479) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1007679) (lf 7822338317239982850094) (lf 1007679) (lf 1007679)) (node (lf 1549291054346977352) (lf 1130504671606538262) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104664461493) (lf 1071953478270435348) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12148121765) (lf 1080963973643788342) (lf 12148121765) (lf 12148121765)) (node (lf 125907840344261) (lf 1144013269855109172) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1130533261996294212) (lf 7047258181) (lf 7047258181)) (node (lf 2056435) (lf 891809494249029668) (lf 2056435) (lf 2056435))) (node (node (lf 11068532857727317475340) (lf 1080980471888609364) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772246155) (lf 131948912312384) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 8560181037701221892104) (lf 16040960235) (lf 16040960235)) (node (lf 3457297) (lf 882806693846089784) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122439) (lf 3277145) (lf 1098986069003272260) (lf 1122439)) (node (lf 103915996881045) (lf 918828888426643500) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1130512367248523272) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 891813890819145784) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691175955) (lf 94568939257900) (lf 3691175955) (lf 3691175955)) (node (lf 4362575917) (lf 136351119573038) (lf 4362575917) (lf 4362575917)) (node (lf 1126021967398977738) (lf 1130517866685792292) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 13798732086116386390070) (lf 9076861015148939018260) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 15503581351) (lf 117660831105088) (lf 15503581351) (lf 15503581351)) (node (lf 118210990497927) (lf 1117002670965063734) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 1130537660848177232) (lf 15369543845) (lf 15369543845)) (node (lf 2089087) (lf 8707800041680603316260) (lf 2089087) (lf 2089087))) (node (node (lf 8707655931444491223180) (lf 131952334995552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 9371909869724328706120) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 96766553849868) (lf 132507057873101) (lf 132507057873101)) (node (lf 3522847) (lf 140750643134532) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p33488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ae273ac23f08ad0fb6002845300aa0014147807b00ae016402d83ed1e4a3c2c71983bf029a08ac05b822d044a3ca479580211e5e160c73a5031915a3b8645b887e9ceb157c66e800b0002115c32b85b111561edc427835908fe11f47618f31026203bc17c88cf8d46095a429c097016d0fb608c828f00f6016402d805507da395c7ca8ecb1f3202dc1df847f00423e6c08b84a320610fb600284570cae04641a88321051e01ec04d807900aa05fc2e983cd06960e2c25184c310a60fbc05183ed119e39cc7128e7508fe40c2467c35100f201542e983cd02fe0d2c1c584b9098612fc08684a3024206f40a6811900ae08ac05b822d044a004404b8a7709e204dc28988cf05f2441488582570d021a8c3a790291dc23f9476c9023090a09945a64ee1a06211fc23e8ee0a063157c00580011cf344941ac4a7789fe0bac09d48cf89e2146409b85130f360be473c8a771db2407c2428579119e408a73cca6915162a2409e875706021dac3fad1330fe929de23f847d1dba3b842ba88cf84ea05b2429c8cf10a608b473c48cf9db6407423f912690a7002c000855f06ae213c3db88ab0b62160c2c290308fd70d2c1c247b99c72086c7884005817e026c00281d506a201ec02c805b00aa145c3dc8853082e0f7405b8e971cba169c3f5885090a745e41f1828f00f6015c02c805b0fd6214c7878e31077e088c78a913f1e31214e28b83e306a201ec02c805b00f20464090813b05d60c2c4298ecd079a3e8c898917690a701e402a834b077e06e40a588530716045c29d801302d9214e28b83e300f6016402a84bf098612e427f83dd016e39848b08e668fd70f8c1a8807b00ae01e402a814d043a086c0cb818b02fe1fac71d913f1c7d1fae28b81190276014c1e682eb06960e2c08684bf0972442401447b98a2e0f8c02b805900b6015487687eb08b21f5c08c813b05ca0ba442988510c861ee2429c00b000e000476a8853200521461a583868fd70f8c02b805900b61fac7928f0b1c660efc1168f2b227e3cba3f5c5170232048409d82eb07c60d4402c805b00f245940bf91710a2e0f8c02a834b077e0e2c25f84c3097213fc1ee80b722cd1f5e792834b22b51ee62d38230800b0f8c19080bf00f6026c00580050002145c05288cf0fae1ee442883570abe15ac53b830f0276046411d805700b2016c02a90ed1e4a3c2c3f58ed18696456253bc51707c6015c02c805b00aa3b4453b47eb80ae1fac8ba83bf02323caa768c51706a23b4420b83dd016e45cc72e4ed1a2f23b4408c917322ee3c528bcc23f08b13b468b98ed122ef0efc7ebc1a31ead3b467eb847f1da145ce10d818b032e394a53bc05700b243b453b813b02323c2c79581911e0929de02b813122ea29dc2819172a2eb1fac1df8edb08fe40728b9d16914ed45c67f083cd1daa06447af913184c244c28b7c021022d45468a887f4a2db109c8b5c7c50ff545a609e87cb8f961fd23f5c35100ae016402d80790012001c0008f251f2a046476a83cd200611fc06e81910fd63d7c3dd856b100a05623b2c7550ec943b6005800700023c9c08c8ed710a6403a438d0ed10e1459e73c8e74a2cb45947cb4e79a2c239e28b2c1bb077e3e528b1c5df0c9545862c2911aa2bf0c3c0fd813b02c6014428b851306e5457610d8e34a2b73c9478591598b4e0e1a8abc14d031145560e4823b0469454e28980f1027521b6436915191d622428a7c1c90469233e0058005000202944678354a29b143c24c514b86960e2a8a4d1350a4d451e1a585a7071545160a685a70311450e42788d9106145063cf8be2919f214446787d6a27f160c88d511f8abe447a89ec8eb10d944ee45b87ea9167233c4595123a246136a890d1210fd144e63ad877aa26f2364427487991d621e23e2c7c510e1205e46f88168f971f2c4488526a26b4394449513391d6236a429c47f06aa214c3dd87eb01b944c60058009000215ac1ab815b225f21544478806a25b145420e512b8bd219a2894c5d507a1449e005800106aa449626e9123909e448646c887ca23f158c334511d8baa1d3a3cac75d0f29446e00580010abe0d5c2d99119909e236445548e991d2199288bc82b11aa238288ac1c90461444e2a3854d0c9544462ce872891d323a447588b8917b1f1445e510f85e608e2886c14f02a20be2885c1c90401432e3ab862d219544261ee84fea20f1d6c188861b0ef943e618b90f88fc31f143ef80c4866b22ec19a47c78f8e1f82882c15f061207ea881c30105fe29ea880c8411053237c41450ff869a0d3c27f44b588be12d287ec5f103c1434612588dd83920c2417c48bba1ca21023e1c755060e17c433288b911761f2c3e1886d11ba43443b550fb8612057c10150f9848e0a7a87bc57b06e143d640090f391ae202a329c09b0189194632885450ca502ee05d8019017943c641f833490930cd43e4c7c91091209e3e48826a1df1ecc44e8538a1d343a43c150ed917e23c2875c20f21d323c4411c8bf1045207e475881ea1cf119424d50e591be237286cc75721b1438e18d90e18672437e0a190dd907e436e47587f4a1b318b4194878321af050c86ac8f30ffb22643fe50d391d623a2868c4e30851433e29c90cd9152235c44e50cb863a1e0c19c90c991d223ac41f433d8876149a19dc33d05b20cea863c31b0281431621d84311859) (ReplayFast.packedGroup 6 0x3d0a44ec28f00ae016402a889d1e4e3c443dc9144913b0a3c02b805900aa102c7868f0b1c620ee4428859f0b463c6478e8e911e2e02f402c805700aa442478a807b040a2272205c05700aa169c8a2915922ba3c8a0ffc28f017e01ec02c805b00aa102c0ff8e9720023ee410d814d031216842cd818b03260464848908f1ee6410c7d88ef283ff102c02c805b03fe396c05d805900b6102c0ff8f95000a3ea402c805b1cb6088c7e08205051e01ec02a80b70042045c46384c11f8a3ebc7df889d1f7a1a2c7e8c3c308b13ebe203868508ad231e147805500b2016c72d80b70042045c090801110a6088c7e0821f040a0d2468a807b118e3ef47e884bb08ca3f1444e8faf1f7d3f464638349098a13fc20284570d1a1e6428983730a7614fc2bd87510e513a2e02c805b1cb6085410f823b1d15231e1a483c30ae2231c1b88fb588ca13fa745c05900b6345403d8079037215fc0b682591cfa12047e1827505020be20ffc40b000a0a3c03d805b00aa0024000814d03fe062429d85450b02166c05d8e8b1cde3a6c0c58e4d0ac216cc45587b7100605640ea81d91d3a39fe20386850c4107fe205805b03fe39bc02d821d1d3e38a602d8119024238a473f807b00b6065c0c58e9b1c9a3ec61308fb083ff086c1168225040a07fa3f4c0e10fd220c27d9c4070bcd3ec600480010b0615848b241ff80b6102c0908fe102323b540028ff106924024695814d051e01ec04d8055016e214c0088021022e3ec41e185710b36231c1b78371080e119424d8191200e179c7af81ff0aae09840ec86cf148d3ec6251805b200604841a48d2b00f240142c18fb11f261304805889d200e15dc203845706e6195c23985b5206213727c9cf9309fd3ec61a484bb08ca402c44e90071f5f15dc20383729f27128c1a4840508ae195c2da81bd115a15fc3dd837310fe11cc26e440b800a0a3c05f805900aa102c8a28f93017639727c9c28f228a02ec72c8cad1daf0ee41a58851070a14ec2a284bf0972231c27f83fb07c200441b748c7880a114a205c8c7040a001405f807b00b20464090840b1f563e5c72e8ecf1f4a3f241118fcf1a2e0d2c1478055016e214c0088021022e128c25f84c309723f4c27f8e631cca3f3444e8e959f96399e1dd90ec9ccb15dc20783729cc711cc2488e7d04ca3f42205c20500f6016402a8e57081639641dc807b00b2015488488511cc2167c2d18e651cce22747318e91880e1a1422a440b840a0d2c1478055044602dc42991090022008408b84bf098612e420583b910a214ec1b78407080a13fc68f8d1b1a46227468e440b9f66344c7d78fb509fe22747d886850816115a72bc34b1f26395c68783b9016e214c4288385002214ec25f84b906de0dc428784fe9c970ee474848c7800a02fc03d80790012000408c81211c96231c7388e2b1d0208740cb818b1d523a9c727858322cd231e02a85a704363fcc76b900f118e4044749c3bb10a139f6003800122411fa646c87e8918f086c11690151fc6169c10285ab037a15fc0288d2d069601541c58853094612fc26184b9203213fc44e9013081e0dcc239849109ba405c44082650aba1a6436087bf118d392e02a85a7000a01ec7fc821b032e392c8ac8e909c97169c03d80051ff2062c10d821d02420464713c34b00aa0024000885107160ee42618e271d2639f47258e950b16459e2b0826122cb16cc0ad915ba27e22aa7fcc0550b4e3fe4736915987722142899c57f00a20dba7fcc0550b4e08141a5822d2212214c428838b077212fc26184b91a523fec7fb8ffd09fe22747fc840b08ae1a047ff489d8b16002c004855b0cb2176c2d988a90f66227445a85390dea18ea42ac88f10a93b1602c805700aa02fc78891091e2a0d2c03d847f01ba39d42518f191d33167c1c54005800a0a3c05f805700b2016c02a8e991d8a3cf48a28f109d8b02fc03d805900b6015408c913320023ee4846814d031216842cd818b21223b148475133817e01ec02c8055228a39747e48ecf016a008408b84a301b93a66002828f00f6015c02c805b00aa3a648998f251e1e05340c485a10b36062c7a28f4110123c1a899c28f000a3a6402b805900aa451405d8e309d33046489980bb1d31037623f800700020372890c0e12242137289fc8d910053b1673a880908fe3b1274cc07b00b2016c02a8e5b1d3238a40a6818908fe16842cd8e9f1cea3a6a899c055228a0d2c03d805900aa002c00091090176397c7118e6108fe157c73a83591cca213c2cf87b7071621f4898c4a309b9449e09b82f8a24b01ec02b80591cea44fc404847d07de3c0c78d8f17029601342bc81f1050605b2884c3bf21db166442848098b06157c0048001227e16cc05188b102b21f063e088089d73399473cc47f1ce9086610c821305f139d600580010abe160c73c4005800a02fc03d805700b2016c1f687b9023239d475c8e9704363ee275cc0550016000442885810b4e16647678fc91f9611fc742c55f1cf316cc88c83589ceb0d4405f807b00b201e402a800700020f441e5859906960e2c25181971d9e3f2423f80dd89ba21f446c87e901b90fb61a8805700b2016c03c8055001600048008f271f2e0d2c08c85a71dae403c428838b08fe0f4425181911ec215ac73c400587da001473a4e2d843a3ae48b98e85226238b275cd161227e)) (q (ReplayFast.packedGroup 6 0x7dc78683b91d22214478b85a30bb619642ad87711e3a16dc34c88a91e361ecc45a863b0efe3c7c34682258e821eb20fbc05700b23c2c03d8809033e3c0a06ec05900ae01548848f151e160adc2d1885107723c4c78691251d8a3b02002c00b000e037402c805700aa442478a8f0b000a01ec0cf8f0310123c341dc82d716fd037602a800700ae016400591091e1608fc06e8f0d0772116206ec05700b23c4c78a8f0b00f24494096400b8016169c1a5800700f6015c02a80dd03ee45140cb82251c7e38ec33c81ff0716214432787230772177c7208e351c7a0fbc8b0422581ba001c005805500ae07dc05e41ff8cf219420fbc21b043a38fa06ec00b000e015c797800700ae38cc02a822d0179002e00580dd0316065c003807b00ae002400081f71c7638bc2c185610b6622ac3db880302b207540ec82430d0a38f20fbc055017a0376005821b02f6002c003807b00ae102c0cb818b1c762024717400b8b4e0d2c003805700b2016c02a8e330fae44241c583b91e56128c7948f23017a001c02b8e3300f60894115858319ba053488d800b101203741f7847d1e0a3b0c7968f31009a0a0c2ba816d02f607dc17c80d1119d001e05f805900b601540ff80071d2e40044198fb8800f07fc02c805b0f763e5472d80071f82124611180ba800f07fc02c805b0f76396c02a800701791236246849109fd001e0ff805900b61eec00381211f45001e02c805b03fe1eec7ca88c7000a01ec02c805b1cb6015405b805b00b204647668fbb000e3ef47eb80250022016402d8e6d04c2397c7d440078046004402c805b1cf23ec47d48f570afe389c02c805b1cb608541958d1504b2092c00382f9090207b47e148c783fe016402d87bb02423e8c463805500b601640ff87bb017a396a463c2bb03fe016402d87bb1cb63e5403d8055016e004401080230232045c7668fbb094603747d484a3047e3f4474547bb83fe016c02a814d0f7639bc4638e9f043a16840cb81891d360ab4750858500b639bc0cb8e9b00f60024000818b1c9a15842d988ab0f6e200c0ac81d503b2090c3428e9c918f07fc02d87bb1c5239ba3ddc7bb118d397e00383c30ae2395e2398370918f015405d80b7004205ec08b47bb80aa1eec419c21b01791eee25181ff000a01ec04d805b023204840898ed5200603747f880bb044a08b402a80b710a600443dd83c316fe174422c47bb80b640247f08ed500f240147d88f5f0afe402480285830692400c7f08d2b094605340bf88c71f26130480587bb057e09648af816c8f7720bc41987b30f76232c4568e238e0614b42d948c7869211ac23285571f660dca25cc021016d002e00580011d0907fe0ff80bf00f601644638e231cba048408c8ecf0972395a72cc25305f1395e7d2834b00aa02ec1c580b7043e088c29d854b0b46166400880211f9e3f2c08b8fb105623d641258e27847605b225ccfc902423e9408c8ecf094603747d584b9097e128c68b834b00aa02ec05b8853042a088c008802309fe3f3c7318e651f9a179c74a834b1f621dc47ac86970afe155c1be83709c4707fc02c8e271cbe04647118e571cb1398636d874c9cb30164656834b00f601548848ed70716398472c859f1d71395e0ff80591c4e397c08c8e23195a01ec02a84a301ba3b5c72c4e2780aa02dc0118011118e02ec10f9109024207fc1a58079037208fc11d8e251c4e044c1c5853b0b4605b4725c24b0561389e02a80b70042214c08c809b022e12fc25c8a769c4b145c22b48c7823207fc1a580bf00f6016402a8f971d963e6472b847f22123e6c73a80dd1f3a128c74c428186020ce20f6c57b00a207b4140816c83ff07fc2d388c690ff44fc41847718b06002c00485db0cb2156c1f6c539219a16d20ffc3ed03fe02fc03d8055228a086c10e81970316064c7408ea91d4e393c08c8fb11c550fb62d388c703fe02fc1f68ff31ce2169c03d807900aa4514116822b1d2604840de8051201e048480890150b0634b41a5838b10a6128c25f84c3097213fc3b886570d2216d473288ad08e61fa63dd887f09b91dc669684ff0f36406c3d687ab0ee21d32003c00700021fa415f43ed83fe02fc03d83ec83ff07fc2d38055228a231e1a5805502260e2a0ffc1ff0b4e064c0c58197043a3894463807b023201544288e271c9538962d3834b00aa38941c54e6d8ad6002c000847f04c20d648a182be9c4b130c0ff88c700aa442471281132289389603d8e249c5b0bfc865479b8eba1e6a712c23f0326046471683e308ad231e10d80ba83ff01540ff8caf118e3b5c73648c783fe169c03d834b00aa0e2c73984a30232037471241ff8b4e05341a5800500f6015405d885310a20e2c116822504560ee425184bf098612e40ff8ffd1ff634a427f811322123fdc2c58d29016e00840908fdf0a2e115c32b85b5115222b43d987bb119620cc38182bf0d2e096412b9126913b22dc41941ff80aa169c1a5838b017608b426184a300aa442403d8119113a07fc81080dd1dbd227676d80dd203907fe2c181ff22360f8c1f78457203e1a0481341ff83fe45841f183ef01ba115c76e86811dc907fe73c8ee2800b0a3c05f807b00ae016402d80550012000400281ff113a3cf471b8f391e4a3c3c10d814d031214ec2a285810b36062c7a08f070ac216cc45587b7100605640ea81d91cfe) (ReplayFast.packedGroup 6 0xa9e15382ab05f143a641e88d2a19b236444f85389197235c465427d892a09f437550919d8a393a803c00302113e8e8038f689ccb166473283bb1eda0d040198fa29ccb0d2c1c4913108e63992821c14900b23a5e2c88e96a0630eec2eb5021868200cc1ac50198bbe193a809c8111fc13f4e33585950c9d1a5e2c9814902ee08141a185971fa6153434b85390c6e3e04335864ea0171f3c46c884f202643b41dd8f6d068200cc1ac847f20163b1c7c2829d202f04747845015835a3d82805c3412015404e02c81490f9e1f4c46c888f109e20440bc85350b223e1487683bb1eda402e01983591f4a11fc3978f8304fa3b1a7fdc28f052a3fec804c4c31e11401e3a28f869ccb11f42408f6d1cca3b1a7fec1d105f13fee2cc834b07121cb41dd869f1eda3fe47c147059eda0eec1c347018e0a14cc3804ff980663e92397c03306b23e942398f830ade1cba7f0c1490b2605e27ebc8df1126148a7dcc5970b2605241a187cf0faa1f4c7dc88d9107a223c339889f10c220447c08fd30bb61a5c29c4fd3868605242c9817906f60a3c251872c9f73164c0a483430f9e1f543e988d9107a223c44f886110220dec0bb84a3040a1cb42a686970c9e14e42ed8f8083e70d0c2c784a506f5076639c8f8680cb01540f98dbd00d201940338f731e1207647dc839d1ef53ee67bd8343094e3ee41bd41f383e63f361da8f7a9e833d0440941f39efe01540f9807500e63d6478485891f9a3b1c7e8c02f1f9f01f43ea883d116216ca7e6cfcd024e3da27e6c589052a3c8c73c8fbe83e707cc7b98587068601547bd807d0faa20f4430837b1f96129c7844fcb80d6393a0f9cf73005e3b1c7bd85870686015478188a911ae21641bd84a702323c220f3c1f303ce0be27e2c88f10213f0e0fa80b307c6104c7b6803306ad3f0600780190ab63dfc2af81f51eda104c0594fbf8ab616ca7dec59d0e62153432a4fb98b663ece71f88a89f6300bc08c8ec69f4b0d042b38fa388fa0d627cec1971ec13e6e3e8807d1e7a39b674d8e4e899b0d2c1de8e6c8997132c27984cc9da301d47684f9788ca13227cac69f0af6155a7c9c1251d8d3d5e23f83589e8f0d2487b4f4580ae0424001807c9e870a747914f41907a22c42d74f3d806200b47004f319e222172797c58f09620dea796cf0300b63cae457807d1e4f223c3e942b78b4601a41c442b5856a0bb415b4f25807e3b0a71ac1471c693c8e0a48f189e3f052414b81791cf216d278ec14902ee3c6e73f807c9e33162402e81789e2f1a7c39b872c87070d2c1c14f158292032c14a817902123c4e4078f11916e1fc2146c06f070d03ee0b280fb05170a34173828a9e1b1d5c194878114ab43540a048cd81e2144c24d47bf8a721bf444f88d911991bbe18082fd05fe2952374c4f109d60cb43cb407b8e2201ea313c31b0f7d14fe377853f0dd1188e313853d0c453c1e3aa850d01461fb42fc81e11e0b238c40cc8bf10312076425881c9e07161c2d94ef38e663e1a771c57f02d9123e24784fe8f8710fc3e14edf8d3e1b9a76ec69f0af61b9a76dc3490afe05b407580f9005202a41b94ed786560aba767c43f1d9d3b562bb84130c4d3b3e3188ea89d9b083c3ab90e883b3161c2c48fb882b3051c01a81d902b13b2e07c82889d8b023c05a4ec3811e02ca760c75d0eb61ea2397c69f0dd51cae39585470e5d3ae60a68ea18b4a0622477c8ef105b23544164e9f8e521c9c15684c69d3b119c35548c391b2230a74dc08f016d3a660a781cb00513a5e14b81789d2b00742ab4e93868601841bd4e91900a231645b88c49d17092c17c4e85829a16842ab4e7fa1e61f32401c80311b21f3a73cd0f3115139d642c88d70f9912e600d84b89cdf0ecc1cc8c7e99a7352c1308cd290ef235443b4e6d808a0dc2352c5570ebe1a9427f415d828e00d42b0815c9ccb013c1b84e63887a313272fc00d1002235c3d84e5b8a0e1d92720c34106ad38fe46b88589c7b051c0ac47678eaa1d9a71dc755060a1d9a71bc75f1c6d38e61a0855f074a0d5a71bc6a109fd38d613085610072056a719c55f075216ca405c2bf1016235c41740958392025405a4e318dc21de2714c3d50a0a0fca713c44501891efe3df8524919f1d7428d87230f2d231e1928142916b0c6414048098dba1b2c2ab47ed860e17e43b547d78a4e1efe19c83f9912e226442343f587ea138c1fc47bb8a06135c29047b98eb61444369877c8ef714543bd47b78eb61de43bd869f0aea155a3d9c5e307c1102e039840a8ee3149c3c1863ba1a62242205c34b0986168c1c541f7865e1e6a004c57106d5001e2b08158800b001c02b800500b601647878f251c6e086c0cb8f4103ee3d1405f8f3d03fe00242c28f470f0e3d220fbc00700ae001402d80591e1e3c940cb8f410b06002203dc32d0f2900260038057000a016c02c8f0f1e4a38dc10d81971e8202fc79e807b001200040c58f070ac216cc45587b7100605640ea81d904861a147a14005800e02fc02b805900aa00147938e390f7202f2005c7bf0fd90016003807b00ae016402a800b1e1638c48848f15000a3c642cf82230cf207fc428864f0772177c7868f1707de458478e87871e3d001602c800b000e015c02a8e31000a02f206ec68d08b1001602c800b000e015c02a8e3122123c542c18f0b00f6081410f800501ba))) (q (q (ReplayFast.packedGroup 6 0x3dfc32b814d0b4e062476a81f71f0e1dbc3d5438b9ef636f405e8065094616ac7b983cf0686161c02d837b1de6217c42c8f6d111e235c45787cd0b663efc03e85591efe20d479e406580ca218408e80651ec236f40c98f5900b221846de8f7b1e2e3e147638fb11ee601cc1a580bd0b0a01948af8ef30faa3db441e88b10b663efc2da85590aba3dfc32b8f8307160e142a385451f0e1dbc3a0861d06ba1b9234bc6970fe53ec602d81f31cea457a78bc86100ca446c0328861054a3d846de80bd1f623dcc2d18f1703263e0c7ac855d0b1201647e84fb1805e02f402d8f2d22be15747e18f831f623d62430cf0900ca42447ac8dbd1ef6015c89380bd0b121f543e9883d111e22c440885b31e8615747c288611f0542460328f2383263d82430c0bd1f623d642c487d50fa620f4447886110223c8c1478f170b463dcc7e0c34322b93ec62d282a31e2d3bce0198f2b1c653b560a6821d0bbe0624326828f0efe1bfa3f9c1f51da9019605e85ab00ca06e2249c4a90fe501968988064891f124c2474e57809e02f42d98fbf0ab215747bf8f830d3e12547ca83730c063bcc37240659ef636f47b480bd0b563dcc1e7805b00ca3c2472b8f851f823d647d88fc3829202f42c387d50fa620f444788b110223efc2da81771efe195c1028fc29caf016c05e858703e6129442f88591352223c46b88af0f9a21ec2d98e3300fa13742ac8f6d0056395a7e0cf611f823a82032cdbd1ee6016c05e85ab079e3dec7b08673094e3d640328fc115b51fce14c87f31c471614711435986820d627d1c14902f1213e0a485891f45019610280bd0b0e0d0c6de805b06f6216446b87cd10b62364427807d00563cf40329090a2cb0c3417c4fc38c623e042ce90189d4301c40a682ad1d413f0610d8e4e80cb3d846de80bd00323f047e180649c4722c44698e228fe720f43ea87f31e8945862ae8f02a2bf00bc03e4fb19f6201f28aec4a706f53f5e2448fd710e909f634f857b04f9451e2ef87870c9544c603a9146a01712f48055013902614e441e88a69f270d2c03984c307113c5602e8f14817b3e4c89880bc9efb01642c89012817b3e4c05e838d21da3df28acc26522870a5c4058e649f273dcc05e8f7d1ef60e7c6de81af1ec120de78a8f92833723ac41b82e2817b02f40cd913180de393a3f7c5cb0aad066e05e8f7d0fde04ac0cd50e9890213720cdcf7d033602f27e5c69f0e4d066e3f7812103363d643f780551e1236f47b9859306863dec253837b10b2235c3e691268337066c3f74673894e19ca335c56d0bbe19ac31047ef9f961fba818c54d0c9d19ce1a186728fdf1fbc7b94f9d861a0a123f7cf091ed20d0c02a8f7b094e3e747ac86738b261fbc1c3c2951fc102f67be80bd1b7a0e1c339501580ba164478a46978ede3e1a339c0bd1b7a3df40958f730ce63da402f8696870f0d2c2cc83c1070d404e73286990e0643a440944a18e2e0ad224ec49d09da128274bc0611d2d3fee38b84ca9cdb0d241b847ef8e5e0dea396c53d0c9d1c1627c84f509891a5e1a1819d1eb205242c982950d2e05e2339c11f1e1114c646b87ee817b3df480a80bc83b345bc05a40bd9ed21cb405e87050b320d2c0ec85310a563e747ac805900fa1f4c44788111cca05e47c286730e6a0e247c183bb0ace3db2396c0bd0e0a07647368e01000a3e7403e8f590fa6223c40890091cca3c247c287050b320d2c298852b09860e241dd8f6d0ace3e0c34f872d051e0ab47ac80591ff54026298852b1f470a540bc48358692012c41a40bd9ee602f47b047f1840a02ea05ec1d90a56065c0d68f591ed21fc405e4e9783e61cbc73240bd80b63c7410280bd1c9d14d624086c083b314d40ec8fa29ccb052474b41d99ec214d42e585d50b82065c7ac814900b207647b9834b071219cc382807d0f9e1f543e988d9107a223c4278883102205e42c88f850e6a3dec7328f828ce70a5c14a90091f0907667b081971eb2016429a81d91f0a19cc818487da02602ea270c84f08fe236443e84e08bf7176c2fd46738ce6204a34bc813107a21841bd84a71ef5042606581088a6b14d40028e4f1d36380229acf9d1eb21a5c7b985351f0a1c147b08f1b206316440a48179052e06b47b44ffb9e3605e2382c59906961c1234bc697005e3cf40978ec68d2f14d402d869700f93f161a1829d1e5e3f84397cfc510bd1a5e7c287d50ce720f443082ab1ef514d67b081971eb206b47b486731ee61cbc29a46739ec219cc0d68f69032e3d6402c8697113e1fc60018fb10fe23dea44fc05900f91a5e3e787d50fa6236441e888f113e218440886969f73213c46c8f9b8f9e01f241ac41306dd19ce7ce8f591f363dcc39786731ec11cbe1a5859719fe00ac0198f3d1eda15c41dd838906de12dc25e84118822100427f46739ef6016429a8fb91ed114d67bd805900fa1f3c3e988d9111e213c40888351ff601640a4859702f20afc29a858d04b23e0439786731eda15c4818470580661c12805c4b709fd3ee6805807c9f373e747ac80591efe3dec7b08fb900b23e6c7b49127824e01f40178ec69f3701647cd47f18fe23c22809c2051e393e6e03e80030fe23ec478447f180b20a5425381090fe222dc7cd4fb98fa63ee4447828f2025449610280b8a24323644278fa4a237047476350f78e0e155a155c05b03e5) (ReplayFast.packedGroup 6 0x3db689d88049ec33d840d790bc9ed316240ca8fda9ec306540d581a11f1a3f6c82b8f611dfe38d44038855092642d27b0c11b1ea20174717c2951c5d3d7e0478063016d3d661d490b49eaf06847c685610b653d1e1118ec49e7b16240bb441f80b2457a20cc41909de107a1aac03b06a93cc62c9806121e644940bb4f2f80be3f02796c6c50aad3c8e2928f1f8fca224a78ec24b05093c6612985649e2f07442ab4e63892a0dca729c7391ecd39462278e629c730f9c71c435588fe0d52726c32d05f1392677084de9c8b017442744e189c2124a084c089021138be2af81789c4715742d94e218ace0d62084c7eb1c46047c7298e2f1ca23934253805f024a04ac710819d1c92391414a859302123cc41bd4e538fd6388c08f80551c5e394c7288e4d0b0e129c02f837b10ba38fc77088a909be113c2db4e9d88fe3a72789c6710bad3c262cb87351f953c1e24c84f9082d3bce1b7836d0af6126a2dbc5b70a5616d2771c4951e8d1fae03487ea9db72fec0838b7e9d3f01a47004e2380fe3a7c7118e0100aa3d7c1cb8f629d3f06bc711c0551d3e01a47114ed587ba0262763ccfd09fd3a7e02a87eb1c453a7673c855f007622ac89b83589cf3157c2d84e578e5e2362727c7510d3e1d3a711ce231eea0e647c44e3189e6126a714ce291eea0e3c7b74e2987460e5c7b54e23875e0e5c7bb43898b4e0e22700c599071136f62d28e9e99ff162478f48eb80b23c7246fc3a11e59235e0a58eda86af0d041ab44b78b1212da46ac059228519ce030867291a30c1c78348c1860e43f2409c349102522fe1ce9160916f0a5c7be48a780b24562452c05d2011228e1a48f94914301847e2489986863cba1c3c061070d001e0a380068fdb1d543f648978eb638c2447c4311c511db63aa876c82af051c0ab4155828e05520adc14702b50d561a0835486b70d041ad484b857a43e20b9c14902e50dee1a1837a82ef05240bb4175829205d23c2c7570f091e063ab87808ed31d543b4476b8eaa1daa3c1c7570f05124e1d484928f63212c3d847ff90961ffa434c899112d20f644c88688fab20f43ea47bd911e1ef2440c88f1101217e447885e8fb3223c3ec4867917e219a431c8bf10c51f7e45f87de8d3b235434e482b91aa20aa3f2c8df0fc91f8e46f87e290cb237c432483991d620e2066c8eb0199223645b88d0801b235c006469d91821a7229cc8a70a71222e45285389113228c29c4887914214e2274c88d09d1221644484e89077222c2744839910a13a23f2c88709d10b8e41d82e28fc720e417140cd8fc603323d8c7e5019900363d8800c8f7b1ef400648d980c23f82155c39f05550a361a5828c91a7052c77145658ebe3a720acc56502b11ece1a687b28ef71d6c3bd41ed829607b2004c34900111aae3af86aa83a7053c0e947938eba1e4a3cbc75d0f2d1e663ae879887c30d341f0416d829605b21b6c34906d90dce1a483728bcf1d842f347798eb61de23bbc75b0eed1dd63ad877487130d2c1c4425782a2095a238c34f08e11df63ad877c86df0d241b7436b86920daa467c5a31f2522c619688ce910701d48a2487b869244ca41bc515220d204e204836e8dfb0bcc17782b0817b1194262405580aa047c05e452f875214ba1c5c7ad0da61eaa0bcc58902920e2c0bc40bd80aa02f40ca8f60899b0ef442840bd8dfa02f21c2c6590b590dc602e814902123c4c78c42b78696128c1c240bd80aa3c247ac805d06e202f42c48f69099a0e347bd883706960adc02a44cd9ef63c241b8834b00aa02f47b4887b1eb205242c482951e32204c41e8883116238cc2d98f6d0ab20ef4266847309ba0ade25184a9056e3e1243dcf61032a015243ac06910a1124e01d849290b3167c42848358aee20d23f9c32b21a11f4e41e881286e3015409283708f6b0f7420d4357806e028c1ab46fd8256015234bc51b03ed0dc67b980bd1ef60e7476385870686015434b8f09094e0dec42c88d710f61374239848108fe3e0c7b6857b0692011404483708d2f047c02a452f807638cc88c8492896f39941c5ce790b6501566de80bd1f9a015213ec487044b224c032c8df10e901566de84b71eb2016402a80651d8e405c0328ec71b7a3dec02a84b71eb202f42c48f611de63db411285b30b6a3efc2ae86571efe3e0c34b8f3d00fa1f4c44788111e863e1439b827c844b019476a8ec680cb36f47bd806500aa0e2c25b8f59017a1624251915f0faa20f444188b111a643a42d985b51f0614b432b852f1e12130c7c286fd0efe08947c3452f9b7a0e2c25b8f59017a16248af87d5107a22c42d981490fa6223c4088177040a14bc3e788d90f6a00bc065800d0116393c3b9c06f016912de791805489270d042af8f56831300cc03e40559ec236f40c4805500b23d64727821b000a3b1470041898fe604641c580bd0b56062403a81b88313019405e8f7b1ed20e2c6de8f0909263e1471185a3096e12f43f9834b1ec233fc76a8e570a56160c2c485b71f023d6432b821d03121c5c391864d0bca178c15384ff1f0e1dcc3d34e57817a3bcc72b8f6c9dab36f4457888f0fa601f40978f3c9c4702f42d58861829a06e23f9cf6907163dec6de80bd00ca128c7b08ec722be1f543e9883d111e220c45888d3102243a47c1812d098612fc0398f850b0a399471185b31f7e16d47ac828f0a5a)) (q (ReplayFast.packedGroup 6 0x225e288830d112d1fa625287e903e547de0bd82cb0375182e168812c8bff17fc3058556a3eb0d3c1a584c6a31f1e8c8c751f38f460c4c28c91d122721b148f24843866e20b442151f18ec2178c27f51ef829e053411751ed88a20d841e851eb88ca12628f4c283238d479e28283f6a3cb18242fe8556a3c71b3436f85569d9b070476651e18a8e14ec3754ecd864e18e476651df847e05ec76b81bb05e619c411851dd887a050c8a88528a3b715ec7718e6d23b302bc09d51d789f213d426451d5828607968a8852483bf079416d81dea3a741cc6f58395211d47461898778a39f1ecc27f50b58a1a42d48c851cd8a32463a8e5c0ef0515472617f91928a9b15d430f854d0dd9471e2be816ca38b05f40d942378e1e146c3cb4233846e0bbc11951c38c1e10528e0c45f107146fe0bd82b4a37b19148d951a38e46468a8ddcb35057a2dfa8dcc53f206946de0788498a36b05ec37e8230a31710cc8c542a7854e06e28d9c32f0f3146c68648780a35f219c3fd50eb8c7243ac3c251ad82a607728d5c0e5235311b406b51a78382083a43bc87711c1469631791a0a347044c15951a186521e0a8cfc0ef050946767f4876f1fd5209e10788270851466e286876aa3331a9c8164825904a083a8cbc7110f2d20963fe8824a32b15f42bc877ca32707040f051918bf214343b6518f862644e23f6c50d0fd946363d0864500f50fde1ea83f6a3170c7431688e890ef21dc2455189830a3b5a8c3c60d0c02155a8c2c31d0f01460e18286b90ed14606194916ea2ff15dc736517d866a1da28bdc6f101fa0ad245dc8bb0ed523be4778780a2f303cc24d5107860a441c3b45177905a1fe28bac57b06dd45ce322832f046201b411a517188d2035a8b7c62d0f05459e8728768a2cb03bc144516182be0a1a8aec465098d456e1ea8428a2b301b401451458c5e23a2899c07f037944c63089138a25f2394434852091d323a43c150d78652435c3c051278b460e0a478c7570c7210a443788730f8a1f943ff88f1028a12bc3c2512590e2109288dc6390f05445e083837722da051262ac6fb18a9441e88b826ca1fb1e0c4388428a1f30bcc0fe50d190ee121a861c6fb0f01209e4138872a183168c43a483d907a239285ec3e109fd42d6471886707ed42be0bd822e9e1f1f142134e278146050c7138db58fbe1fea6d9cf0f1b6a018402f8db29b6b3c3c6e0805d1b693c3e02b805900b63c3a73ac059073e164c03e8e7506f53a7e1e08e9ea13f3e24131887ea12300f47c4912f1f49421e2c98176a0af1bac372824b22c940c6102828f09460762816c0d104ad405e10281d980d60762804c8071e4e3ad6002807c8b6b16d475a9009044640b2804c0bb1d693f8618f81c10fc620841074fdb80de21627e8c0331f723e92710c4851c413f3e10281fe9f9b16247194f8d8a8e40c27b0c07309913d4601783ab1ec1055613081549dff15fc7f04e1d8d46095a6fdc89d057d21f62bf805106e51ece04987b2909f22bc2db4833806201f23f8c54d0a7a1baa2dac84f1bf616d47ed80591d6a38743e690f310fa42f43f88f3c8b6b3ad42da8f5100e220cc8164e1d9dfe38744278dfb000a3f344278dfb1dfe3874016807c8b6b3f344278dfb1dfe3874016805700fa3f34860887d217a160c79388af1f1a42bc32e85b49f1b1f3471f8fcf1f1a3f34860887d217a160c85a8f2f213e3f4480b90870772402280bcf27115e430443e90bd0b0638ca804c7d11dc215fc0288e6d08e63f3415b84dc9fc301447364fcf90fa42f42b0884f1bf6015c7e68eff1c3a00b486085831f9d3f3643e90bd109e3f346fd4fd180de3ad277fc87d217a213c6fd8eff1f9b0ed485a40e181c2056a7e2c20504853bfe75a8eff213e01bc74d4fc38772204a77fceb5011e213c6fd805b218221f485e8583025e3bfc8af87cd1f863f6c03680b690fb21f48164f958ae20f0c4094ee3809e3b8a409c04b10253e1e2b88f869ccf01d47334f8984c63f127afc56f0e7e175a43ec87d1ebe3ad27b6c07321d93d7e4278dfb1f12427c7c98f95215d21f686081971fb616344278dfb1ebe38740168f6d10f93f2e2b58e409f2716647c94fc58ad2056a43ec87d1d693f0e87987f102ed3ec61ed85e690ff21fc15f4f6d909e37ec02c81971fb503867b680e09ebf43040cb8fdb0b1a213c6fd805903463e340d690571f623d7c0bb8f83040a3d4475a8fc180d63b127afc84f1bf600c44088f2700fa0e3485a83ab210e012c7af4fb1909e37ec8578f952182065c7ed858d109e37ec02c81a31f1a00c40d690571d6a023c7d8807d0f9a43cc7c18f5100d602d27d8c84f1bf608144754f95876242d27c9c3bf05193e264278dfb073e42d27c3c3bb06dd3e1601d826102b53e0e02e82951f453e0601e839302b6456c7814f7f84960cac1594f7d89d613227bdc30922153dde07990e69ee7043406b4f69807a15ac7b0826110ae1f040ad4f6188fe0d62427c84f20593d7e2b888129e2716547894f599e5e129c3f4c7e910b9213e4278eb49eaf01a4876484f835e42f442790871eb2213c7b09086909f022402281a11f1a06bc85e8f5f1c3a00d42b081ab20ae06547ed8f571dfe3b8c08d90c31ea2098c02e815b21ea213a7abc1ab20ae06bc85e90b503423e342b08f691c6a44fc4558f570b5e0ebc32b8459215d) (ReplayFast.packedGroup 6 0x14ec3965315839a0be2965c35f25954c4e17982e91e2d4c460be808303714c3e21f80c6a58b0f3496283cea61b059c04481bca617046414445c984960ac40c3930d26124c2c2e4874ca61b1b64364930b86163c5a984c24f0d554c1e483890b0aad4c162ea874ca60727fc5018556a60317c453f52ff8ed64bf693e88e6a5f70c2407c8513027607e414546978e1e1a5a956c6d925594be61268028a5ef145c95152f58c8e1924197875d25e70c2446e910d049e155a94ec50f06ba4a7424b52f1918e0c9441252ef83822342976c51702754bae04d813aa57f1c8495f52e9839e00a2973c41307a11f1e3e38846a5cb0c2c12592e3865e1d74390871b1e2f443478b82f8a5c3194c09d52df817639ea96bc31925ad4b7616892b0a3eb47d42ab52db80f20f3296cc37307a1025604a8ec522094b5e18b8ac0a5ab3a542ab80250171453e197914ea5a7093c17c4c27886a309a968c04b06e54b3e16a8be0a59b103422b52cb87a20f24034914aa593115c21f901aa58f0d7420a52c586be115a961c0f902754b063248556a57f1c6c2ab52bd886a031a95dc17b011206ea958d2b116b94ae605183f7886a0fda95bc08907a14ad62fc9288a56707347d852b1964a4abe18090e2a55b1d443a585c921ed4aa618b83348d2319142e9823f0d214a5618d81429c3f145c70f5283861e02c410050f98c8e3ec270fc30f0162049c09d47598c8a08f434741dd96be31946338759255a14042788be50602387c2f4876b11c6239c40c87c9252a173c45a833916060b7418b92a9047e2e8c54e817b03ba054c0da4e1f98ce1d645f28e1f21f22a7495783010fda234447382dd24fb1f2419c50f997ca4a0c87c4e1f97ca319c3d58c6125622a742f881350a2e49f470f52b189e20c049548339108243948cd92af8a2e30aa956c2d518c94aae0e685e6a5530c6418b8b030fe62e8a3acc75918c949fe2e9927ea54f0aec19d52a5820e0502951c0ef02754a7627c8414a3db0c2407c80b10275466e2f7919aa35b03cc24e475998ce2f9418092950b9e0b548f685e925064a743b588e311ce20643e488b506722c0c16e8317047e2e8c125817b0eb206d48d68a9ca53b14342858c2b254230fa8f6c2d50b9e2f941808a1714264a0c87c8a9d253a02245d183170672210487287ed18560c2c8b080ef08a247b4126813b025a0f3c054807300514a8607c929ea1f3090487c529da5064a7294fc35d09394a5663387ab05aa4a5294ec24b22c14a6e2ab928b030e0ac294cc1670aad4a5694a92978baa1d4294acbe525070c04941929391ce1f24948c31b06714a3e2329178a5071ab436d92830ed14a360a981dea5171c2c38a8556a513028c0f0528780f20322942c12f05094a0e2858c3ea50303bc185813aa4ff0904044815f037949ee184927aa4fb028c615527b847a05ac93cc1c903f949d631f86430aad445e19091169c4f0c947135145864e45123b8c7570ee1486e2c4921aa4030e7c9004159806a05627c0c56b1f0113861d484e091af013c46b51e98db647a21b5c57b06d545e62899178870b160c1c2525b8aba481291bc569246d468e19691a2a3cf11948db51658862479a8b0c30b22c91d661849160883f0ed420f41558072055234ec7590d39464611d9274a1870c8c861518f861a496a7e5c03d1f95421e0309086a30714648c74ff98a16460a710c3ab1ff100ee01d8e2091330c1c8c8405f80be2262921c3351c7509de2bc924281a309dc0684e638af6398a8e8c51923a10e2603a838891a7014446952778eb60c4c3be86150c0613fc2358556a303460431d833ca4eb0cbc324817f222949ce28284430a4d49c643d883503f503de07b813aa3d3092c07c91e8a4df0ca43c0526d861a03cc37082889daf05ec76b51db85fe0cca1b5c36b0a2e476a935d0db21a6050414c8780a4cf499c2ab875f049e2372934c24d22b1499e0bf8643222949960a18db5018d498e292863b0f0112d626884b4a15f0cac8575261863a451292fc3d50a1213a292ec4eb09e645e636d9178a4b71b543bb525985e60b9c92bc15f03f945661188235011e456287cc30905a6057c87c9160a4ab0bbc17282410c260802929c70f0e95494606287db249f436c0a1524d809e123c8bf524b8c361dea924c32f0c8a1e52923c6c90aad43de38690f6a48b0a140758e98a48701240fc816c881f0ffc20784fea48300cc2af88dea47f0cbc05d523da2da04fa91dc0310ac2237a068c0d11c393cf602c8f3c9cc7013c73143858ab60e127abc3c71ead48e62cf864aa46f099c0ad5235801e2142919c29502f148c63698778a45f101c30e522d80d6045a74ec3a91d3948ae01e856b1c793a5600f8e949f0b15ac7c252298772489a8a4d1490ed5489e203887aa44b0dfc26352238cfe15b431052218b3a193a90fc375079903862b4826701c1487687a8e3ca437156c2d8521990322112878d0db21e1485e38784c4a42b0e7c3395213894e39d2901c5931e291fae26487ea878b15dc02283c5240548462ef8fd2a41f1e743bc520d8d8a1aaa8f4c2c90511451e02691e88cdb19b42ce91469d6b00b475a520b80b60dea904c5df1d09481e1a4834b079948162c285b2a407101c1b7520180b601f28ffc5450c4947f63e08538a013129473a4159a01205628fdc3ef075a39028fcc31b066d)))) (q (q (q (ReplayFast.packedGroup 6 0x96489986d50dc21b7c1b9809505c21eb48e681f503f23b947f78fff1ece0554402913b26b6000a170c1c9061a184411e9256812b22e489986d50b920b8404a513381de0c3493f409581de0c3428c813b0efe1eb48e6860503ea07e462e8aff0c5e39ec81980950c9a165489942e181de22e418682e104964cb2170c8b901de0c3428c813b0eb617243bf833105c24a12988d24f107e0cea942d28505f14b5e0e09288a56318443d1918e85c3184417048b9a55e172445c8a9b05fe4c5245cd35905aa4abc077830b25ba30a45078a0b0b920c743bf92b118be1eac223815f050a0bcc12688b9160208ec80d910508b6029c05685d5262200a245cd2dd1852111c317924f0fb622e433285e90ca6080a958ca0f14160b54077830b02be09042e88285037a44cc179824d010a00a40539104a55b1b6c946c0f30515172661382d50b921b54186925d255a2a7417f851923a21df4946831b25614ab62e4830d184e1b5416a80ef24ff14648e5813b03f21df292ec6d50f3a47422e4c5c9255e4d24957925d15360bfc5d0831721c14976077830b255e2e8418b8c670b924b74614925d02860f5421a87fb0fbe1f140628429013618a409d84eb2365497695785c901de0c2c96e8c2903922e8418b8c67184e1e8462f844702861fec3ef80c5013608ec88250fb8c92191c97945c9984e0b5495785c9049643ec36a9160a1f7319c580832d0e220c64158816f118e1fec86d8823107e082c16d83388b93309c16a92d7061603bc2e486d50a3247448e5813b0efa1e7404d81f90bd22c0c8e48a9c8b934b5c61392af18ce172454d881f85fe43823fcc5f31851172695780ef06164b5c16a92dd24ba30a498e85c918be1fe430e85df26ba026c09d84eb255a1e623fcd2af01de0c2c96e8c291602172462f844717424b5c16a87f90136207c06247f986164d9c87d45c985aa057c120927f0ba2172489987f90c82455a98ed2af160203bc18592dd18520b5492e8ba125ae1e8462f8447103e031404d813b09d64d9c87d861d0bbe4c7439992ad0f354d9e179932ca693092c185832b01de0b1c14291610afa319c50792e326914ac640b92b0a6cb10fc9284c27984e4d6254cc33905fe2a62613cc2726c72a649b0c2ff21c54d7e03580630259309e077830b0a3204ec96e831b0136309c9284f259e4a06ea9aec44724a14d6e23f9026903f1f6c3ef90db103e211409e833b06720a5416d820aa51b03bc18585190276026c2f4876f25194d669578c62a39347249278814a6af43fc3db535582ca0a129a9c6e1253d4d4621f80c4a69f183c3bd534d876a300a9a5d2eb01914d260bd82b0a4d3044c784811f23ed038e088837f0995037e17682f324d1000e071800301bd4d1e52a926ea68b13b427c841ca6871744347534182a24be299fc83f267b436c94a533b81de4b7299cc301262b0c7487052f78a024baa976c76126291f1e3e380c6909349ac42452e18b9e1d32946d28d23954b7605892eca58b057c14552b190820ce2956c2ed265949760b586d9051549663d0807aa45b10e43f0c7e10ff520b621c8377084d1fe63d085d10d1e1a4c30984528cc743740a045c98ba209040af81b4863f119446642e1848249620eed2af0d222f7c96e92b103ba198c536831f255e4ac434881dd25ba0b843318a6d17be17c43fc8ad1065a261c3ae882d0e2207dc27985c8905b2f7c2f887af255a46cc16e84eb0cce10fc3ee80c5061603bc97547f98382199c3fb88c685c3198c5368bdf05c20c7e31487c285c32dc418f832f17be198c53685f1060e0b840fb87950f5e0c8492e814317961fdc28590e50ed50b865b8831f065e2f7c3318a6d0be21d743788321255a1a5c5ea810702821fdc3fc8667105a06fc17082a1061603bc0b782f904720934044922d02594ab65ef87af236613ac21f81430ff60c2c07787df25c10c7e568831f0cc629b45ef85f115a2070433392478fee050a333c307102e078495a809b177e0c2c97b4663a33e2dc41908663267218a43248647255a2f7c21f81430ff61f142158375117a260c4c3926500f22f8492385ab0ccd491e3a692c5248d4ab63238983130e1e1c9568be0a6734ce433148dd849a237299cc1c9065e455411d9115220a05f474d466396e22f7c5688321061210fc31888c724ca4bc43fd8079037e1f7c41188bd018a084404d816f02be080c0dc85e90b56198a956d2ad21ed4cde7ea8f4d052a412a991c7ed107b20f499153318276028c973c517177d476607a91d8a5771e843a74691a55e4b7495881dd26621a4495d824b065a29b44c189870eba2b4497781c1177e0c940a187fb1046082c0b7830b01de145c15782f9050a04ec087810b012205940144691a55e4cc496e92b103ba2dc4536933715a20c840a187f710ca4c8c5df830b01de145c09d84510ba602249738690a66f0c1c3aa92ef03820c7c5df830b01de145c09d88c701364cd63fb88170fc6076c122933382a60a12998d2dd24fe4ac2038c07102594cbe3568768a50b0c240f59284a39f04d405891cea33f0c24125919ea65b057c142532b8dca0a22075c0eb01ea00a2994c4eb02754aee2e9823f25754c9e1858ecaa64b1ab48b053238a1a17e495c53219d36441298fc0bb048639ea98ec15f23954c6e184919f82be467a98cc8b5107e4c5e86d88c68e5b) (ReplayFast.packedGroup 6 0xc2c038800301de29b45b892e72396054c5ef85f125a64bda973c071000629b45ef85f1060e2dc435693790ecd3c9679292c2a2cf4c8c5df4f25a2ce0bcc9ca830b018e01c400180ef14da3c943229173046a3a6c99192e702753c960018b7100e229b48b3824d05e605449ca80c717ca4dbc3148f2524594dbe5b88321130e03bc18581430fee43943f68bbf0a2e45048ac813aa2cf4b0c9b7807100062dc41909166a72b0bb418a800317c601c45f0916794da0c1c8b086ad0db62f2c285814322ce1fda9c9c14f029a08c29bcc7f5245901b611a823100da3a6a8f7c0b723dd4bde183881511b6077c97b876aa6ef15e430f536b82fe08ca9aac24b0db21b2494d4ffd8ec23ff29a4d31304694b8e125817b1dae0ac408c866725c523a6316843f11d14bc6232850f06ba125a977c43f0fc248b2969c321249d48b6190814285370c8c937829b0281483e3af92d2a3b3011c024828aa35f0c3436a920e9f6b143c7da40c785a2031a8a0c51706164762864c30b01eb03d49aa41dda1921a42063d379018e07748a0879f26ee070400192f117bd45069bc83252282000c9b55141818e0774468c7a326dd1a4617f8338818f1a449bc91af0006031c5ef4691a35e0774348800322811a469bc91af0efe0964348937703822344001922ca547052c0a88286a50b1b6c9935281864a4a128d7c00300e22b445368ecd17c907760ee800300e22b44536938d17bd465e28c928083bb000c0ee91cd06164d3c2f4889700e22b445368bcb177e142405188c7235e0fda0eec00303b93c1619691968ccf0a142be828883bb4a8c5ef8ad11e0a031e192807114da2f8c2f881c10efe096407781dd0cce2ec43ee87f7089a04f4063898181fa2602951cbe300e229b45688f050efe096434892ef245b2ec45df851706164a8c568809b245a231a782d3931e0a000c568934900e22b4453681c106164d3c9c78bbea727000c5f2538f864e18e421a83d5104d3c160389379064a4e3c78281c1000645845f182450eaa0c1c9c8c2e302853c163568f04a71f29b454d8a9d266b0c0486f93829e0b0c2c038800301de2f8c5688a6d17ca1d5418381c1064e3c145df85170276026c99a8142a71b0704978529981f24c9c145824f2531025604a814285c71ff4171538b8de21e164798784a71336d406053878a2a183c3be538582de0ac29c1c31d06714e060e081daa6ff1c44159537d8b9e1d429bdc7570eaa319a9bcc00315a14dde038800314d94dd63149258a56b0f9c7e54f05860e226478292b4a5e318c49785285a50a319a9b9c4eb09314dc638a874ea6df000c5f051ed8b2a47b29b6c43501894d9e0e4823b03f901c600192cf00e144ce190926480e301c400193672265019e0318067045d46260879188a6d72b445f2913b17bd4da65f281430ffa23cc88d53678daa2f82613c37310fa012c0fd4169861205a461353638b4219329a3c32904960ac454c931b8de203f49a3407180064b3c03882ed26354d6e31491a0a69309cc5ef533b8b721d3a990c46b0e121b2498452578e7e1e92922c11f1e6905ae08f84ca80e301c4922875d0fe6000c038924516e20c840b586290c8a2f7c21f933a82d701c40b59257039208d40369320a48b01c492b80031306261c922800324fd4c7686c8bdea4ff2f7c86c8be482d7000c967800300e2072492b9115045e18a493f8bdf263a05ac035843f15322dc4190933b82861fec3e2842907aa2efc996c30926754c766ff8be4a4ff44544c1898724fd495e11d8070a48b0724184815f24ae07f287dc8ed0f01397e1c98dda82d70724184875d016e3a6c01281fb02d6397a6ffc32921f52a6612582ae80e3000c9678070813f236c86990c280e3027c0018309130e260c54c815f00e2092c0c0828501ea37fa038c09f1532057c0779245037a166c0389156a4f7047c0d94a998006260c4c3809f02be06cc54c807f1bff057c1848dfea48b057c0a6830900ce2a648ab85491bff49ec88282f3248936ae6d58dff017e39c2372c6e5050d47b62cb879a9533057c1848041007e2a6204fc003259e027a8cfc51323d929562cb872888e311c427f498180f204b23b2c3292186041c52a4273864a44ea0aec27305f1040e74482951c8503fe12587110561027e0018241013e467c5b8409f80062f7c56883252276057c961825903ba000c5ef8bb1089a26144c092c30612075412c91cb01de1ab496e8bbf08b614342f780550eca236c47190db0fbe22f409e80c50cd203fc081809f02b94c462ea81b8a4f702b493d52c380062f8a87dd1150c5243ea942d13b18bd49fe306863f0c8649d43af92f2a4f70c2409780a725f20a12933d1770541495e306860124cd44ee31790fb82863c9686a91a09cbf0cbc87d460d8c1a49ea613c0ad03f505760ae80351cbd2a6688282f305091be628992c28deb1bd437c83ec94773a4436048b986021da2412c7230f35172636a81558f46474206fc23f02fe16f479282328007000c06f82d526c5037e0aa8003117203bc18685190276172418e933f06720bfc485890715321b548b091cb00924a543fe88f324de4684378862901be068c3a642e185764c420aac0031172172418e8c270daa47443d190df06720b6c17f8a3b02862a5c04ac62f1049000e16880ef11720c3428c813b015a4b740ea85c90efe)) (q (ReplayFast.packedGroup 6 0xc11d86ef21b937fe04a822b02f60cac971823b1bfd4b8e00190e3222f0bf417f8a4ea0274a2ca02466b865605ec16693ff254a4c4c3358230984b0bf48714b018292404c0ba491b83ea090a04ac09504560c74001891b13fe44ec560caaf057a2b024ffd3b316b1246e18e833b107e434c8b789fe812b08ac18e8003160247448e686d10d8a4b8c15380950c0a27fc48d833905fa44ec557491b907e44ec48c891b2756155a4ffc31d0006445c5ac4095863a27fc86f809515fb0bf419c49ff94062bf44ff91cd0bd247443688313063a000c9ff8a970ef6309405191c8a5c70b347f782a7a39a474418985190eb60b3412181f103d207d409d812502321f649e38f09054d2c06115831d266a2c02361c22b0d864a0618e911785fa4382580d28116011f66166811927f61d3a052c035061e07541f192dd014a03643ec826d100e15a471e422b97c249fc9ad82d7045542d6384846b09891db63848713230d08ae2e88983130e000c9c7823f045647448e691f30c2205fc952422b8ba22f945b883230eda18a4115922c8edb000c59285d117c64b8c9c7823f16e21a3c2f4876d0c262efc286937928151db62e8938f047e1a4c34785e900062c945f192e316e229b43b690b5177d1db621785e900062c941828451080e2ec491687f721ca1db4271850b222e2f2c5ea80f108ca453285ac0a3177e10bc18283d525c642d29c7cbe515a24e3c5688003164a2dc41238be506461d5c5f18305282a050c3fb87fb28221f8c3e28a6d037e503ca06541580062c945f1830515a22dc412383230eae090453681c127211a962d186a4a6b749fc1659413065605ec11f8be526364b3c17987fd046223cc9ad538f862647349a78611177e29b40e0938ea8272b449b4c32526d15036a068bbea823070418187e2a81f184c941540d8c724f0aa05c3050ed9502609291470371501e092813a8e2b0b5c189877b0e2a50162e0874ea80701fc0dc40958006293c04a8aaea8030df422c53ff859a17040c181bb036a010c0b653fd81e24b7298dc32b02f60ca476b931b05611b0e00186c3155d02560e08094a70b1fdc3fd87e3104609149c2820aa7f7065c15a5397a60230a454d85f318bd4c069cb85ef26014e5e9cb8a96a4970c4492553f98d4601c29fbc3110d8a1de2878c2bd21e147be011801d23dd437618d800316b22e740a182bd21ba4cc29fac31105f14fce16682b090870af442153e58a1e10749f2841aa7e3058c0da53ef85ae17440dd53ed8046007405a53eb8e1e3e5a9f4c7110f354f9e44686fea7cb0d7422c53e38d461b9a9f0c7231f2d4ef6354846d04ad2e7e5f093bd173d4f7e12982b0a71708ec0bd832b1bfd08ae3fe938b0e9d063611d81c9221607ec302861702961d6c11582f9004e0632237c46f0d554f7604485d6a7b34f640de53db85ae06d29ecc08927ab1164600901a8e93058c0a5823b0e924f529ebc12b036d4f5622b939f20351d260e4817f045a155c3038fb0804f154c0138256831b05fc0c8818d0aae1b143538748970f2e1c5ce919b17414f4e5d08ff9171d09ae12382bd04d54f4615e8ba0a78f0b342508197278d4f3e0b093cd810a06f29e5c14b029a06d29e4c1630dd94f1e38b874ea78b068409652318a2248c29e1c3d5086a10a29d3d3c3274e2c0a9e1c6390c5a2bf29e0c25105654efe108883ea77b0af45ad53bb887e10929dcc317063a2e8a9dbc08902594ed61cf859311d53cb628a8f2ca7670af45ce53b1836a06ec02191c70ea14a960da92a503751c5638a877aa75f43645af53ad8d3e1ca2796c6150eeb1b443ba4825865a20923bdc5150ef61de430186151e5902561928094a7570ca486d814101fa434c15d926f24d61bc4560818305694ea62cc8556a74f18c463053a58d3e478439453a3a1ba415a974d0af05e63b5a971c6ad0ea14b061288ed6a54b010c8e3519783461d428bbc75d0e2201ec10b82f904a601c43a5856f0e9d084686d92ce841b084416e820c9d0f18c4743484b8d5a1d2a421c8431095440636b86c700e1415e19092a49e4b165c398429f820e0a7c8bb814084d70ccc880826a91a315bc37346c380062d7c35fc27316b108e636b855684270d3c1a48496808f0124023828481eb1b0c29686be818f0c748b740718c8e4b02001c213061a031c001898705a201c45b8832b25c605ec7924071800601c45ef82132746465a06fc18b047101c646882d10006260c4c38213232e0c343ad80c700e2225c8e691d10daa1b3436f80df274a2dc4125832b1dae415c07a810f02164ba29d2cbdf2747026c97740dfa69e49d406f91e491a3234410953a1816e39aa9cfc43f086a30929cec019001e02ca9cdc32902814d1e18686e10a221df2972c32924d54b3e1948142980310fc600520f942e18b45014f25a68e2f92109c0c7259e0cac1258f25058e000c18580ef130e260c333821305624d1c9728be48427092c1958ffd030e084c9078556a73303f409f53978bf230929cac37d079d4dbe0e780a91da94cc618b8332a5ef02cc09d52cf80062dc40388a6d1e4a0c2c07792cf17be4bbc04d9330a59f08fc06352c38ae615bc1454f259e4a000c967526988ca45861ae914c9e4b000c79280c7130e0cac125817b05623b5c185916125c649a2792cf2525854b9e3d58fee980310e46004f259e4a) (ReplayFast.packedGroup 6 0x9c03842fb85ae447422c8c01055107b6001809502060cbc11b823b040a1ba43ae86f10e0e1c342f185e514060b5c3bb86c305f64a5c2a681ed0ff2188c75b454d812a040c1978237040a1b0c28b854c8d87025438685d5032e068c0d7838308b230047ea8055212637b4855803127691536374809502060cbc11b80030de21d7411d87070e1a178c2f28a030eee0b5c17d9297011207b475986c31d76153432e8eae8d8708740dc857d029601c22a6c7991d7613cc32c8eb70a9a3ebc8db41ed811208ec10a821b0d8650240dc81ed025a102c1e642fb800602541c184591802424c8568eaf042a0c8436182fb21c649941d08bb08eef285c3bb45e5862614648e886d1221a1dec78b829f01a2008400992f68bc7242c4c3895b13e224ec18d81070606210a154cead11823a02081c2a902060b5c37480bb0bc63a2475f874f032e06bc7348daf052e23545b88ba1060a438a2f1c2d7048647343028fd30e9d0aa604a86e904860c3c00182d702061d74386878f0f22488480c85e50bc64bb415480d3053e080c07293c48207000c12186e9012a040c3ca923f0fb22dc46128b188fb33afc16b8e89053227fc72141038dd2090c04a87070e1a1f6416b8a03142202ec0818e69032e06540c588831d6636bc72a923b1d45297616b812501e21d449e481b8942f041c6264a118dd2090c04a87070e1a1f6438786f105ae000c18780fd1d42046408f877725ba076475d8a110baa116c6008eae942306e475981f10cb23ada501cb71255e2e824ffc2d7061e046496e874f0cd64e7c22b81971d5a230614b8e5c8fb30b5c18786a723a2473430281711d2a1cd40f881251d7206e20b8c30f0a3205c48e646e9812a1c4403d82cd0dd22304196821d27e6054417387d922ee04ec501898701361762460c243061e025403d84910e221f6496e939f10d7115c757484ba7a22d7240ec51309311dde5ce8bdf18be0c043bb42a9826a079c27f80d5053d034e15480d28eef2f7c5ac831710851c5697692208d870cbc3ae82f90972095a353c6170da21dda335c457273e3a02330c1b527ba06ca2ecc31b26c90a9e28d91b281a7034c14fc6a704ad09b63889385056603f40a2426b848e0c8414f425d8a22125a115c2611ecd07d608592c0838f1b6c76541c5861e4b720e1c12b079903de289830f015a03da0d5c327028505c60fa813a812b0254632927f012a000c0b88b9f25c64e2c3614193a6c2293a0b8c22b014b4efc19d40958456000c04a8b5f142e284c05282bb057a2e8c0b891d1239a1b4436281930c0a404c2ab4193953a31845098a170e2a30ac051831b26b905c60018b5f18c20bf49bd8c6702e20c6c19c884121ca466c7fc8c2b187e03c4772826504ba1d9c3f185e90be206fc9418a9c82e3319c0018b5f05fa31840b8830f04762c0c45a884121ca466c7fc8c2b27fa30fa0b8cc6700062d7c63082fd153a17c494982bb1ff21d9c61f86ad04ca098c07891971d910296115809518c2000c5af82fd1426285c052831323a2473435686d10d8a05c40d58b030326492c0e486051856155c22385c102fe070c9dc8ba3066609ac42281530fbe07ec0db809b250d064e18991cd23a2000c5af82fd1426285c0c986c50da21d6c33593ff0ef506ae0b88313239a474436286d10d5a1464630800316be0bf45098a17064a0ccc4208817105206ac92586051856155c0e18ba3048e09b406c813b01364d720e1c5c1059a4a2c3a741aba39a17a48e886d10d5a0c4c28c8a13142e2d7c54e91930136028c09d8c2b01b21dec13693ff048e2e8a0b8c00316be0bf40b88193a772437c1994171800605c411d8a9d239a17a45af82fd1426285c0d582dd03261c544358c2b103a4a220d5c00302e22d7c17e8333108221940c9c23b153a0c4c9188c3f239a17a45098a170e2a30ac28492b882e3474435691cd062614645af82fd1606090c19281f5066604ec42080d9105209b412382a717450296115809518c2000c5af82fd142a28449bd8c67067620fc42088451052439445e919b185617649dc8ba3048e02940cd81bf26022a742f881c3205e1d9c35b86b1087e406c334866508b2101c2068583071a3ffc704888b10aa0d5a052c003012a2d7c2ec8ba304564ee46338c61067621048728ff9187e0bf48cd8c2b105220fc86d937b014a08ec54e85f10ece1ab482b831f18a502961238a1514222c0c12181d5061e02c496e80d904d209b42b486b1033607140e380a51c1e06ac0c981ad1b52381470d803102e247f400345d9812a08ac0018b5f18ce318419d884121ca3fe417e919b108a22f440b8a15051e0b34973884b040a4cd411d8fa7153a17c43b390590d6e1ac43308175160220342ec81c3226e187c460857701420d6c82046618b121634330484b859a318458186510c62416a04ac22b00060c746ff884b239a17a404a88e913fd02564258dff012a08ac9ad91cd0bd20c74474823b063a2e7454b91db25a620fa425cdff0456000c86e884b14ba0bf41808b5c94bb0c3c18e8339107e210493590e516324f4c9fe8b86909727fc15d831d0dde0ce441f884121a64394935926f1742297437885f110961d9a86ed0dd26b70b5c7f75301861e02c496e81fb01b2054c13450dd845637fc04a800304761bbc86590dc8ff34c043fc8a9aa66b086c0c98e88a1bb))) (q (q (ReplayFast.packedGroup 6 0x411c7e192d089bb1cf439c84dd1b9e4bdc39c873d0faa13746e78f57208e172c828873520be0f1c7f0819d1f4e164c7ac44dd8e721cf442e8e0f1d6a1ce439e905110ae3cdc97e9047094e1f5439a905f0b961f4477084dd0baa3f8242ec7390e7a414442b8f3725fa411c253873520be3fbc0cb8fa71d26217477090e9025e3baa97ec7390e7a1f542cb83bb051a3a22968ce0f1d1202fc7c9904aa083439c1c14fe188e61204736804f1dd5215e3ea873d0e72215c82383bb119d215e39c873d1fc2215c7d34fe18e7a1ce40cb8fee90af1cf439c88570f9a43cc71f87390e7a3a4c25188d9210e0a3c10281d91d11215e02d915f02323baa3eac73d0e721f547f7425f8606097c2108fe08fab1ce439e904120a21cd482f92fd1b9e388442b87d500664b440cb889f1f4d4bf639c873d25f306bc7f74e938b263a4a97bc11f1e6d4b4639e8739208241442cb838d25a14b9e823839120814b8e83c839121254b7e820908b1ee23cec7db829504c60afa96ec6c10a663e0a748ce9102b53b9e1338ee6a5ab411481c83ab1b9144260349108a5a73fac23e8fdea3630c748d88e549087210c8c252d187220eac6e78875208d36ee7e383911f6d18ee293863b24dd36e66dc83911b754b2602a90b104c6412a960cf7907223dc2921c2fd0be2490a765c24b058e3b2a45dc3010be222ec34852b98daa406a956c32f0f294a4e3018fb0a513185436e877c90ef3fe435c887681ff0b2407f528785ae4a5a93bc0f326a546de28991b6a46f1b6c950520180624802353c3110d4d07d616581f4a1f3074487c511b864e446a910c30b23d147fe01c923688df095423751ef8a3249da8acd39322b123c619488f0a293141c8a451df8656477a8f3c7170989476e6ea83a51bdd47667718284a32f0c1c3b449c18a0a140c4e04ffb82263fea8c9c7310e9945de5d189a909a2269a88ec2d525592e8e26a84d713ad039e0738ba2a1bb0ca493150af95722b643b28acea15b169c2ab505b95e2134457c505997a213445ed503394ae1d94535502f89361264371902980960dba50bc413142d3aee6ea8ebb1bdd406e186877c9087210c479501985da0b941435013863a1f5a7e9c52907f20cea7d7c021002602ca2b2c24f0ac93b260a58ec89ee714643be46f986161be2794c611268d3b6e0fc91ca9d6f3adc83d839521293b260a781fc9d7f3adc6ea8ebb8726377275bc3a1075a418a759c5050a062eea73fc5050a062b7a734c5070a0627a272ac301270539368ec8ec2974711b45d14271861a1d6c28c82f904e21df254cc11315312fd6225844517e9390e283850317a123be37d8bd8854323bc1504e1b863a1fe2702c883037137fe62d84d1189111c618691e30ef9093612682f5049e11c2075c30b26820a24143814b01d5105628b841498bf1ea4760851909fd21860a58860952f052c54b4c3f8f9604fa600c4d51db52e8e1268f72974314ec8ff4b878dc60a1a580c011001e02d254ecb7720ae2f6a54bc14d0365297684690a5074237a250bc57725a11c6e196871b27bd28460f2814094074afc3cd49ff8eba092c72646238c462f62486c2ff06022432485c5070a0a2f12460c30b221a4be417c484390d2149a372c14b02a21b923fcc30125fa22e2372c5550a861b923ecc31b0f1f149c3bbd15102851d265e784d717691bf619291d48dd33e6414a8f288d87163478a466b8a0e14142818c168c4713445e745e5863647522ecc2890d3e199c995454d90d214a209ec325027908e636382388453154c2a086ea83db15d431041e98a2220243bc413da1b604f20b8c8830995040e0878185056902560018171020602540f6831323a247342ba85d91cf61d7405d832f23de07a43ca421789720a7a081c28f02e2040c9ea838d01120b2c6e392df040a05ec8fb81b31f42173402c817310223c9c03e8eb5005600bc7048ee501de317496480b102d907a611482f9004f009c9fc4171800607b48e891cd0aea0c4c08180950eba17640b8832f047644343ca85df042e192417c86a300e24c1c4c3893b0606438a0b8d1d1239a15d418980950eba090c925817103d2153409386eb0d460be41968b9f017619aa2ecc1ed0626474408191cd0aea1a7c375851901e204ec04d85d881a7034c09645d998ba17645f0454d81e205c20f6c10303d90bee79e8e7f083d09de2be86e6846f144c8f341eda6b22f820c6d3ed25a9040e04a81030a9a0cbc8f782fb24ba474436886c5031a1e54323864900e23a54012898712760b5c9d080b7057a17944ad418d85f6474436286d1239a025492e854d065e08dc08187110e1a1cdc39a8623011206ec903818d241245540f6418da3a21cd439b8711239a0c4c92e81bb037a481c13b818d03d9188e22c8c010706403c7f1900120220e745be8bb1057a2cc217dc2fb02060b5c88e93d48bcb0b340bd86fd215d0bee04a870d0e0e1c44378854d065e08dc08191ef0eba000c16b8a030eee4f5494b80890baa06f490382fb0afa01c49a442fb82064b242f282fb061e297496e45e5820640a416b854d02fa08b405b903327b2004401286590e9240bc2f1c57902d9153608192de85f70b5c9d841ed8e1a1c1c197875d24ba1792081c09502060cbc374800303da1e5410b821d0446153417d8a028a9b0cbc3ae831323a21b44362910d05f2) (ReplayFast.packedGroup 6 0x1f9e3f38d2a8fab350c1ce8d3e834b047c3c2873d034a06840c781a90fd613dc27d84cf0a6e0bd417882af071a1f543f38d6b1dfe34fc68a8ce31aea0a542548f151732332424a874c8fd7047c39e838d09ee13ec3f5480b87520ebc6ab47e7873a34ba3eac7d507260e746ad47d59ad60ea46a94785834206a4698473d83520684698873d034a06840c787848f8f168c26187308f8334fc0308d108f0b343c8798d271c8a047c66e473d834a06840c781a9029622a46988d0f1a4e1cf469c8d2f0b12388c69b87611f9a34a42db8fbf114634cc2ce83c51a6a1974696473d8b1216dc2d98fbf0abe34cc694869b078a34bc6968e970d831974695859f1a691a6e3b0875f02960d242bf85568a6f161c2c48d148a6b35b46ae8395190d14ce22185ef229114ae2af83931e05130623e85670d8112f62c485b286671cd476f413d86360bf4199813d107d123e19388c70c721ff43c244558c5e1dc2202c44f01e90d6e18d87d685270c1c2f8914881eb141c3c740db8656280a066c43d0fb1002e065803901b61f9c00590f3100e22940ad408d8066161c7958e78806b137439e87350e720e342e88035011a033407a81a9033a3f547db8fdd1fb23d6c2b3847d007a3e24403885506b60f8c22d40f58e7200d416180cd01ea0a4c0cb8fd90756370a161cf371fc2379a149c739071a00d406680f5208e3b446e140f59f6e065c7ff40cd8e721cd426e8035071a03348458fff035e068c79b8dd91ee241bc01888cf213e0a5479d40cd8e721cd426e8035019a0e341d5839101ea233c6f381af1dd503d639c873509ba00d406683ab052603d40d481a31b8d0a4e39c873509ba00d439e808d019a0e441d590a3216244246fe40f58e721cd426e8035019a0e4423e80f510ba3d2413182c281eb1ce439a84dd006a033423e83ab01ea098c1618db7035e3cd207ac739071a165c43a8dbe819b0e3484190b9019a3cdc6fc909b0066233c7a78295208e427c0d18f8a819b06bc813408d871a10bc7d38e0f035206bc0ce8e9f119e128c04690270746422c7b892df1e7620bc14a805d0a62401c84f408d9f6e0e8c7ec40358e7200d404680f5019a3f6207ac0f5072e0a4c6f6819d1f8d0a4e7ab83b11cce370a07acfd5019b06747338dec811b00d41c684dd0b961cf439a8739011a37b402281a91cda033496490b108e60b0c08f8f4c819b1ce401a808d1bda06bc81380350e7202346f681af072e1f52046c7390e6a00d40468405019a0e34467829309ba172c2cb84551f16052c77f887b08e60b0c13280f51df9115639c8735006a023420280cd071a233c14984dd0b96165c22a83b100aa052c77f887b08e60b0c1328ef901eb0e0c1a480f488ab02347ab87390e6a00d420280cd071a233c149834909ba172c2cb8dbf02963bfc43d8473058609946d8838301eb1c2425e80f50aad0b0e14a82bf105e0b0c87988a4880b42e485883b11eae37f2066c4dd0e7200d41c688cf05260a542e582630ad203347368473057e0b0e418882f118643cc96e42939e9a3d3c1d88f571b6d03d61ed848e819b00ac84f408d806a0d241c684dd0b961cf439a85970e720bac3af87611b1a36946c0855707620e5c0a5814d254632446bb8d0d1a4a3a7c46782630e2e33cc14a8924806b1ce401a8f9319760e3401a808d006a0e342cb9234811b02342e587350b2e39b41b7840507f6123c820408d897a449a01acf950e7202340d78e09011a06bc39c90931f4202340d481af0e72033401a8f66819b02340d787390e6a13740669035213e0a5492240cd835206bc729408d8e721cd426e8f9521d21304405802d011a384c406408d89821ce47ca880b0e6a172c26e85d121261f1c02c80cd011a0a3c38888d91f4605cc2c682050ca24282066c02d0f8e0164874838d1cda3bfc0278f791b52098c2b48f89100a2314066820502ee421c299853521350336066839f16023a8a066cb011d61023626087391f2a202c39a84dd0ba2424c3e38455080a43a4239852b01b200b402c8149201a068c7bc82630ad23e2484f8801100a0a441498295113a231416180f50d821d5418085370d360ce441f80cd001a02340cd452b88e600b439c873521d213748738da904ca386429585330d8223243e08dae9c3301647c18177040a38641cf8f4903b23a8a70ccf4f03b23ac2709d13f1b5f3e247bc81a3201936a677e839f1ded202e70c839f1c2511561c684548f8f3f641cf8fc689831ce439a90e90b9613742e890931f2a0e346fc8da91b86379c6e381a31ef2098c2b480351016056c1478295100220146db90f3113a231484382c308aa0fec1028c91085e36bc3e38db1009e39b424784c103b11f1e24080f50f8e22d2405c80b11b1424e0ce8197212543a685c8dfd073e428a849cdc7201b40341cf90269bdb37b4849909b073642aa849c39f0762424a6f6cdf91bda0e5c6f34f799b7e3e2c1cf8f789c1f383c849906f0746426a83cc26104c63c02775d0271dd64032823c3ab204d3f8683783ab21353e9e7d38dd91bf20e8c6f64fa79f4e0ec41d590789f4f420c1d390aa9eb300c484f4f379e6e37e41ca90829e6f0e441cf8dd89dd70e447ff4e0f9c1e420c1c790aa9c1f0dd41cb92e290bb4b047c54857852a21fa3eacf572019137626e87d50e7a1ce482885cb25f2373c1d8839f2096)) (q (ReplayFast.packedGroup 6 0x622298c1a518f6068c6a283830b121d8427e84f709e2052c1a4857f0d4a34fc29888a91c7e3cbc6a1453189ee052c1a484f10ec213f42bf86a51a7e069463d81a31a8a0e0c2c486731a9614c40f88fbf1a8d19ce45f8d428a6313dc0a5834909e21d8427e857f0d4a34fc8a38cc5005e484c6a14383875a0e8469e8d3f0b461a6a103c1a5005631ec688805919be12c40d18d451e8620448798f271152081c15b925b1a96451c8af8cc4857f157c1d685b2840f12c40d1802b1a8a069463d824103e2351c10382b7876a350a103c55b1a22337c7a190f311521bc42c4882f0b6219cc32c8d48811b00b42ad91fa805712c40d181a5011a081c0158d1b19d201642c8904310223c9c2988d5d006601f41c6853511aa096415b82bf238e05b46c9853b116e128c1c142b7801e013466782b71e2914c60d18d1b10620afe0d1823b017632da015c4b1011a081c01582bf0412228468e855b0cb214c41da8d1891430afc1048585040e0164821881121e63c9c454885d11aa096445081891abd228610488d303de328475a83b51b090afe2c282070cae090415f85b70b5e0ecc1d683a10ab6202c4188d570d1a359a418c8a111a5202e68b8d131a2a48a468e42bf915222b445790f3113a3c9c8218cdb00ae0a6415f818904b2234c689402b811a12c4103802b1016347c33b8d24901720c402c8cff076a0eb440548a184b22352015c831041222842ad802b1a3922862c285af115243cc29890431142347a298c5850b5e14c402c84b68a6322bc79388a90a62336c14c8f4509523462418c5850cae08240158d1d19b6347c2ad88a10b6622a471f805f106122861d088318ce63452104c7610eb60822015c0591cca43cc45488111e4e161446a8259106212dc03e8eb51f7e1564015816d03e207bc650483180b239944088f2703120ed4405c3a10a5919ce3b0875d247114b66b58d5b1b0e167c34d4207834606946438c7718e6081c296852b1916167c63f88a1073a3212296cf4321e622a4407888d052e16240d285af0a5a1c0c2548c848a571d843ad86570cb23224104c1f126ed081e7a190f3115216240d287610ebe1d740a5869b18fa157c29585af18fe195c1a585570af2322432c864b1915023625881a3034a02341038c8718ee31cc64785891c8a168c879869b115231f47198c84840f0d2c3b084fd09ee13c40a582071a36336c69180570b461a9434d857d1a2634840c48d190ce61f3a103c059041216042d18d9519e2391440890f31e4e22a410383b51b1506261d68188841301641a587610ebe052c34d85570ab215f4104880b0b12016491985b319c233bc67386731155202e1048d5d1b2600cc03e87cf1b0619ce89b8e20841308246ae83878756360a104c3b5075a356a046c4b103460bd417882af034a023434d87e71b6619cc1048c8718ee38bc63e42098ce60e1c10446738ebe1d746748cf119c6338429b873109460dec7d9852a870f0a5433983871c8a35b2339c75f0eba203c4088f111e4e3d1403e84a300661cc46b142099a3634549208d12811b06946d984b1034616040468d1b18ee336c68a83a10ce608243e6467387423ad403e8c97005e07bc66091471a42388c45482099c7e3cbc68c408d8b0206946d984b1034602342ce8d95191e33c46ba83a11c8a20448798f271152081e75a807d1c4632940178da303de451c66a408d8b0206946d984b103460bd417882af0eba16a4103829518e633a46718ced074232a4339872b041222a445790f31e4e421c210863119ca023467080511d6a325404781ef081202ca046c3a1011919ce27b84fb098d081e27b84fb098e16047d190f31152203c44e853b034606943b0875b0eba1cac4188207040a08ec11f861f0ce6202c6438c8b191221762ad86590b5d19ce2c081a50ce6321c7df8c888ce714ec2c088eb0ce60afa418c581034a35b44188e231aee1ccc6b9483198fe1cf61da8d6a840f1d7439585811f4643cc45488111e4e203c44e853b0346069410482070cae090439e880b190e0e74267480b834a0e8415f853504b2234a39ec1a50b6e321c15f807d0ce70964015816c841331cc67483a11c4633cc3998cee840f1d74103838d0ce608245618831159108261c6875d04122e9c3188d86841318e46c885b71f7e0b0421f9260840f1d743ad880b040e322c6c883a105822e048d88b82840f1d74103820921d62e6c39e8b8290172aec55f873d894e133e6c183a1190912c617a82f1055e069427b84fb029606ec2b9873d101617042de85950b32133c2588c8f1a9a348c6788d75242a362a258c2f105ea0abc6938d2b05ee0bc4118875d10ba336c68f829909622b145cd862f172d217666e829709622e62418c62d1b0d202e0a582f505e20abc0d281bb0ae61cf43b0875f0d36202c2ab482f9a22337c69f88a11a99202e1a582f505e20abc3f3880b0baa20c463d8d1119be350c69f882f1a7920c627b84fb0696133c4188cdb1a2a346469184a50532255a418c34b0fce20c46788ce71d2e338a418c29512c920be0199212901713dc27d834b099e0bd417882af0eba25344d489bf0df63534691829519e11f9e3c28c851ad60e546ad47858f0a31f41cf8d528f0b0e441d58c7e8e7b1d843af84f70eba165c8fa8730834b068439e838d0f0a069486087e68fd7202c6ad83a51af1) (q (ReplayFast.packedGroup 6 0x23463b8c7d0b12157c01b8c7f00760004637840b0562323c14b808b097a16bc1c6852b1fb6322a045c1a5191e157c2c4875f0eb622ac454913721e6232c0ba820503b2128c3818c850d320ea42978c8d06b231c42be82828077069401b8c7f0b121d7c3ae803b115243cc7328fa3191e0a3c3e3403b834a00ea01bc1a5006e00ee7e68c84806f157c1c98061096e323c1a08589029203f43a9875d115622a4457913721e638fc0bb8fa306f60814147829109463ef464584230c6e31bc866806b1d8a3cc42318c6d011600dc3de83591c82142492f88850f6200ec34e408d83fe06942d581bb0056023492083a10b0e344c0c482b70b6d06261d0805b0b0e22a48798e3f02ee3e8c1bd8205051e128c0ec8cb2811b07fc0d285ab0376081c015814b011a344c02c8189208643cc45482bf076a356a15fc58919fe0ade7df86570412357a0c4cd530ebe1d746b182bf0986168c46785590e620e341478178811b081c015855f075a02341c18189226e22ac2d984bd0a6e102c6914189840e02341d6855f03123c9c45784bd056d0626103808d03120ada1c1c3ad0abe16142d988ab115244dc8799043056f34847108d18811b0eb42af80330ec21d7c3ad857d056e16142d988ab115244dc87990211c82410c23983e30dda05940af86251a3a023464b8ec319590ade2be83ad0abe1d8427e875f09ee13c40a582b70696155c35285810b6622bc7938382850711cc14186ec856f0eb42af80331a2a12f44578f27056e35aa1c1cd23031301640c442bf8ec213f427b84f11ac6354c1a586a483ff081c0d285ab03760afc1c185b503fe0e842988413005a1cf42ad855d1b36197c44f473d805a237a2dac1ff092a16d2209c1a50b5606ec39e869b0eb6156c2ae8ca31b3607bc2098ba08e7b081c0d285ab03760afc1c181ff0a620e8402d83750d361604015875b0eba12dc0bc84bd051e22a48798e3f02ee0dec10284a310161cac3a8873d04821eaa39ec73d0485202e2d48ca5197201ac7a3473d91a60dd42d581a50d1a0f3c0798efe8a631a6c68c8531005a325c0f788d3228e348445f88a91c7e0aac691859d1a3e10846568d1708123932298c53111be07c42ae91471a4107fe1d0805b03fe3304017915f0a62197e7938209115e12c632b85b683ff0e8402d869b0b021d740ff84b111be01f4475855b1e4e081445785b70cae18c4328865e89630e840178ccd19963a5c66a859d084233420ffc69b0b0201440ff802f096207bc2048ec3194d07fe1d0805b0eba237c03e88eb0ab63c9c45785b70c62081432b81ff0cbf08246cc45b587420dd434d85810afe01442d581a50ebe1d6c1b98eff0dda0f3c228815f0506102420384b10a623f1447545319a3a156c46f44b1805a00bc6494383857e06942d581bb040e00ac63b8061034a1a6c2c08c85073a3a5c647859d191614ac2db8c6f115243cc71f88d902ee40c41bd42bf8d3616042bf8349034a16ac0dd82070ec213f427b82f109e21d7417a814b057e31dc63f86a50b3e0ac46478c8b052e14ac648838304122e9c644885d115243cc31c817487071a6c2c081a504821a0c4698c8904b221746fd88ac857f06942d581bb07060afc6b782090d0635da15fc383040e06942d581bb057e15fc1a4876109fa13dc278814b0d4a12c40f8820911a61a0c12c8d2511aa369a258cd1d0b6a361402c83b519fd0e0e10381a50b5606ec15f802b09621a6c27b857f02960d24278876109fa1a94039855b0b0214c41c185af1a3222bc1da8f271d6a325c74d8cac8a631a6c2c08d231b160ed47df88af1e4e107c75a8cd50a5a3292258c207034a16ac0dd82bf0056345425888af1e4e32d40358d6b076a107c75a8cc9193a14b60f788d689631cf490d43839e82410a15fc69b06a2195c10482bf1a2a35bc02c855b0cb235c42ce83831ae90afe34d857f06921d8427e84f709e2052c352859f057e367c32c85b4857f1a6c2cf8351057e366468f855b00b20e0e25b83b50a590afe2bf83510cb219744058d7d20863f0c4088ca11e4e00b46c282b7876a227a103c02b034a31ec68882071a7a1a6c15f8d3f0b32167c0dd8d451a920e0c34d85991a8a01cc028834902960adc4578f271962350c1da841f198a033c014808f0a610ade34d85991a8a0adc41742bf89620afc6a244b1840e34f434d8581034a31ec6888059005616ac1d081bb0962197c6a0882f115243cc0bb8205196201ac76280bf193520be90d8d4704121a0c6a7465f87421d843ad865f2436351c0f8868526ed197e1d08059115222bc8798f2702ee0814658806b1d8a14c675a8c9a896316043ae86570412351c32c865f1a9235047df88a921e63f3c0bb4207840e34fc15f8d45034a490463d42bf8346349a103c7610ebe052c1a582071a8a15cc9d442079a22052c01581a518f601641038d4d0b220d2c2d583ad03760afc2cf8d49105e39e41c1c6570cb208246a342bf8abe16440d28c7b00660d0402c81490ec21d7c3ae814b0aae15e42be8d471a960afc34c88ab1152433489b90f30bb638e40bb8d491a82081433c864c840f0d2c3b084fd0ebe13dc278875d119e130c2d186a5071a1cc439385590b960a3c0bc8d448057069425881a3005631ec6888d4519be01642c482071a9a0e0c2988d3d0ce719cc2af85b2905f0164339c8af1e4e) (ReplayFast.packedGroup 6 0x15a401e8e91098109e602b883284ef15842d8420988ca4dcc8ae42078dc23b2a102c3070be2141c3b541f1807a0d620ecc5a31145069e2538cf2834b3cbc66f419f89ee13ec2628c77191e31fc6428297094a2dea0bbc3851ae105ce32d85fa82931a3404541178d1a1eaa067c5eb219d02fe2528e7d0fd1023e33c806a811b1d7c3ae85a505461ca2045c75b0eba1eaa035c7610eba08749b1405180a231fc6b483b11ad501460288c81072e3212028c39b073e35e201bce6f19020e846b4402f875e0e5c6b6402b805600bc1c68ed1011900be01b808b005e0144015818b0322052c2d3805f0af215f4698808f00d634ca047c0331a6e16dc6979121115501ae3b0875d0cae19643258d34805f00bc01b802b0316052c035408d806e022e015818b1a5501ae2bf8d2b00bf1d843af834b21590146015818b034a31e201bc02b0316069463c802b03160644698802b03161d843af8587074200dc1a4857f1d0a01447df85b70cae017c3b0875b1a6648bc696405f8cba34d2028c02b006e1a6c2d2818302fe0e842c3818b115238fc90584a31a72017c66e81d9195d00de920802f8056062c694402d8ebe1d742d282ad0e6100ae015819f1a1e0694016802b033e31e2016c02f006e43cc454802d0056067c03583a11a520144045406b805e00b401b90f311522044793802b033e01ac045c08b1a6d01ae2bf875f0eb609ec3768277092a1d0405f8d8c805b00dc87988a910223c9c4069137005e1624015819f005a0234035808e817f107c66b408f8d3602fc047402d805a02360468d291a5e388469b408d8ebe1d6c13d857d0dda09dc23987411ace157c1d69020805b10bc016806b011900b60358589019e00b41dc8d2a819f489c1c685b2805b15fc17b82eb09e213ec77f88130936080401640bf8aba34da047cd2d07661b042d84037805e00ac0cf8037076a34ba046c55b0aba366c6bf92291ae501460198050806f00ac0cf802f006e162402c86731a5101462af875f0eb609ec2be86ed08e60d6488c84bc806f00bc01581a7033e1d8427e875f09ee13c43ad814b069215fc02880370d4a34e492d8d3704f609dc3a08d3a806f014434d8f3d040a1d7c3ad8d2b011634dc13d827700d61cdc01b85a8811722fc697406b8afe1d7c3ad827b0dda1254661841f1a5d014634d88a91c7e014469a859f0b3a34ac69c82ab1a5d014679e8205195e01ac0288d2c80d722bc79388a90b1201ac75a8c9880d738fc2bf8fc3011e34bc6958f2f1e6201ac66e4051817e326404784210ee634aa01bc75d1e4e22bc2588650805f00ac0d3819f1a6100b613c88d2805706940158207006e022c04681bb1a3605240178d9502e601440168117019e333a016cd9520862044793824103de327c01681771dfe1d743a6838b0e9d05de1c6889e82e700bc6ae80331b2a410c4088f2700b20e1c03e4117a28e1d32067c8a711aa364c12c91c6805f05dc6ae869b09ee05cc0a584f10ec213f41a486a51ada1c4c945802f196e01ac0678116805f360c65b8ccf005e405c9da417782e606941a88033057e08246c1889f0f9e44dc0f88d8f0ac605dc7a89147199d07c63b0875b03e218948a383e306aa333a104c1a506a20afc0b9876109fa13c43ad82831b1e07c41048625047e1a1420b8fc1196d0afe1c688cf0a690a0e6c9856702e60bac17a8177261617a46c9835109fa13c427d816d009a0124667849f193e1074132848507de2cea0bbc03300b207bc64f83ef1f7239020b9c059034a1d7c3ae853b0afa15fc6ae803302e635b429a859302ee3e8c1478731094639d46c141739aba01643b0875f0eba233c261838d0e620a3c0bb8fa302e616341028d910c9a19dc943417780663c6a0a4c08d011600dc103802b0ec21d7c3ae814b05061a6c6ae834102ee0d2c2ab85590af215f40b18d8f1b26052426187268293346c0a482f10eb60bd41588d950b220a5c82186990fa62ea452f85ed0a7105de046803705061a6c68d81a51ada14d40bb82b78ebe1d74393872909460a3c0ba4283811600dc0468d1b00b206940dd802b0eba16042a481770b4635b4141872b051e3e8c4088f27056e327c75a839f1b050ade65b8049029601ac04784b900510a0e2518d831cea00cc016802f196e357464f8ccf00d614b20bbc037011a346c0d281bb040e0bc43ae82f50562365414b8177047e365c33b8d91175618e456241778eb61d743d38d96811b022c27b82f105ea13ec0a581a30ae600ec04685c10b7a165c2e182b1050613140bb875d16fe303c5fd86fb1b4d0a468dd8bb48507052c2b9803b1a560e7c6c681778eb61d743d2408d829615cc01d81a30116081c01581a50ec21d7c34d8557011a354c01987e70ebe1d7414181770e7235da141cd151aea07fe821881103133c9c44f408d89ee0bc43ae82f509f602341ca8189056234e40ff85d5137e253437d84c5135107fe3ae81ff145613dc27d86fb098a27da0ffc2f505e20ac44b24189811a0e5427884fb03121ce439a85d5092e269c6c6847d1b4906263af875d02ef1c9c089872882eb395c749408d8ebe1d746898593011a358c0ba87270e52128c14787e711b21cbc90541758e72359a046cd132086204442f82ab1ab5022e01b81a5190e068c63c403b8ec21d7c1a593a8806f081c01581a505e20bd42d581bb03fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2497342c38172128c1a4834f103a134a104c0b9094600cc1a4834f09a6049440e41a181720d2c1a48a0913ee135c10489e483230d2c1a4819120ca0ebc8304191873a0e5c83940b980660d240d080b9032206bc16140b9806602e40d8819d035e06847f28f9906aa200487988d9023e1ba21aac349006602e40d78ff503523d8c01e8379203e158c0d88fe506aa15042a98f851f12056c76c902304b2473407886ec86ab00cc05c81b1033a06a40d781a1071a15242a083490d0e3d7c2eb87391fea3f947b18f992046409401e8061096e399205cc38f01720d54346901c86ab42cc05cc1a107260d24747838f003e06841a48025017208fc1aa8025003e02e411f901c86f30de41c786850cfa40721c7c38d08b10de60d0838d06920e4c7fa868508b106861a5803303423eec0ca900283430d2c01981a1025641120d0c34b03423dd40199003035e425408f81251e7e3bd472290f51c6906861a580330342400a1aac3931fe90b0e807838f1fe9084e1a583491c5201520c8c19120e20e4c852419187320e3c83d403386920d2c1bc849706aa14b41a4834b06f2125c2a08549071a175c24182c30a6a3d7c39c80330efe06440cb8212850703bc494421384260de41a583491fea0e54801419184260de41a583490506426484b8fbb0d32410c14b859103210a0e1ca908120fe3eb42c7869920860a5c0c8d3e7101d00ce1a4834b06f2125c2a08549071a175c29a803304ba1eaa019c34906960de424b85410a920e342eb85350e723d7c24182c30506084c3d58763006606441ca9099212e1a6429c8f750346400a0c8c21306920d2c1bc849706aa10bc831908120fe1a6429c8f6f032214dc7d68265052e22dc4aa84ab0a061eec11284888a7300c47c4856904c6201446286bc80670d241a58379092e15042a4838d0bae14d439c8f5f09060b0c109828f006641fc29c8f591edd14e61a4907f03220ad429b826502323bba019c28f06920d2c1bc84970a8215241c685d70a6a1ce47af84830586084c01983952132425c84f8f7503220ad47dd88a702323bd229bd08111aa3eb2241c54106920d2c1bc84970a920e342af42838a820d241a58379092e15241c685d7050614e4161c21306f20d2c1a49045072a40f2141c21306920d2c1bc8497071a1524161839505064204241819703463eb47b790430062203489f8f8920fe3d7c04a448384260de4161839506923fd2141c3790a8215241a4834b092e0e3414142c38a820d241a58379092e15241c685d7006a0d241a58379092e15241c682130586157484b42c38696084c84c83790692418c01984972006065c0d18fbb1eea12dc821421386920d2c1bc8497071a153c2a48541073e0eac29b85d70ace4b5416180351ebe41b483585730afe134c12e82130c3a120c833457f8a9e15241a583490766483c32590688ae71a641d5839f06960d2426a84d7116e3ea40c88f6b006215a47c482631475159e1a4834b06f2125c1c685410a9214dc2afc5d70a731d14161453786920d2c1bc8355092e14b634382c2892f3adc1cf83b5075641921bcc35506f214d4343852d092d14d61a4834b058514c628d84fe8a5b0d2c1a4853507220e746eb425d8da609721aac3550a59125e1a583491d750de61c6854906960d241bc84971d7e15746f7449786f214dc1a4834b071a15241c883a90aba377a241c54f0a9215042a99303139217bc50743798a6e153c2a485410696154c1bc84a309060e4426a84d32606084c12e89c90c3a283c2f78de089070d2c6ee837706f109761a4834f04b9108e80c8e4a86f314dc1a4834b071a15242a0855f1d7e37746fa8def0ace175c24b842313ae11dc24183790efe27c428188f70a5a10bc1a4834b1d7e37bc641833f058600d43dd879d1bee2244449897f13f61a643df883921ca0c042ee876a890727f44f9854f0a92192c2984423892e15242af834b0a5a10bc6fa8ddd190614dc2a7834f0a72131428d864b1be6483c21189df0c5a27b2211c4770906108c78f87ba8a73157c1a4834b1d7e37bc1c685410a920a0a24bc5410a920e342af834906963afc6f785d70a9e0d3c109849709d6144430e8df10ae614e22afc5370a9e15041a58349069e0e442af84d30426125c288861d0a7237822afc5410a920e341a5853707220ea46ef85d71bc60d241a7855f092e13ac2b9c0350989157e2a08549071a0d2c29b83910752377c2eb847d05ae3fec6e4895512fa0d2c1c883a91bbe0d2415e80351bca1a6414b827b1b8206446dc44d3974627c426989dc8abb3d7c1614539938a27cc2f789fa8767146c1d94537871a0d246ea845906a914d66e883a91bbd14c63168df28a5b0d2c1a4852d1baa37741c78de88a5b0d2c1a4852d07360e9c831452d86960d248388395211914ae19091688a13173c1e444c186960d3c8f344b7a1ea3e22258c93d12c2406412593f2883f0d541a5834920c20ea484781af20010d561aa834b0692107a24ac3ad1cbd118e18d87f8883f107c6e883971ba5107e1d183911bb50d561d5835488270b1c54c4405864a1012205c23d1ef50ece1a5834f242d084e2878212870f0d2c1a485d501120f321c1c00312750d661ac844f13e50d66268844f13bd0d561a5834907620e7c83042bf8e861b9a156c5851d390aae29d85450c410a0e01a85d684f7) (ReplayFast.packedGroup 6 0xd241ca43a1887a0cd21cac089079503fe16691be819f141c23b4017870e0de407f8033002e26c44dd89a70f3a033a1c9c44f089626c219fc3a11ba500963ce924a803f0b3c19f40178846005c1d9801f087a0c6c01989a9072601e4932401f88460c6c00b87a1004a007c05b83b306f200cc07f8485072a27a421e81430a06134420a439586264d3c1ca4485872645dc4dd8313269e10f42298ea48907148c114c8671129005e241879f239a1844189934f0a32005c01280b3027603bc11444838906141c5124483819a108a23ec44506b50e3e197838e88ef0c041ad447586320ce2230c8950a45108e21189948893183c8e64423870e00cc4b8441fa4f60aba20ad1510a450fb636d91ac86f303c41bc43e5a3a21a0c3be43998c22460a1cbc60f2305097618891308453474411480f104b904a628a8128872b005c01285190626460c30880b3280d0e4e2e79206872303c40e2438f8c8a08d21c1c61124f10de61a4834f10390d66189813a86ab14548d7434d8daa0c34144433f84960cb49bf43378f5a025219ac03313560e1c50442c3860245f2141c305066a3fe212ec349069e144424c42138eb6146487f420985a64b120e9c31d24c5033e06780ff00660e1c4d589bb0a0647440c786d505fa24ba0c7c44f06b5033e4c380ff133a09744be8503019e00cc4b891cd0bd20c4c4c6844f06960d2429388950fbe22f433485ab079a01e4092934a81ff03fc4c38507006625c40c7834b06920d3c8db897d1ff2239443481d30b9e0f24217852683a7261c19e898c831f00cc07f897101fe0d2c1a4818f130e033c494898d0506141c185813b0136113c1498527120222540e287df117a25dc06485ef00f219a42d583cc831f03fc1a583490b9e0f341e4838300f210bc2838383019e24a4141830b0276149c04d88950fbe030a07fc0ff06020d341a4834f031e24ec2838139236e064444990e50ed617a40e9893d0a6617c449988fb0a2e02c420e41d3831e00cc497893b0a0e0c041a583490b9e0f24217835a831f0e1c0198349069e26ac09c91b70a0e063c4d381b1912643947fc41918a4a074c29340ff860204e40c88507069e45e40d880ff06b6074e8bb834b069210bc284835881ff0c6c28385251422226c08387c901fd06c601983871351064612c8382831f45dc29240ff85aa063c72a824b0066153c0128387137e0c2c07780ff13fe0a140af817b03a503fe19680fe831f04e41808349069e256c4ab8507236e2554268862682730c041a583b31ff604e44b6831d0672064441f4139876600cc0c781390361063e0198387135504e60198139031e0af41c3892e831f0c041a5818e82730c041a58139031f4cc441f90db21a6063a09cc507060204e43b585e911721ab416a831700660d341a483872396057c481926b0bf222444d28527085e10520d0c4450a4d04e61a58ffb076600cc46d88e70f9204e40c881a103630e1c4df41a1862e49aa0c8d0d321b60d2c7fd83b312da063e8c286f1099603f48634139a6620cdc18e896c819f033c28c899c819f261c1a4834f0a2e04e4067897f09a2063a067c4eb130e033c4c68517027226544bb85ef0a9e15043b1861d06960d241a783b3098a13043d589a30de2252484483230f0223b48728e5b08fa144c4be418fa36e25f209cc18f130e033c4c687630eaa14042a78541069225dc30e85ef20fa42dc3d587af076625fc29088911126439472d851312fa117c24288391df60f9409c8e16831f261c067898d0886145c4bb40cf930e145c4bb8445031e261c289897d09d60d2c1a78995019e13444bf83b3098e13144d180fd0de23c32067c03312e2144c28c851712ee261c4ce89950b9e0f544be865711ea1404291889310ca019487280cf03220fbc72d419180660d2c19f834920f60fc424390630b0e17d42f5846107d9033e2808987006625c428c899d0a46224c43288910b9e145c4bb83d50eaa144c4be865711ea0d2c19f83490d6a1abc0c8907b07e2418c2c380cf0b59064628084771071063e4ca8349006625c41a585cf25b6145c4bb83d5130e111428c899d0eaa144c4be850101861f6c3ee87df1072219444a83f308ea148a094c34d0692470a06ec3d5086a23c205cc6ed0ea100ce05c8129072e03740c78191069200cc0d78ff2831f02e4094839d01ba0d541a4818f071e1a347fb418f86aa1a1c1c74129869203741a5818f207200cc091812905ae0b0c0d0418f869203741a5821320ca06c41aa803306f2195c340867520ce41a42ad85830b5e22ac1048125227e3ea4776818f1c6a3daa1bcc38d08b206c2104c34901ba0d2c10990650b1200cc08f82091e723c540928eec84270374019834b069206bc7f841b181ba0d5405c8033071a15242a0834b0692064483081b120720de42eb8f5f0352067439c906b04263ea48368263052e12c4224893b0846256a1bcc34901ba0d2c0198355017206440d890390ce241a40ce811f024a3ea479c8eed05861b0a06ec0b907220e8c20f80dd06aa02e41d48391071a0d2c802868708b1037605c83a307520e441aa8033071a0d2c0d780dd211d0d56019812b017208241aa80b900660d2c1a4837920de0ea408f8125213a3d2477b81a9033a4b046dd826110ae3e121bcc34b06920e441ce9085023e04940ce8f3b1de2480c6dd43558696)) (q (ReplayFast.packedGroup 6 0x132401582f505d60a146938d2f05e20bd41578cdd1a720a642548b16828f00ac0a38cf91a12099465f414799a6098c1338cc4817f15b433d861e811f17043f7405f8056342c1308cd4806f1ce41c3402f9a6200ac0bc8061005e06e400b802b1a06321c0188d450ec21d7c3ad875d029a00dc674808f04f21f3c89b913f022e3e246bd8d93017e017c7428174817f00ac681857b0aea357495a8d8e811f321c0a48d7b0762360a01bc14d0056340c64380311a8a051c17582f5006e233c02f8d950ab2360c05f83ab076235746bd857b0aee023c1438d930e9a363c6c882631f121a644a0858b0bb647f205fcd451b0600ac68182eb05ea02fc6ae857b050e364c3a68263166902fe0158d031ed2046466740378056340c64380311a8a1d6c6b6805b006e01f43e787cd226e44fc71f8f891b2602fc6ae856b2042056c23982590a7e360c39981f31b2902fe00b814d0056340c6a287610ebe0bac3ad82f51dc615ec1428ccf0aae1bb413085a508e6365405f8d82806f1d6c3ae8117006d00be0158d0302f2351403082eb05ea05246bd8125023e0a146678ce904c200bc7688188805f360c67484f709f600bc6b684c7094e2cba0c4c00b1a3505e603082d71d8105d66c884211ad900de01b8d7b190e0e6c6b6411d89e213ec779408d9a2e0ebc68c406180c2365c13d81ad1a7501860c48d77068609ec0158d0d028e13dc3ae84fb0ac236341ce80611b4202346d384c5094a2ffc5fd82cd0c5a18cc37a8b7a811b06246bb8d8d073a09ec3ae811d011a349415b853b02f21cac14782a5034e05d20bcc1891aee01846d08d8d073a00ac686858704f613dc27d84a3098e3a4c09182b90062324208ec39d0b0e00ac68685610e6e16cc6d288ab115244fc71f91ff1e5e335c08e8cf280c306246bb8d8d073a161c13d875f09ee1d7427d80611a4a16840bc8dbd0546066439b873119223694251920b1f6622fa0bcc0170ebe1d840c48d771b1a01846928e850b4205341ce85ab04f60aec27b875b09f6369c26284a517fa2fec3a386d90d5a08e42bd8b2f17ee359c23c847f220e091c1668b7a80c30e740158d0d0ac201840bc8da7240a3ecc0f9417980c200ac686839d0b0e158425e817911520a3c71f8378857300ac68687610eb6216c42f913f115e001c13b81d50cae196430f8d9c831336341a58da709ee0bc417a84fb0312359c1608cf3099212a41c48d2505720a745bd83a90756365c74f8c90858306241a58da705823db46cb42c19ace09ec2c2852f023a335a0c4c34b0726169c2cc8d97058206241da811f192106261a583930b4e16641608d2503120e5464842c19b4e365c69284f705e20bd427d8cf309920ae4254829d17320dc41608746831300ac6868da71b2e15849028031031222ba1cac12304f50e4e1468cba869709ec15d834b1b2e137416583868697168c1a5887519210d2e6c688cf19e600ac6868031076a015c03e8f27115e158425e8ed11a4909ee0158d0d04f6365c1a58c9107263b4491d8d76872709ec015834b03710b067718cd684f7353c0158d0d0696324417582f51b1a0e4c6d382c11b4a0a1c3a582630d322cd449f88d504f60e7c6928d671aee15c402f42c1802e0e4c6d3834b192236340158d0d00621d843af856f0582155c01d859b1aee402469242c18726369c1a58c911a9e3634160802b1a1a0534692829711aa252c13083ab19ae3b8c6b34393802e0b046a7802b1a1a1d843af82eb05ea165c1c385cb0e6a00d42ab8da5050e098c49642c1869632441d08d97072605341ca8d7700be00ac6868d4f00620a3c84f8da50af6359c1d6838909460bc43ad875d05ea044c67982b304f21c5c3e88d8d181e303444e8ee10582137c2838e1a87430e4c0a683951aee017c6a7802b1a1a0d2c64880310ade15c46d28d671f12201c42a8e211b190e561c983951b2e065c69d4395805634341a5923b19210e4e147802b1a1a0d2c64882f105ea349415882af119e35dc46c88111e4e48046c6434b869634ea1c3c75f0eba29521bcc59d0ebe1d74888873109460dec1ce80351b2d0d2e6a7802b1a1a0d2c1c381951a4a06bc6cb858900fe36341ce83a91aee359c42c83c51b4236741bc885c870f0e4c1c381af1b2d0e1e1c38d4e8697353c1a581af1b2e0e1c1c9c1951a490e1e0158d0d0ac216242d98379915622a489f90f31c6a391466b811b19e50d3e2cb82b6869736040d78d97075e36321a4c43d0a4d0cd609d84990936012c2bd840106dd084e22787d6825304a41098e1507ce3842109c3eb07de41c2094d0a71c2e0fa483e401788460cd400b850880670c6c5084017866a00cc00b812906f211da094c33508460d3c1a580330a36131c07e90c721b622441a48237042639a41d08526806704a401983b28323446c86a88c682730b1c7bf412980660cd41a4834f0252140c8db89e48253108c29a831d066a0e54217878e80670e1c29c889100660cd42118379134e140c2938191085e04e425589bb02520e4a29cc2110a6914de36a91ca8a6b108c19a8379082a27b2296c44f1fa5142618d91dc896b1bc425a44d3889e14a2260c24705411156227832708a912de3ab8329272112c6193863921f9121617b84848957111422589a4892f0c6c3484485805607f223bc62313ca105628180cc876700cc4db43958696) (ReplayFast.packedGroup 6 0x13dc2788ec7000e05e4017803d00c616ac17582f5005a1bc42628bfb165e47643a6402d802e00dc028800109f613f401584f709e23b1c003802f0b0e0d0c0bc803d00c605340b787610ebe0bac3ad875d05ea342c2d28dbd0aae228c2ac8577050e3c0c682892b166e2ce459788a9098e1c5c07e8ea116264d9c1918a47054217b412490ee800f00ac25184a5094e342c0168cd88003005c0bc802f006e00f4031814d00561d843af82eb09ee1d7417a84fb0ac200ec2bd8ee30aae0a142c085a50b661314455913f00022ce4597815b030600e458986fb19a9000600b802f0ac205e401b80630ebe1d840a6803d007615ec2ab85810b6622b477088a91c7e22ac89f875b00560bd41758ee3050a1bb423984fb09ee169426286ad00a21d7402d805f03e612940008bff17fa1364003817f0a0e465c56d88db21a6446a02fcd3f04c2332202dc05f1a9900ee00b802f0ac205e401b8051007a018c0a6816f0b5600ac3b0875f05d613dc3ae82f509f60a1c02d85770aae16042d285b3098a1d344548bfb181e2cd471f818300763cbc5bf84a50646130202dc02b05ea0bac0bc8287005e158401b805100c616ac02d8d471ade366c2c38f0304c622ac4548b35227e38fc3a6815b1e5e0004675837b094600b202dc179005e1584028806300b600ec0a385871e0622a44578e3f1e4e3cbc030811919bd0186131920119de046c646405b80560bd41758179050e00bc2b0803700c616ac59a874d0de2016c0ab8a47227e121412088ab00d63c0c0bb405b8eba018c59c8b1d063a07748c24051807a018c01b802f02f200ac6808d430ac201f46b58f03115644fc71a8ccd1dc636247c4803100b6321201ec063006e00bc0bc8061011a356c768802b1a0200f42b0875f0eb635ac7c08f0304b201444559137227e07c47e5922b08e61bb42ba8d851c7217cc2fc8d2f023a35e2046c063006e00bc0bc806100fa02342b0808f1a7a354c2c38f03115622a4457913f1c7e3c9c71a8f2f2402331c670811b18f9023e0478d3f0b0e15849208f030a5e31ec4548cc5023638fc0d2408f8ac21d7c27b875d09f642440478109248235cc05f803d0ac21d7c3ad9137227e07c47e5922b02b611cc12c86ed0aea35bc71c85f30bf234ac6b4811d8d1a302a084c5610ebe13dc3ad84fb18fe32347c08f0304b222ac89b913f03e23f2c91584730dda14fc2ba87331912131464785f9094a2ff205fc8ab240a35d43998dbc811f3da409281951985023601584fd09ee13c427d8cfb1d8e490463a819519ed01f6768803680c700bc01b80631da235ac2d5805b099d018e1da839d1da231fc0ca8d2a80b706546974037805e16ac0bc802b037213f427b84f109f600dc047823f00b6049453b80631d89016e0308179005e00dc047805b0cee1a0c32b802b011a344467a8d1d1a3e0e14455913f1c6a01f2046c02b1956162413b88ab115244fc8798cb11c6a3914653811b1951016e34687eb008a08fc34184fd09e2016c0318125023a3b1420d405b802e0bd427884f70d1a1fac022811f011a1624341805b0ab6195c01582eb09f616bc45588a900fe049489f90f3023a035c09d80a90052152c42884c70faa042471a8e451979023e0bc802b005e16ac0da408b8e6614fc76e849880fb0494660405b9b0a0ebc6be403781160182017c02f02ea06bc01b40519a86098c6c4403b9ae6098c69f4037805e01840ba81790076321463d868900561d7c17582f10eb60bd40cb8037191a06247af82850b2e166477182b10f0a067a01bc01718ee00ac63a8c7b0ec21d7c17582f105ea1ab4131828700a2323c39c8597006e2cd449f85570ae21f9a028c0170de20a5c1588925011e2c6a01dc02f02ea01840bc819700560144680805b033200ec684405b80560ec41cf805519fa3e4c655403b805633d402c8cf909fa13dc27884fb1fa233ec2b8803b1d8e3a5c0d38d0a807700ac67a8cf905e20bd401b803b0562342c14b894a80a300bc0ba806102f2065c01880510332016c01b814900fa35340d68d2280fb00c402d803702920bd417882b100560bac143807d1a8634641318297162501f62cc802b05ea0bac143807d017e098c46a41499a9634840ff8da2806f0bc417a88cf055e00da05fcd2104c642444968d130ae200ea03ec0310d12352c68880591f36005c2b487610ebe1d6c89b913f1f4a38f469e81d50ae202fc2ab8d47135a17c44dc405b80621a243a9814904ce016c6a58d411a7e34443e085690b2601f43e787cd227e43cc0ad8e3d210e097c7d1426780560bd417582871a8636246bc8263087e2cca02dc03100b635cc68a81ad9f12200c44f405b8062016c90087cf0f9a44fc71f8f8903e634846d181a78e720d3a0ccc02f02ea0184344875b0eba495a028c17500c21d6c3ae8051005e05d403081790d121d6c3ae87a70d1216647af81970ec21d7c27b84f109f61ce42e5803b1d2a005470084a3099206647368119093506660d38199075635846b188b71a2506666c48d8b116e3462028c11700a105d6017817502f206643af8761002e2a5c04741998eb601840bc875d0332171c3d241a79a8634f41d58c7a8333005c01587610ebe2a5c2ab859b036505d6017817900c200ac3af82eb05e21d6c17a811f024a0a140ce82af006e05d40a381898e7e23420bac4fb09ee))) (q (q (ReplayFast.packedGroup 6 0x1e343cf879d016a030604d84dd140902d600a802327da0a5409380ef08ae12dc29a8e810aa2152c2a1855509be10fc98140238622053c0a5861b0162080a00ac01d002a008c0eb80b3026611e405a8243269e1a243cf831501360cc4165886100f2493c3ed80c0816b075c23c8315025e0cbc11f84ab05c214e425580b521c1075e2a485430aaa0c4c14a80f101de07cc0eb93870f461baa0ebc479062a075c483881f1305075e0f9829501de03c408c812701b211e418a814d02960fbc13481d711fe25e44938989133e140c1818247089e1d5c31d852b0a4e0a7414c88911c0613347aa4269865e1e24121827683af0c5405a8339108220fc0eb83150672211c434834883af20a486990db016a05342728503120a27ac49a926b218e0a6c93782690fc60a740eb8e0287df11e418a84bd016a0ce4423886907de0a5c4a88553889e153e281852687df0fbc00e44bd862a251c195832d09e907ce14a80ef01e2049c09283130a9214543bc934f003a02542a185550dd611e418a814d07de090c430821f065e175439a8e89097a07cc2a982bd0a9e25122a9c97909ae25ba2a7c0b5067249ac41f44bd928e25ac47e8951097a0bfc28190128a93150400e8295024e03c4077854910c10f96189851907c9152618985190aa2150c2aa9223239a1df439f86ea8a8b24dc22289308a83049414a453982a2052c7ce453592c60af449f452f863a0c6449144f793122454317899e89eb24544c4913b133d13c617e82f089bb137426fc445089e273226ec91f099f1f8446342a18a0e0a8225bc9151312260c318843b1d51129e2688a10894305440a58309050911de16784a087430b141d0441f82a2052c26743f185ae129a1acc2bd06024aa43b4425b829a054419693f28193141c29240b585fa0bfc47c401d803a0b5c00e80b50576264419d883f21b648b44b140b5859600760a6801d02a2052c0118a970192049408f808906b2137420f82b51dae11dc172832d016a0a141f882ff123e289c49f81c1096e391c12d8e6a89bb01e44d98963140a112c89944cd83ae066a1acc0c913210a5628c835881934f2c26e873f0e7217542e88a9700f205340a58125023e0a2c15a8277052a24944a388fd097a256418184cd0f3a25ac18e83390426211428087df01920c4c97544cd91fa15442a1814b0c3e13348158f6504c63fa226ed3cb0baa2a5c092811f09b90a560a682b504ee257202ecfef029a052c79a8fa11ece3b9402e829504c200e48a1909f206e1cd481a44dd829a137439a8fef1e6a409c7d090371dca12a480a44dd82960a2c3a5814b09ba00d449690791ecd09de26f827904ee3c8213cc29d04f23e4226fcfed04f23cca26cc451258d133e14280f30dc913364b385f112b91306510893f0d72278225ec94b08962562255c99f21b22622166c2cd2609129e2e893ca894b022498844a182261282242c6d321cd11f628d93ea870708f41c144798eb60c4c88644778a9605342aa8151055e0ad4196872687df1d6c18983ef221911c6130887f1c6910ce4dc89bd236225ba211c7ad2271108699f833a87e31bc40a891a321ae24421f7c32b048509ae15e826a87d717f41f5879909d613d489c82e90bcd0fae17282ef227213bc2f343e98e3e07b21f3c43322b50f16322879a87671b847bb43a182f6392a08ec235023a08ba1cec1c50276146430e439b807609242ca83c8872b092c16382888727186c941438988720e1e1bb842a870b0744949429796e62e740668507052e2e921bdc51901ca04ea14bcb7306f61464189813b01e20a5c5ce437b973a2dcc1bcc09b06e30c6c1a7c143087a1f821a5c6e125f64d1a191c4d5089614a2178c50508f90bae386864925590b061ea84350fbe219c3e280c307e6109c03c8351243d0ae696782b7a2a20d22152c021003603aa151c71f0e3200ea150c30125fd0a5e20a8b90850f134422f8523044b0894245427b84520fc20f6c51b0f25016628c91cd23a2099c0f640318062016490e8fa284f30a6414a8f9e84ef3ccc14b8f0a810f021c040802882131514164824b0a8e14ec084426786224fdc35391390c0a00ea12fc59d2272177c01e42498bbe167c01d40f581ea0b648a4423986024a420ffc5030a4907ce82890bb052e3f620f8c3d5086a48f20f4c04b142e0dcc2bd877c81b7178404983e0802f005c06d40eb802e03aa0eec01708e106b600b88c0834f005c0f441a5802e08e20cfc0170ed9066600b877a832b005c9aa4071802e01c20c4c0172201060e00b929882f3005c97a4177802e4bca0bac0171e2d056e00b931282af005c95f4149802e45620a3c01721ed047600b92088237005c8c34109802e4a6a05fc01723dd023e00b9274811b005c945407d802e47ca035c01723c9018e00b85fe80c3005c8f1405f802e3a6202dc0171d09014600b8808807b005c3db403b802e155a014c017005100de2eb868b036500be28d870f0f2500b603484cc800f117c2858876800300dc768801700a200f40318037029a00bc2d5817900561d8427e875f09ee13c427d80011d8e161c003802d007616942ab88a30ab2051c78188a91c7e3cbc9058cd9023631d201dc01709f613f401584f709e23b1c003814d0ec21d7c3ae84c517f62ffc3a6857b1d0a155c683817f0c722b6a016c03700a2000427d84fd0056) (ReplayFast.packedGroup 6 0x13a43ff8140873710d421f89ce84731f2411c43278c521a5a173cf0f10750b268688884857f09040b185c703790a8e356919683d707ac05942a183920b9c12881fd0aba012400e425b84b6138c25842838c221e7c8e64277839208f48b9838f0f42492474d870d0e0e023c1004269868a0d1c3f24267865646d200ac35d0a1e03c48db80151e0e11a4233805d0152021c2dd83d084bf2d6c61e86b918c5096e193843d0c721dc2124c505034108ae17f901283bb0bb488741d9a256156a0ebc5970e72175a000c0010999069e00082c8834b000426f40878002021a0cfc0010491066600082a2832b00041cd418d8002097a0c4c00104cd016600080588213000408441838002076200bc001002d055e00081dc82a300040d3414f800206920a6c001033d052e0008198828f00040ca4071800201c2098c0010311046e0008182819700040ab40c1800214d205fc001028d023e000811a811b000405f407d8002023a035c0010119018e000807c80c30004035405d8002018a028c00100c100f600088a2807700040284039800200f2014c001007500760008028802b125427c9160800300042aa814b0262030400e8121024e0b4400a82bf206a3b947b38f35204e120401c80ca803b05340a580010366049408f80c102620174000801d029a052c0d98125094203040c6893e826300040a6814b27ae4f2a060c001003a0c3c000801d029e0544098910d05c21d7476080c10f5504c6000814b003a3b240a68315026204ac16b81b70cf600543d741318bd200042a58543029a052c0da81b30cf6047c3308739056a09dc4ac801502610636000814b1fde08ac77241378a0a0bf48094131928e0a844b340c180020fc205ac6890cfe473201ac43b0c620e743ec4001800208fc00a8035016a28b486c8a1a816b00d400a8001016a1d74197858c816b16244cc4035816a262401a800104760a4c47f40b58b0e00d604a81510a9600543d5875d0a861554000832f02ea000c49b8a0b13060c043d78551260604dc2c68131260e096c4ac82bd062e0a0c92189d90d5a439c06089ee800316542c280150aa2150c00082d71c3e1ebc30e80950ae6026c26e40018b0a00042ca8015031a00d44c18959126e0af42104035816a00d20c6c0ef094102d62c38989080a245201ac999184a250a000c585006a16342a8854b0b2a0c3c25e864d002a1eac0008da109ee0c3c25e852f0f5602542a8854b0a8615540c682cb011209a42ea8860806b161418784bd051e165400a85430aaa0c549f687ab016a0254134803503ae03c407786ec806b0c3c25e87ab012a0a3c05a9287006a075e0e281d6806b053416581190b060ad401a86f10865075e2a885430c3a075c2b94269861e09a42ce84c10722144c07881d7027516762a185550dce3af225ec75d065a443205ac0b5097a1d742c64595848216122c6c30f2219161600a85850b1a266448a8593918e436c2c7c8910b01163600a8589921a438a2c3c507019916162c285510a96150c2aa93068b0b00545058983060e438a2c1c14d0296049409381b88b03141c1a4456ba1a6436c2b581408527113c149457f8a0e44bc7fc4269861609a22b9c14f02960c3c101456ba2f649ba2b4c16326cd159e28a877c8ac71a4c2ef8694808706ec02181b481c309448d440cb819603822b0c70b04a60aca2afc50d07aa13a2208c51b08ca104411b41558da605522aec23d2215156e1898f728aaf0eac7e8454986361516331869089b319d43d541238996048c1e644858a361212164c7a124b20b3c388863d0c8206943a541958592065224ac50f09b10afe2b782be874b0e9424a448582264f8217bc5cd05ed096e388825a87d71e7c1f543c58a221212152c32f0789004e00982a4840f0c3410344038a2a4a22199c56f0665056e177815a81b7100c06d45398c0e4aca29ac75b26ad13d62518c00804f0544013419586560652272c31923910bde168930c838f0b540e3415b85ee056a26fc51b03ee0e1415144cd8a360a8c3cb44b78da60c7a255c0f1052911e63ce923088531e7c9a7441f8da60c4c07887b9253e127441a829487df0724a07439d8632138c214882710e60b6c93e4383a62e2242170c75b27e90a6e19782f884d30b4420f41f3a77e47e2060c31b21e2415a05ac4f5064a2452011c3110705005623c8315016a005418885510a96150c2aa814b01820e0c1958023142643649814023816a00540a58311070612ac00a802302960c441c184df016a09a429381f3113603bc25087c9254d09a600a80230a0a27044e680f1052a026c9b241f38a4e226c3e488910fae0cec17e894524d62492060c01500460c5405a8311029e052c19881f30c22080c04d812f018209a448c8915122e13c4489426984d20a6c4b98445099d0a6e26790e305fa1512134c93713064a0450941f3816a15442a585430aaa13d40f98919142644ec98141f3802a008c26f81d7052a03c44e087d883af137c04d812f0182133c48b891d12261414099c2fd0425030616384a0816b0054188875b029e054417c832f27da008c05a91d1239a184404a84df018204cc14a8125024e21842ea845b1d5d04ce19793ed123639ea060c14f02a20be419785510a86155409986eb01e203041ce413381de0b4425040b5802a0c44011814f0eb6054417c832f065a)) (q (ReplayFast.packedGroup 6 0x45ac1f341a18a0e06821cec07d046906863f6913503410b1612582c526350e4e0e4823b0725000628d82e50f3247c4000439b8daa0c341ca4347a642463c36a82d500c21c4c3a5434385aa1b6c2e8875086831c4c384802885cf1ab41ca42c988d64c22060c75d0f320b9406084ff0bc244e213dc63d07d509a630b877c833f1c8c15241958c620c948d340c7818e0b220c1c093003903263d78094810b02140fa807f0039031e06480c70306140c28f84a112f5060e0c18757087a09a443784328307060c2a889a0830703241a380c704f6060c0ca40598f3a00bc8e6859f00b1060e1a08183068615cc3ce91d1239a15d4362819f00f60b9c28f8431087635942a182690642491a173c2e712a60c841f842e78a060b9a1a1c1830626146428d8343073a0df41cd879f0bfa01848e8803908d638dc26480db08110e6e28d839b0c2a180c01483f3033211ac3b784c908de12ea02cc3130f3a00bc0a580630bbe01621cec343073a146c3cf85fd0c1247440cc81ed0b3e067c42886a11ec10e761ce818307350e761a183130852185430183f308720e721f9c199000207b4197859f0c9d0e763ce84a113250d0e0c191cd0f3a1e7c4c9839b068610e425043438a3614643ad837f073a0d0c20e439b868213dc22b839b1aaa149c1348892873b0f6c1ee836107fa0d7408691d703320d1495b436186260a541bd80ed0039060e18981e9009e0d841dc8183239a1e742b9851b06fe0e741ee840106f600721cec5190eb6106c1a1c4ff08da0d720c1c04f03d20ffc0c1879d0ede15cc28d837d0119060e50b829503d2180c1ff804f06be14648e881830686146c1be8e3700510d0e02783bb0ae6049c3a74195862606542b9879d23a247341a181e9080e0dac0a585bf0e1a1d3c09583ce86870d041a1906e832b06541ce804f8626013c1b584ab05290e761f98313073a10a40ca8341068610e483043f386260e74214819508b10e760ca81e906820d0c229906108721e7c8374195885a146c1f981e9073a1e7485a91d1239a00bc36885df032a19bc22b439d86860d0421683f303d2354427b899306360e7407e84cb01121464189818d079a0f2c1a2845707d60662216c51b08da043426343f387e61c3c25d84ca87e7146c21684bb098e132c27c83f2897704441ae840982320a521f9c75b0a36146427f846b0e3e12ec04683f3090e10241e6812f068a04b416886ea890f0a5407786eb0c2a15ec9a2442d81020d742a043f387960d7c37580ef0c150d7605480af003906363c3818c868b15bc2b6855a84f728bc4f3850309a2288c4fc899b085a287421d848709be18a434b8920818f0d1c1ae80c70aaa0c4c3dc85e908f2055450f841f04f62752063c35d068e12f418987b90bd20fcc063841f12ea09ee1a083450a0a110c13d927287e70554078841f052a0fcc4e740c782aa1dfc063841f073613721f9c09b07e50d761a3854b06ba12f6297899a86bb03241a384c101e208dc4c9829501360fcc4e8835d097a26d2260c54b0eae27d44c984c10a3e12822a5c0f11446264c2a589d1088a12822a5c31b052a026c18993650a950fce1a083450a0a11141f982298452149a243c33d10da121a1a3c7550a0e0d141a388390b1d15ce4fa84d113c50056228801489830d1c1a287e511da0ca4260456b8a26439a027c04f1dc645fc2ad452f863a14ba274c7a300c61c4c99d41f385fa07ca255ca170ab510463ad841109550ece28c83b2885b0d0c1a287a1005e0c6c314842d22d6050a243c343068a1092241c641005d10ce1a18345084d032606482c9930a0c6c164883f00062bf449c42c9a67a2612064c433019215444ba40c9886603242228505059203c40f48341068e0d142918d591e3d0b262828341068a120c14a40c989d215ac24380c909d215ac4e38577000615cc28982c88aef1d541a08347068a20ec433843507e515ce04d80a302760c3c48440c989d203bc07880c9059113a61a0834713a62834222850509d203640788fd713cd13a65068505088a0d041a285730a46224c43283f30146243c187813b0a2613a44f34573941a14142228341068a120a2b5c5070a1a271a27bc5030a0a270a243c75509ed0b264ed82c9127110ce21984870192121c2aac99b0aa30c6c297c43d07e113a6281855105be4752064c345068e1d5428387e511260322243ca0d090e276c164852e890f0e444c2936112110b263aa8341068e0d1428586b9059110ce243898509d22854503839708662802290c2cf02f615aa274c313085202543ce8a06890f1424243897b083e264a243c503090e26844c984e9072e262a274c44f0a4213a444844878a060c4c1a083470852262c22785211126019424386ad23a21e744c945518a0613da063c43b018d152e51484291431150e4a7895f089225a229ac7ab012907a6189851903d20a540278e6306e615dc2ad452f800624e227bc347068a3c8a241c09b09060fca21cc43f087226ba274c347068a1d5c41c44df864a0fc2173c34706860d141f882df05cd137650f832907e11336370883689830e74254c4a924dd12f621c84a0818f0d0c1a280c68963214426344a186360fc2219c31d22de21c4219449584960b1c8d144818d5a1dac2f4929c88670d0c1a2862d27750fc61a1834522da050a063c0c70c5a44921cec347068a) (q (ReplayFast.packedGroup 6 0x57c0b485da82bf0b4411d815f00fe4712114c5df0452141c28285a9072203c461b83c5186916a62818bd3184a2d42114c5df061e16a411b8513072203c41a8813b013603345e3843d0452223a2d4c5df0bfe03345968bd30b522b6446387f721b643944488ff90a4e2fc4227839917d516a65e9861f08aa2fac1c9844f0b522fc230fcbc7088a149c44890db227a18461ea922d084e2de41ba8ffa8c172d942fd8b68847308e447345ff819a2fba2efc30f0572138c28085df01e203dc09d80a70b1e10f496790d70ff616de37887c50b6d177e15c85030a0e177c2fa86110b5517d628285031829177e2ef831d061e17d42ff458f8222163a2ffc2b90a02141c28185ff038a0464305861188aa0e4c86c8c428c1702c430583992496186c41b86510d8a1b44399853923ae132c01494010835182e12d8af08bff1414281866b0732436460945fb8602084a2efc30f0652177c2fac51301e217be09d834f81360d3a2efc5df061e0ae428385031d662f44058924b0c361eb42ae825b159917ae09d8541814e15022f0c6110ab9177e2ef839101e20f1448582b88bbf0ae428385031d662f441cc8393179a09cc56645dd81320d822d6c5030b59176e053801c8b6f109c1ba84ca8793309c1e445b5978a2eec7fc8b1e8b6715a403e45b1a3a2156c30887ac8b5f072411e81fa8b5b141460c45ab84b62bba2d4c1b10a4d15b611e81c90a360cbc32282a50e321c7c2b645a18c8a1a5a2c7c10d0039162602f82f880b31c3c02c84ca89e302ec6d5443581964922218d389118d01ee28c807a871705ec16593de829301f411f8148826f028c25040d1826e034413b838b072e313a1c5c13717aa034413b8c1b086a0c6c1c58a8d014649421f5c23f02fe4f6a1c5c399189d018632283eb237a13ac924870d0e0e1684030877484571a9c05f4137845604dc1c580d104ee10c418e8397103e2a42218c313085213c2115c0d104ee04dc92587a3062210a422a858918b504de1c580d10862163c18e8277026e141453e93bf0d2104de21e822b026e1724548458f871603442c782768b3b4cf4448458f887a1f64282858f1e52438c17e8b3c88630e2c068859d086209dc0aa858f0199168605f92ac8b3b09dc14185a71845163e2818505182104de53e81371499162612d8af68717034413b838b072e2f621c5c277177a0e2c535858917ba0fcc124458981461114282879f239a17a4293889310ca45921c5c39917b103460688bd500062d4c17e8c4d071616722a0c0ad00390e2e13b80d1012a1e7462740d18a82034462c8bd7063a0e2c40f8a8e8a830e2c068854121b213c69b08a9487170e2c06882770eb60e4c2c78c59183a092444890d324de13c43f984330b1113c62788bd68b1f09dc1c5839301a2163c066850521b2308a2c7c0d10a8343645ee4439824e1d320ecc5ab0e7e0762219c51901de1b5416a92b91db60a521c5c0d10b1e09dc068838b006a436457d40d19ca2034203dc5a300f503462a08277086610e403d9361152101ee19783130eb649743ce859523a2473436286d1055601c40ba807b01a2095c7d782948b2b0c4c3ce91d11e5a052c3628594887310cc2a085a126c210e22d0d361151d10ce13b8433072615042d085a71839168618d85a7019a4d94281809b0b41169e28280cc8b471e74353818927ee1656038870d255910ce2a0827708661f6487184210a060bf415d8c3906962d52219c5950fb2438c219850305fa0e449968b468b430a540788c108b2b14143ec454184ee2f5c5ec83130f3a11e48e68bc90bd2140c2938891112a436c45e86650c5201ec2a0443195220bfc2ca41e1a4e60bfc449889b102e1f240f082dd0d210e2e5eb8bdd089e2b3c21891450a0617a45e491cd0716156a0f0c0a30be607822ced0cb18a513c660e84f116a916561788c1e8b27185c30280288b1f2bd412d8c588b1b4644322832f0ba21e843ac87950e0e023a2c4cc5918aa2e5a2c2c17d00fe4fba2bbc5d105ae4f3a1f7c08f0d1d09de13b83ef15264d845ed43ef84ee31442bb8bdb0b0a0c6c0a190db112208f41f782491841161613b8c5117b62be42c18c210722105461d4583918e436c44882488aef15dc13b8c5118ae113c5ed932d07222d5c61d82fd0a060d6a2bbc2771842314428280cd17b509de95782768ae71e849be456d811e01b42ae45518b8e08fc04291f684ef09dc5ec440b8c8a0cbc11e81c900da102a2a0d22d16dd09de5ea854104ee141c2a88bdd07fb10f41fe45518c8a49645b7854b86924544916427784ee2f542838bd7089e0a4c2938a6b1126439499683910aa109de5ea8541177a11142a5827714d615562838527226a1fb213bcbd5177a111428385271122436c1878277259e2f722a8cb231ff22f222a5cbd5177a11145eb85ef01e9150e3fa8ff88a832b3c2c98bd48a5f09049f8428b82be06e439f828a89ef1f2c46344a1886a128226fc75f1cb113760e4823b250512f644684bc818f22cc26e400d818e003226ec0c7110d1306063888a897b031c44444ab818e1ef2061d2cf1b6a030a250c7e1259d120631887c288ab08f41f74439806a28e2219c03515c110c65ee8acf08aa2f5a216c5d11cc11006182853284b710f412d43ff89021da21fec5070a4e0fce108889087e34dbc00e42a1811e0a821f3c631118e) (ReplayFast.packedGroup 6 0x1324101c4c5022221620f7c44509ed079e18886d104d106de18885bf0e7e164c3be41a3a216087c1704179a18a149a060c75d03920a6a05bc0b10c361062013c30f003a15040134031861e150402f802781da04ea010ce1d26090066114830f0032008428980f708fa03c42c780a70275008600c82290042073402c402184520064387851b061e009c0108111021a04642a0813b09da048408f84c51da23db4428874f0e9a151c29d828b0dd9008600c82290e1e132c0108069006201be16b812c806308a400c870f09960084037838100d2003c28d84c908d6009c76891d70c6e128c01880ef0eba1dfc0ea8127025e188421e836d1d5e1e8405b8f5f1d5a05e46d581a300aa0304400922a82f341dc7d58dd3116e40ea060cead11960aa438040b7824e10e431986ec80631c3c31b845308b202c470f87a1082d009e00c82290e1e146c3ae830f01c60084089810d0a8204640e2813b0242047c27684c5006221f41dd874d0af638140e4832f03ee05e401382f8806308a400c870f01c600840868541061e046409d81210a3613b42628031023e44a2018ce25077e4aea010c70f0a361d7418786370992475c2f5846b08da150409d80ed003a017c04c923f01761e6c17c822d08ee40b200cc2290a360c3c1018519039a00647cb846501ee0e4411b80f1090a1c7c0c684c70bfe3e1c1dc829501820dfc04d80a70f1210f405b915511063a941dc83bd1c5639746d68ea7099e0bea00cc2030032088c0e682290a32146c3ae803103de029c058802107c2150427f846b0522132c071837500d20e0403a87490b2600a42ad83450afa06dc097812c836f10f428d875d057606dc4128629067620fc423913d10d20d242718424836f0aec12b81b703ce0cec18a90de85231d7428d8519044602c40108283087a115c18787230e3e0a7c01c878903ce0b840e48271817639c20f7c223039a146c187829506f603b4093812503de13248eb84cb08d609c4148805f0bb90a461c080750b2600a42ad83450c6509c691f80bb0f3619242488593221507be14a8125024e03b4187837b0446073428c851b0e461c6438f8199053e164c01c83450ab61e242be803d05c20adc02f8075098e0f34148843d0e92114c19f91bb00aa372c705815920910736088810d0a821022018c2030032088c11482830a32146c3ae81d5039a029c0588457087a00841f0854109fe11ac7a590ab04e2132c8548069070201d46f480291f92403c2ac8591053a00c40f742718eba146c28c84ff08d61c8c3c4825703ce403a0e6c2830a36073413884c908d60a4422b843d1d490a46243883684e30a540938125039a3a0c11185190a360c3c39187190e3e06648cc859300720d142ad87890afa00f417082b70392220c26383cd090e10f42298a5d0521073614a82830a3648fc05d81c907260b8422b843d201e124441291990f35006610185190bd6044407782290a36006426491d7099611ac1c080690b26055c09691cd039a09c43c685e6803314642f581110032039c077851b061e1c6438f818d0b26055c8e681cd0f12179c13884f9025a131c04390c083df07bc02a42b783320d140dc42238c0a1fc42ad42038452146c18782030a2603dc1c8823701e20c7c2ff83630276029c2c78f9722ba3b7c1bf85ea840708a41878203044615b41f4866b0176033429f866b0a36190421e82b71d56209433a88b087d308a424a8203061e15b4111866b019a0ade15b86588447080c32582290a2e02c40e284550c26387c08c80ef01da0394092862f0bbe088c1f48607071a14e43a446078a36181c6d5841b0cee13e441284c706fe0a42303c51b08a219d441282908a73135c623931915dd0fa621e8e810d1a39aa111c203045218bc0e280ed016203942ef80ef0232387c30985170a3622c411183e9085e112c20d829109f248921f4c3e91d5e19e473d43e98162146c92a8798840708a428d87af1162080c33580cd0c99080e28d830f0a2e02c40e2932d01da039408c8203065e46cc32384dd0f2e18640cc42039162146c3ae80bb0bbe196c17782030f22038c8eb8624840714e40f683e903321c6430381630405196e3cb879923321c52111ce89247e02ec7f782230f3119363d7864d265a14fc3208ebd247e02ec3cc82232069193621e87af0cd6115c1a48eaf112248fc86d913d0f3248b431493c316d5192e114830f0c9615b4326865b0cd6033232dc66b0a4a224486d88c715a91966463922d15711936325862f048239ca325c2290f5e146c7589027092246cc05d464196522fb435c8bce8c77113c2228bc08c3f1464389861f031118e67fd8ed108ed0c7618e88911092226a2ffc5ff046d17ae18780ef01ce17aa31bc4ed1ef915ae8f58edd0ad517fe8ba831e882f475c3a58ee3082e17fc20e46338afa06e2303c6190c0e00a22efc5df003918be22a80ba8c5b1b5441b462588b2188620b924d08350f7e03784ca82bb00ac0ae43a58132475c1ef8340867f474c1d2833f20c1187e38487330b51184623584c88bff184c22c45df80be3b521e2c55b0c2e18141a083c50051176e02082948b53164c2ad43c588d61aaa010c02108da42f2114c229265a177c1e285070a0a16b41d98c36878b08a499685df019a2f1c22285271122436c89e86110bbe17fa0b4c44f099d057e0e4823b220a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c40f080f9006507860b88019006603bc21981c515ae19fc82d8ae7063611143bb852282e300cc0b89221251e03440f085c906862b1c3b28b0e83c348840ef8ac720ae436c41f869283bf1b6c16a9327049e1be4947922106160fb423c9347083e20d415585d5232505c601981710b922b5c33f80cc82e3090c077830b05aa05c45788acd08762bb434e86d5052a49741cd883f089e159c2068af3157a4b947f14171848603bc16a850303be290451a8a3d24ba0e6c2278a431466210c3b2852b0de209e406880fd02e1077e281824301de0b540f086d50a6e0a5492e839b0ab6054c04d85e9142e077c40a881b102e21a442085250cf24b4c19092e50d222b620f0cad70d322c1a019c0330b0e2b52019c03303c2081c58541838a361d74232829d01ce144c37c91b700324e7427f83650305081e1fc8af709a22bbc3398207161a1d9456243f995aa0ecc20a8aee83c300cc0f08ad50bca141428183f915ca1974577443b892e28da1fcc30d0ce610a473f41f98ce61972019c69b00662c1458580d109aa134456e8aef24ee081c572843b158900ce34d803303c3142456b4033960a034456a83f915ca14140f08033147e041c56280ef052a146418682c71e3a011c0fc838688771414221868a87f34cb41fc820708750fe699685e50a0628dc142c4d307f2125a0f5c5030425011e163824b061a03bc14a89ff050a011c04881ea8d371a6c585469d959a2b7c0f08a368d372c141d9801915aa2bbc51f85030d33113c17f835a887710ec29488911136436c3e4922d0cf11a5628d86328d272b5c24b8a408cf319e455c468b820e14aa0f2c1e5027d19fe283850315e119e624b8a328ceb1aa412b45e38a76455a021c1b50086178a339c79f112d17162e292ca8cdf059c5c3466d97b213545da4669a46e2eca2c9c59316d5198e26884d5175d19862688b4c8cbb0c3432e465f85fe4e020e5c1cb1da919763708897270e1eb232dca8709ae29e2104caa3188e0bfc21e85030fad071e16a86db038e3b2c3a8874b049e3c9207cc6db01f20822065c51b0d2e1c3c09880ca828b0c940a246598f421914349459f865a1c44167856582164f021d5c2cf02590e8e2b282d387460b4c1d543a387460ebc1d88dd68acb476c6f445159f1a1cb4376449f84be417a157c2ef05e60b2c15744378b1e475a13dc487092a12148f087f10c9d08ce13d85a5046509462cf885081d309440749170884719b42b280708833041c9339056870f0c3495c8422859310dc1c340518a2a0b1c028901b05920af2028c30d065e1b7c028440f8832106c1b483dd0039032e978821e80a31b3406580711c960e140c38050831b100c28a875b0c8e192403881510076119c3c58567081e127a065c515031a0e1406542c98c0618540654157865e146c32c879b0c92191c0ab80510c2a0b2414546598626146438c871f031a0a2c1c2861502ad01261898519232a012213dc27b249246f427580388b970f548e041638b96058c0de407b8f3a01ea326c32d27d1168e12f91b880f70cbc2d184eb23661e5c323807a8c971fd482b4643a746125a2cdc59b0a1d18ce3d08f0484ff1ffc13f426b8df609aa1d5d073214a0eac6f546258622185c2b4459f8b3e3b441194621861e0302304c44f17110a8e87282a2886b09ec3cf84350c1244e230dc4eb0549186682b8a568c0f0f5441c442d839e10b2144c2f305d20a22302c8ef16e917ae458819f0f5d178611f93428bbf11ac90645db847e190c9b5455f82f606e2216c32b1d15094e015825285531e7c1544335a302298a180c42d0989026617f83011505017e02f809884ff1d542af42798de209e207ac44f01e908ae27c833482bb09fc0ae407b8f3a08aa030c06100f50e2e195838a8b0b08fc2c24577848215da1a3c7a3068d07fe26881fe86871e841a144bb821a12ea29bc2d50a6d002e130800a8baf0c442f040618f3a0182241c01901a10e863d08482857b0cac1d041098656042209ec2bd02790a1e2818286866b13bc19a42918f4200bc241863d05210bee38b82fa8b9b06445e3459396ee1fb452b459186a63a322c4c3190d211186051936c82db14143ef8460809b4c8436c8028809305b40268049052900fe01f85da8adb47b428742538392094a2acc37b0a5d0a7e14f85888a73150409791a88a6321ec93881fc8a1f0d142eb42f98a1e0d9c24c42a184c63b9a129c18504a60be2022c1870089094e1298187054114be3ae853089f70c843c740d785e6035c02f44878a362092022c725056901060228041093110b675084c6884b0dfc03b44179da2430415a43cb87960f3c02585cd06e504562a0812f01c304540704409a01e40441d48ff287d30be41bd829f09910efe3a783bf0ea10f864418eb90995048e1be81230e9d02e672780b8877f15f41a043b986821d3a100c2010af207ea1bdc4fb277a0be204cc01d0a8202621b1c5070a0a2b9a19fc44f088a2b8a17dc341053e4bb2170c5d105ae14ba169c3b50752374a148c14f05210ade4638ad28553146c8de429d81e649a214dc2d3085901ce23284c500e63e5a148c70f0f421d1c2e781ec836f06dc3a641578a2a055a145c071034909a601e91d684071c8c10188248453146c3ce8f048407132c31483750855067e28d819e83db119428d870f08fa1e8410181ec843f) (ReplayFast.packedGroup 6 0x439482b8387058a074e5bb8293052d04e60688a750c320ca4931876514221bc409c8a56835b055c02380db05aa390c06f811d81ce03bc18591410a2e04ec054835d0b1e14b206fc63b0a4e224c87282b9070d036e16a80ef06161d6c28c925d052a1b5429b834d25720a24176824f0af2036c0d681eb1c9a0aac08e827501bd06b628e824c82af29d486c8a6e808f074c11a8047069e14ac3d7831b02ae03442688c41052608220abc2d1065e1d74077830b01ce146c15381570f2e191c8a08517033204ec0b392c301520d740d694028a570a64066434f808e0c6c077831d869e0a520abc5f505fe0c6c10982f11859011e5388355046a074c07780470c461d245ba82d10112055c0968eb301fa18ec29542358a120c7453880ef061608d4168865b8496176415e431d863a074c07782950136034402380510c7f140c5e740518a4a224486d9057112a1f7c9a88296808f0144023431d8a120c7224ac2d102ce472a18ec1d3092a0c7431f8235887a477419082350c930a4c5bb463f863a074c24a80ef052a055c04d8eb30a4a224c43283b3052e2dac1fbc5f307ed0ece759854a863b074c24a831d0532149419ac89121b60f4a18ec1d3092a055c759841483a7074c18e8285850a034416283b2863b074c142820501de0c2c07382d1058a0cd417f831d0a2e04ec1ae81110a590c762fa8329063a084c14b431d863a05e22a4c29509760d74296c07f02590cd60e98285058a081419a835597ce0a4c5f6433585a203bc3a48b75011204b407e84bb1d6643142954285840a03bc1aa82d1011204b45f7824981fa1522102c0ef061612d432d80e705a202240968a7101fa044486390db11220924540851706ba04ea0e9c1d3040a034419a828504e20b143b2850317250cd60688bef058a1d941fc420583a60cd4102852d04e238b41a0452d84e210362838503189508167218525112643945f6820517cd0e1e5f5820517e10cd60e98335050a09c42818e2d18810a161388503050a311219ac7ad0a320e1c16880ef052a039c5f782c5066a140c7598bcd16da12ec1ae840d089e05f499b43358652475214cc5070a062a220e9ca71154a0b140e98503150d074e18d8a11153e0cd40e982990a5918f6268876514b5186e54584d11529186653484d114d518168198a74846719143cf8233255904e607e813888270cac20942e98c3229aa0e8c7a1071e492417982e903a2199c05f404d85aa4c8438786970c92191c038804d25861d322fccbbd09a22eea2f7c293176517361498bcc8b830ae453a441382f6104a14ec24b057a0a7476b44b5896a2a42291c42f0a55147e2838bec89ff19b400a8bed03422f0a27dca730a0e105226bc54b16e912d62688a8688872a8c21dc643175110562a58a5687f32db45bc85030c0a43721f8c2b916f10fb621e878e87a748b45ba43b39bfe13443b28b92873b186c09d4365847e0e7213ec50303fe117c13e430d96f216845b7429d81fa12d213fc107089614aa13ad11322c609d40ba4235868213ec14b42278a361324262852f01fa0dd41e9923c830b086c0c283f0835b089c0be81ac82ff05fc2e081ba845f01747d841478d9205d208dcffd028d016e2ed830b04fe08bc11a863f00b61b8c08d427f85e619bc0ad408382fa020c03b427584ea406a0a2c27f0289078e6258765172907862ea81bc83372f348d28bd281331fb418385f911b6238c0cd8819048a4ccc0f1402f81a20c340f08171053a160c017834709060262017c02f0b990a760b8858306ca05c4186829c8743220c180429d89060a7404cc09921c50a7628c829c86cb0c340b88bc30032389c53841918322312a1aacc4909ae303a186c171064a0c2c28b80ef0bdd0a7618680ef0276026c13c80cd0a3e133a13cc32523b909c617f862683cb06445e9402f8f4200ba0f0c0d103c205c40f2827906aa0a74219824308ae10f4138435582e207840f2827903d60a721a0c5070a06310a14ec3190032050c86d883f0b1222d4550427984f22f0400c8e2714dd09e613c8be90eaa4a3c5e68503064a006453788c703820c1c3fb87e321ca09143b482d5264909e61aa819117d507960b8803502e2079413c890b040d09e61d98eb3040d07960b881e503c1081e22784f683cb00640f281eb861a1b542b386150c060d0407784bb05aa14dc09681a90e990796202938d14e507860b880d10032090c0f081eb0f5e39ec5808ec30df219ac0f284f683d703bc14a809b087a133a0f0c0ef0616145c09d80d1003207840f2c8c7089e436c41f8be7092e2a7a0f0c09b099d05c600f8aa9003e07840b881eb15620e640f241eb83c2007c1878171089e033c55a8415155a107c23c87b915562adc2f4918a83c3007c554801f03c207962c38ab483c3007c518817105fe007c18d82f115560e5c20f8ab103d62ab20b8c01f156500ce227868a803f00cc0b881e1003e161c18481e5159a1b6c765928f215d079656c83290a0e120c26891d4803f00cc0b881e10b0e141c241801f040e0d0c0f28acc840f120c00f850715a6113c61f41e589a2079200fc0fd020e007c55c41e1806605c40f0858707fa2b620f0c587146a0784566834305262b4a0f0ca350a0e0a4c56987a1005e03440ff88911126436c872830b01de415c8cb82e7157100be16a83a124a600bc31e804c82e3)) (q (ReplayFast.packedGroup 6 0x434c254939a81f70b3c081832b0aca0072079d345229903be1358b8a81cf03c428988cd09321b5c814409995e62f4c01a8c4480b71c8c023c2cb237d001e5f88bdd09a2001a015c4d10afd004e0238259002600bc00f80eb061603bc01585010a0e141409d80fb01364474910811d02a6039c0b28343099e113c5f4402b805602640a3825901d6011c009802f0946016c12c802f003e0b549b084d109aa128c82c88c7040e1fdc15181088133051c12c80ef061603ac0238013005e007c01584d509a205240e080ef06160c9416a84a30db6447491086f9250a071c0a9809b048a1eac073829b0de205943aa830701321f8c87d80f282cb2fc43b28b768293128c46387f721b6439441f858920b206b41739196828f051c0158259002600bc26880eb008e128c00f814900b7488437c83430136016a0a4c61926322a220a3c259002600bc01580470946007c0a3814924424c6430241498c364ce430c414784b2004c017802b09a213540758047003e2a245538a7b244207bc3b2923714b104265d78573179903ce5e98bc725422ee2075c04704b2004c017801f0daa03bc14a925d0b92156c1cd809b01d617a40798503021213940b48bcc821305a454240f38dfa134407984e50211050660991a5183104260b28b6c81e7128c31e861a808f0964009802f01e6042402384a3003e05040a3931909fe0d520a3d36117d90506551931914e103ce0848259008e03cc009802f003e00ac283850506161be404d811d02820b1c78e815301ce242c267844b089e2edc00a8be8828310ec5f6411d94e62a0c87184cf0896113c88180151541046e3fa88c68213004c00f8583008e1be404d93470bd2004c00f810909ca2f0c267927708962ed2084c0470df2026c009801f1502133c0fc810881f70a649b08e42808f0964009802f0946011c25a93610c45039e2c492190cbd011e0098279003d00ae00986fd003d004e02380f301ce00ac16a86db223a03ec144816724421be48bc928f250a004c04d846705da052402dc43d00a2149c283805b26c22a849778a6080b72fa49778b7680a3224486d929501a2415c14b864905d100ae073804701e60b44028802b00b6034408d811d0282141c22141418636149c29284d50282151407e93b709e9050653c8445002a2a0208ec59d0237016c023805101ce046c28f852509fe29c208dc05b01a2011c079802b1122436c82b8b7480b7011c37c809b01e6144c028823f05a2039c2328237063e047408d835100961ab437186cf01663b0c81780fd00fa073c2ed805b071e174c01483150f521a3c2b181410bd210bc3fb886521ca0fd472d8c3280a3039c02380f3005601440a38183031603440e885070875074617f831b04e2149c26a842f218a074445d8c0904720ffa0e8c21318d1062e124811a8307039c02881830a0e2a8a0c1c1090a4d051e1aa80df94e629bc283833c80a3224444d87c900a2125c448805121b6011c079802b01ce037c068905703a5037e37c851305a203cc232811d121640bc0c180de80a3436c02380f30056039c028831b218e03f408d80d120ae0a5c53081398a0e17ea08dc6f90a260b440798465023a04b4044902e80a3011c079802b01ce13ea015c30b05a201440158f1c8213113c54f40e7808e039c075c15503bd039e02386f90dc203cc168849524da0a24176824f01ce07e4726836481cf011c168926d0dc203cc14484950df24a341769347112e1eb4211806d031607749af8e9a80a30b44185824b03ea10b48c490c9003901363d091bc808f011c026805101a204242e4811b01ce141c28181471c85039e02381090236172416a805101a20134077830b047e16142e880e7027206b432181d10a2e04ec05480eb0d5a09c4268846303c5074613884d103c606845c241ad82ca2ddc1fe8b7882cb0c843b28107094e2f4a09cc30b0f4207448de8e9b26510426077830b0212140409d809b06e218fa084c047047e0b4402880d1009a03bc18581390c86042428b816502760cbc322842900da0bcc2ec82bd04e213445c9410982720c6c023823f021201320b2c04d00a204e417f82850c4d04e6023823f00a20344077830b0c46149444890db10f2415c09c81ad085205920d6c2d101de0c2c32d83d282cb0a54119939d1d3504e631182d107f20b1414e8bd280a301449b0804c82130b4417f87d7085e2fd42e982f70112039c96c40518946011c028811b02120ca4190830c8213011c1a38e4307d9039e0b293cc81b72fc40d08bc680a30144721841309ad014616880e7008e03bc20980510a923aca028c2a907e20b4407380ef00a21d242a485d3011207a409683d101fa148a028c32123b901360268299019a014408d804d05321052028c04d0a5629c2026c0470b9208142848a70808f011c08d8109009a036c06880510272141c28181478c862e5209cc31b0272190c14b413985fe084a08dc0ef0616092c195811b07290426026804701b60b54028811d0cd60bfc21e835a80a3013402380db0a55013602380db1c8603bc1858139009a0344084803300a213442e6905880a30144292809b1122224c09d90db21ca145c82b8592806729bc0198a5682130cbc3ae82d501de0c2c1258109072a199c0a34139808e036c72181ad01a204e472181eb03fe0826293844f179907ae448889321b6) (ReplayFast.packedGroup 6 0x31204ec09d1799036e38981228197049c14a40c3814200140618bc512160a4c5e080cb16d6037c34a80da81bf028400280c301962dac5e282931782242c0098b1f177a060c5dd81a701b70ae406d40cb9216152a061c0a1000a030c5b580df1d66032c11482b9178d037e18980a1000a011c0aa87b9178e2f042f4832911d1032e0508005177a3acc5dd85f903fe1bf44488acb00c206c45e340c38142001406180d1096e001405083b28187415c3b290db178e224402381ff177502866129361000a004c2d38a4880d70b5c2744051863603c418e4047862611e2019c4d1188100ae2688c14802f13445a74015859e1e8c03185b926e100160d6806b000a005c5398507002a034428d802b14e218cc20a402b802a034400281ad002e29cc0098a4500d629bc06f8405112628d48728ff90196042a00ac005035a005c539850700262914035818314d229c40158015034e299413f8a56805706b4002801714e6004c522818314d229c407883050a0e01ac28b8a6f0066113c2029149059e167c3888a350bd2040c1ae840f01e60fec9f24017835a0014035818b038e29c2002c06b035a004c0028017031600ac02681e2805701ac00b818b000a06b40ec80d0802f01ac3ae8517002e146c01580f108ca3ed421e82f907b60664113402b835a00ac00281e2805706b4002801700d6104425d8059087a153c5e74017835a001406881ff002e01ac01580f10646051c2c0929f22c20d540b384f3026246cc39981f68057390c1044017800a03440ff806b035a0c4c0e3802b01e20a5404d8403064610f42678be7176a2b549779161031a2dd42798385002d00ae5e6862309a5001603581ad0026224444990db21ca00140c5802b008e013628d818b0eba005418f82371f6a07b41b48edd07ba10da023c8c70a36004c72180470c82465c9168ad7033e2dda023c633009a01445668ff915ad00ae068889121b6415c00981ad00d6224c87280050316231c43c913d0efe145c023802b0142005427f8b29131e2fb45da83030a0e1dac3b48377071220b42fb85ed0d62139c259858b097a1bfa050c1ad00d600140c580d10026224486d889321ca231c28b80470056390c320919717d900ae0d3918d087a2b3456b802b02e1011e82b88c716ee014455c8507060e1da40c186ad16da2dd40788e3100990016448806b035a0014023913d21b610f4916813f01fa074c28d8202808f001403581ad0976146c448913d21b610f4023922d04062dca023c43d097601641898895117a0cd424387230c5219942f48567008e09ea028d22d1621003672187690d722f32002c1ad000a22543ef889121b601ac028813f01fa003407880a1056e01941aa40a1a61e01e41d58354801b03440d680051122436c09f8101020a03f40a182df00a222540098e43021647041ec800d164e02760c18be8801b03440d6810b09a210f445e87df00d6004c1498149132e4d44050800d109a01943d786410a7e09f4858911f08b20e341ab40658e2203fa002c8950fbe10f400280f10ca60a52002c1ad00d6071c5f381ad00d6071c311843d01a2004c1f188950fbe224c0328891227a436c594898f179e050c9a8930f0a06117c61f82df013602740508005020220e414a800d09560f5c06c884d0916122435d86b31c82130431582c880d706b403580fb1122030c2c08a728187030c06880fb112206b40358a7509760742061c0fb1122030c0d6806b03fe0c8c534801514c903ee0d6806b042229d2061c1ad02ae01ae0d6801300d6030c07d81db03d600540ef843d0652149c29484e30a0e2edc0e880fd247a0e7c93241eb802606b403580c301f6078e721834883b7076c06841df97e22ee4283844b0a4d076e0d6806b0026030c07d81d9887a0d242c085291c86135400a8bb681f7224486d92cf112a218c44990e51122436c5968bf10a0e3fe48cb8bd30d5a2fbc0788015063e12745dc80d106a2415c5bc82cf09aa112c1bb8c3f13020eda061c1ad00d60e5c07d80c317dd0746194843d02860d2486b87fb09c616da061c329072e07440788015052a2ed421e809b02860d248ee80c30ff6138c1cf8f0e83a302bc5e740fb9122436c96781ad00d60e5c5f7406b80d606b45f390d917dd02a6165855e80d706b403580a901f616045f440fb80d606b414990d917e102a603581ad1122224c8728211070d01ae0d6841f00d602a45e68beb015f140c15c40a9883e113c293850321b22f4a035c1ad1122436c03592cf17d501ae44890db035a01ac06892cf0976224486d88c715b248b40e88b7880d706b400983f31122436c82b844f118e225445e8893102e107c5e98b2d15b22de42688303059e1ddc16e806b0d5a0a1c06c8295013602bc05481db01f60984399905083a31c5c07f406b859e47442ad81d90c2a180c035874c83630ca429041ada6c207440d8841f267e0c6c0d641d1984a07420e3c5950f3a4c7a0d8c01326c206c40e390e283a3004c52941c785fa294a0d8d3610a564d842ce8013072e4a5486d883f25220bf45288553149506b600986ef0671062e1898428830706c40ff4169846e11f47da836907ba163a0b3c14917d10596194832515b1042e5e885cd14d103a608580e882934e3456b40cb819629c20a3c5ef176d043e167810f0259047638880fa819711940654109a1b6))) (q (q (ReplayFast.packedGroup 6 0x113c00285ad018a0c44098400d802e004c18480250eba00341978645081618340e4823d027e180403681770b5e16940ae839c801b005c009932d001a05c40199319001a05c400b8013090600942c188c721b622440ff807b2562035203dcc330ce63052019c01700264cb40068171002e00940198507035a0d0c1c181d0806700340b88017002600940d692b10b062f1200bc07b002e0014012858d0066120c0068455061e071c8a9866b0cc2179203dc017000a00942c6800d1651019618785412215005e0028033001a05c4032800d00f600641c883192632005a03dc58326322d12032c005033e00d619283ec80670a0c012c03300261d74012832f11ba057c0094033801a019401a8b630a0e03340194065800a006401a8033001a0c6c0328391087a033c00bc01723b90196019831b027200cc18d8035001a2d1428283ec806b009401a831300ca454c04d837100650196019800d02d20332019c00d00662cac2838b27004a0a4c52283ed05b203d429985e909ba2c7a019c033004900d61c9800480670034002807b16510096019800d02e201940028483004a00d498c88c70b06436c44881ff265a035607c8c16806b009400c8065001a05c498c858302ea2d141c88016804b00cc3ce8025017610f44354033801a05c40328005006600d4996931916cd00d607581790a0a141c6194033800a0474032800d02e200cc28180d5006a0e445a54033890600340b88065063200d45b084cd0066475208ec065001a04742828c2d02e2001418883190286108415d834b0be9050e0b4844f24a204c604d9152823b05e400680eb870605c2032c0eb000a067c08e818d094601940068171040e1bf459384d50cd204c208ec00d01d605c44858207028503ae0a58065831a0194006817101d600145f6932d0722141c33086fc81d700340b888c721b622440ff80d503622c8206ad32d01d50196002806517da067c0a1800d080a05c2032c1d50395014628181ff08be134411240478176090473d400d984a068403280d1001a144c0288047000a03c41c8830f033e03dc09d843d0a4e029c44890db01aa163408e9057052d035621e8005033e149c44990e51122436c02880bb0286069c3d08a9d1d5e0c143b484530d5a4a1a032c00d0a2601440238259000a03c41c8830f033e03dc09d843d014e019429386211122224c86d90e5023a035454e88cd060a4cba0a1cad30c7613da032c18f0802081c565400d834201440a580d1001a390c002830f038a02c470f80ed01ca04640a1843d0a4e224444990db21ca01945e883050ed6415c2f48b6d22161c440c282b480cb01440c180651539050e068800d07c6014412c80bb028602743d08eb109a2198c2e781568287390c0c78183040e2b32006c00504b2390c0d081d1112643942da889101a2014421e8143060a060c200800d0b1a13dc5664143a1b62f440a4814283a3068406881ff0a4e11145dd418f840e2b5a0a5c06101761e7421e8eaf03a2052a028c18f03a601440eac313000a454c141839101362f9c5e19273112a1f7c9a841d383a6063c612818b179e00145f3844f0a060e4c27b8ad483a717d40c780cd0397072c0e8c2830009072e2fa81a101a205e44488bc3179e188c0a491dc83630e4400241a1803200120c7c005003203440d08305030606c40e5818f03a20bc460a41d1800a0684182801901a2060c0d881cb031e0c3c28380f122a6071c3d78179218a224c44d845721ca1f2477c876904ca0cea0e3c1c9065e071a0c7c507072211540c78c4083970c3c0e4832f003203440c18bcf0722454c5e1840117ce071e322823d00d906c60d88587034106c60d08005003203440c18bcf15aa0e440d6c583178506860028bed019a14142818c330722311a0cfc90b0722390a0c6c483000905d646386fd21b6141c44884d316c505b62f482ff25ad05a628285031675059e165817b1dae0ac495281131e11052e8e6831308ae1164966814b01961c342df874e82cb091c1908418827f08f488a405d85ae17440b2858d2492191417585e10b0a08fc383805d229604fc2298089079a234c0f041658e1e1d3a0abc0b9177614ec22885c482930b7c2e541478b1e46ac00e413f8ba21962098cbcd09a22f5a091c7870991042e3ae851b02d1036e2df80da820b0c6c0b241018e12177a07dc171155d037e0ea8004805f096401740d581aa19d2055c0ab0395030e18781c50276144c43e81fa8147144c2b540a184ae05d200bc01716ad001605080c314e203ec28284450a4e224c43288910342028c00280a10186040406f851317da0c4c08240df8a0a431406f4105820a034411b8351111d041686d81a117da1414082410181860284002810b1786188c759844503de06842938ad517da224c432812305520402091cbc301463acc1fb8be68217028406180fb021611142aa8bec821703ec05080051d66030c091852511262194051810b0201048e07d80a1000a030c8628be7014605b49a8410b8f3e47342f49164820b415c0f78b7515aa10d4080c2b917dd03ee00280a101862f0a079d08b11a63e3a061c0a1000a004c0618a67148a141422285271122224c87280f314e61d541828ff90ed229a435688cd08ba181a079c0a101860014533850503de28d403085c08187030c282844501bf149c44a87df0146) (ReplayFast.packedGroup 6 0x43e4203800c813f436c82b4087800a459c5364067800a00cc5ef87630a6a001c536805100261f0c314864d09e6019c35686b9119a2f2a033c0050ec614d45ef8a6d0be238ec46d90db0e224e6407f4007800a01440198013061e072404f858d08aa08f45f28bbf0a1a001c5b886fb00ce1ab435c8bcb0a2603c48a9849d0936029c298816508d2021c0b793ee80cf0c140334007800a004c0198051013e08f40e4830f065602ac35c8007179502ae00280130066014404f8455177e0f54286858d17ca0c1419487550ed2236c86d90d310724e6c2578780813f001400983050ec614d45ef809f16e202ac5df83911796150c82b40ab800a2dc4325919a813f0014310824503920c3c1828755059e167c38881030a82454c5e586b90a163fe446d88e1238220ac1ea8bbf0a2e071401380d9023202ac13782b502a6086c0fd409d8c8a0cbc11f817b0596099c38d82310e42073c2a8815a80f716e41f5403380f64a04002803316e21d9403d4033800a2f8c03d8033002a001498e407b8066004c612807a8133097404a407b800a2f8c0308be4806730940284013800a004c019809880cf027c3b4403380ce004c03b8005164a231c86d883f116a001459288c70fee205c5ae803316be01ec1cb839923062cfc0b68a4e80f7001435f4033800a2d74592879d006601ea04cc00301f501ee002819280cf004c0338077800a000a033c00516b500ce0028b5d05060252009cc250025007e12083ee8027004c00f8051000a2b440338be500663b345364033800a019c5f28ad100662f2c1c88bbf0a1a0372033c00515a20c94182875500ce29b40e080770fc609141238b71059e0cb41364077800a0c943fb882120ae083c9ba8b7080cf0014568830f00662f2c1c881a722a62efc5b8809b118e143403387fb08ba174416080e680cf041c0a24033800a00cc5684051800a2f82009c00515a2001400f805117be004c2408a6c80270c3c1c891530136004a028c01f000a00d65e5803382363fe200fcc25003e01440028be315a206ac3fe88f3006600d42244051800a007c5f18bbf15a206ac28c87f70ffa205c4798033006a473412e85e914da0c0c96b4035800a1e8c5f04033800a46945ef401f800a2f8c002801f17ca00140c58ad117be0c9446387fb0fbe208c3e280bb032a4d9421f8631261e29b404d842b041a01e40e280ab06c20dd40b7811900ed00be0028094804b0014328845718c23b3c581401f800a2f8c00cc005177e2b441f388c717be1fec00c87df08c229b200cc00505062f92009c005177e2f7c5688447099d00361508054800f03c48a980e9003e1502002c013000a063401281b1265a071422a839301b2001c194800d0032140c2838341169e113c17e8035067100660d88013000a4cb422a8393038a03640039181015e4a045a5400d831a00140cf9181013a2c9a003c00500320634006800706361034006860b001a04cc63581831889001e0068bd3000e2cb2012c18d000a009428285030a0e00cc3b2802f170a2e345b5805102aa3ca40778b1480a306340198765004a14145b58507171a0ca40028609006a2e2c19c843305fa2c52017c02f006500d641f884702121532019c0250a0a0014187800d0b5a454c1bc8bc6804b0ae4012402f80264e2c0024011804e004402f402b83920cac26f807d005500960668024805708f40e4832b09be04fc0c38253011e07f2012c18d001a0fb421e834905be30fc448802507aa2f1a012d13d107212b4213401f80ce043a009c013003e009400681b106c604141f64025831a001400f8013072200ac187832522a6026c4638583004a1fec86d90d70eca208c4488323005e438c052843105b60bf446a820a805f0c3c8a980a701e22dac5d680e90a82021c087402b8b0600945e19339186500962c1800d186e4c645e34013803e004c0aa802502e206c456a82fd05e22b92012c01f0026160c0aa800503623ca40d68c251685007e00f802b004a19fc15c402b803e231c86d8891001a001424181ff03224c640f24025801a00940b88b0f15e6060c0c64025918e436c448883f001a001424181ff17a622d40c8401f803e004c30783970ab61ab4002800d020a120c00c81c501b201442d5800d1bfe477200fc1a101a2004c00680050732041400f8e7f15de2b5426885e4803f160c01585f523a9005e17e847480270094009801f005e005c463858321b61ff444888f303fe00cc3b28035233e160c46387fd11e6436c44881ff00661d9401a8013001a31043168c432632066a01ac013061200345c4814123d230b2019c013001a30c48cf8c44802f009400f8273040e1014281807b002d009601280350066026405781b115d9026686c8033806a00340128b09006606c457940338a0600ca01ac25b004a003404c80350a0606c46224099804a081c281807b8362003404c4025804a01ec06290d915c5031619f83290a0a1e3a03dc00d15d22c24282803382e20034082813315b100960d0800d118e160c3fb87fd21ca23cc01287630a0e101413b84f718622d044e590d723420c1406f86f30dee18d43b4876b0d6e031c0b94025918e1ff447990db1122160c006801704e6435c6178c1d0de21bec0ff8323000a2e24616814117e60c4416792310da6144478c81b6802f231c3fd87df0b06003461b8c31040e)) (q (ReplayFast.packedGroup 6 0x6c007800301a2001c389801f10a200a4095801b001e000c06880070e2e00241988087038a00c426384eb004100a600d800f00060344003871700120cc404386f1025a001403c81c501324a543fd87fd0fbe23cc93792bd1855006e0028007004a002429a8585000e0b5c002800f000e0c3c00d800301a2002438b833105f6009429a807f057d009e0028fe71da63f7c2708fe4801f0014004801f004a000c0688007061e003c29a8027047a00a4090811f021a150403285af1b56180433e8681077d00a612884ca804f0014012800900060344003800f0a6a0c3c0138119021a150409d84ef0aee017a013c00301a2003c003801f0c7200241988031004a0c3c26591d70c6e019c8768851038a04ec2a3853b0042039c376812b0e99003e0028009003e009400180d1000e003c08884cb23ae18dc034853500420c3c70f80b10722184c20e836b1cda15c43a64021800a0094004801f0a6a0c3c2298021025e09046d54021825a04ec15d809b002310840424009803e000c0688007061e146c3878021004e0044090811f023204340e2854122a604ec27684ef098a017c004821f0d2d0026441816100a600240dc4027804a000c068800700421c3c28d8073022213249de8621006a00142108ac12632001442540218e1e146c08984771ff601d4008401f800a0094003830f0006034400f8021004e1c240148535047a05342ae8065025e011c08691a8808f072417682d701120afc1b2402982220dfc0414027800a008400f802500060344003830f01c6009c090811f021a150429a823d0b9e15746d586810e9d009e002800301a2038c010801f0392009418784cb23ae18dc1be8067027614e42a082ed04aa14d411e808f0b6601b2010c01f00060344003830f0182146c38780e30022044c090810d0041007e00180d1003e044c0038121061e00940138061066200c408c810d0a8204ec2758046803f000c068830f000e0094013806100521c5c3898709066201c42e7806f010e020404b801e81330014568848f17c9025e18791530caa14f416b80b8810f0c3c07680e500ce13f414f406f800603440038717066200c42e787090e2602b4097853901ae0bd4037801f01031cec9db406f825e02c405681350006034400385cf0e2619543d9853d201601bc040831f0e6e4eda040c373038602e2037c5cf061e1ccc33b84d9063e0f22018c30f09da11b4018837a8053000c068830f000e009401380610022132c8eb863709e60df4033813b015a045429c854101ae0f8412a8071011e01bc2f382e1005101be00180d1000e132c1be830f0c6e04ec05681c50caa14f40408237077a01ba042c005177e12845f240818b9e0dcc37692e10e8e04ac26c83d080e3001429a406781da039402f40618036038c1bf80810e2e0cc417d82d70baa058c1e783cd022e15ec94b4027804a000c0688007061e146c38780e3004e00440908119021a150409d84ed008f13bc1d0805f02c21292008c4c923ae18dc2368010804f1c3c2438485059a1a5428a40258006034400381cd0c3e12dc02c84cb23ae009c0278639004a072402388591da2077429c85dc808f14640f3801b070201d40348189008e077401583c4808f14640c481e707321d6c18791130b5202843a0873f044206ea012c005073211649d380b700ba0c6c94a87fd11e61e0c01240278006034400381cd0c3e475c26580590a32079c25b839906fa0624013873f005619441c981e908ae4ada013c1cd0c3e132c1be80e30a32079c2d4810108de0bcc2a083a5004d00ae362876f255600a2011c50b0585001e00180d1000e008c01587a90026115411e8047061e14fc07b9153046e17fc0538edd0af6038c9f18146808f0c7c033402b8046001c187800301a2030428d85eb002608f432282a5042e453a011c005000e0c3c0288047066e16c401185d70afa029c0158b9f000a2d6c0f98c64808f001c00180d1039a146c023822300c2156c30b819903ee18440384061861e030435186250dd5011e00180d10a360cbc3ad81c9061e11948a991cf047601b200cc00301a202ec00c4035800a2b44592803517c5001e003801300c21ea40234067800a168a030c0070006034405d8051003300140098019173e108200cc0051162121c242867704be14fc73b4007800603440038e1f072220dc11191e10176006400ac01500bb0014a094019800a0a0c13d864f173e10840028ad11d0e2f7a00bc0050131001e0038015800a4a5486d883f15fe005c5ad4007800a2b449b4877f0031000e0028003000d004e00280c8800f00140038b25000a001c009806700ba00540308b18802b001400a918d16ba2d7c99c8b2480c3001418b876520ae2d7c86d8061107e0a045ae4067800a001c02e8b5900264ebc0028b2500c24abc5ae405d800a2d6c003cc25000d010e99e88da801b0cac11f817b059602743d49035254a059c35185c70dcd001e002800716e2004c028800d20ae1ff4479804321862f92021c7a100b900ce41e8898800f0014006800714da0144019801326462efc28b82cf047e16140fa817b0ba247dc1ae81b500860214469936f012e1072006c005000e29b402880330ec6004c29a8bdf005e17c40338b71010e027c46d8ff91c762f2c35680f1253e233424e8bb109e6119c4698367089a01c40fb873b017e) (q (ReplayFast.packedGroup 6 0x1ebc3d4801102320344002810d022604441c68657002a14fc12f8ee91b9a003c706835d002e234c02581bd03720dcc11f85e2802f414c82783cd207e130c156905c802b146c11b80a311a602f415281b906fa455a008c005071a04b409780f10a7e097c7068dcd001f00148278eb51c921f42004c0050006034400491d1239a15d40078b9f022602542248011025a00fc04485ff002d00460028009239a003c04a85fd000603445cf811323a215d41898519025e03c48f086eb00721a8c1c591d7056a0acc0c082ef01761772007c00923a247342ba800301a2003c08f8125052a004400b8835046d0046044800f8012003c008801d023200548e8800301a2473414a8835046e478400e810d02263874088800700920c4c3ad8065037208648ab401da39a17f48e8800700920c4c28c800301a204b407891e10072132c76881b9016a06ca008c009001e004400ac0b51fdd004600491cd001e17f42248313000603440328685272a0f440a881e8801f001404a8009800a000c0688009068a003c5cf811300223c4c24387ad0d0e19ec34485bd0ab6005400b803b007e067400e85fe802b000c0688113025a04bc8ef84f08023044c2e987ad090e016c908827b0ab5003e004834500060344007879f0cf619c42ad8011007e047c00a819d002e08dc2ff8f570996165c9d6803d003b0abc7d84017a3c21bac34f8026802b16ec1e083c7099608dc9d6871d0dd50046004800f0cf6156c1a28313000603440088015009e3b8c8a9812d009612ec1b740158022002400786890d0e1e7c018802a802300242e9800f80120d14189875b000e000c06887ad0a36003c0cb8243035e0cbc2b691ed002a039408c805b07d2004410a8424802b0cbc28d83130a321d6c096829502260052007c00301a21eb428d8009068a001c02483130eb6005c044800f07860eec2e181b3003a05f40bd832f002204b414a84bb021a0f2c05086cb063d00761dd83450b8606cc18084f908ca11ac0f486eb0119005e1a2850f03ae16640b58016801f000c06887ad0a3600241a2800700920c4c28c875b0112003c19791ed036605f40bd8011025a0a5400ac4bb021a028423587190a5e1ecc3cd401186261d6c07680e5023200740e783e8801f000c0688089046e001c0248f5d1fbe3f941c68dc5001e04bc08c8e071e42015c0ac85572339003e0028fe5025a3b4c07e811308fe2e3c5a48bcb027a2baa004c005000e000c0688009007e047c0928295008a003c5cf801b01c201fc1ae85ff1d860db4008879f002a1a34014801f808e438a00ac005173e4ba400a4011800a1eb422d805b048610242268c5c801f01140048125052a000c068800f0f3e0044027831f0dba204c00f823f0842017200fcfe51fce00ac1d78fe28023003c3cf80450012049414a800301a208dc00f83e523c2049408f800301a201fc00893a5004f21d42654011813603841ae8010801f0114004803f000603443d6800f009e10442ff400f800603443d6851b008a00240928295023e00fc00383130eb601fc0138243065e016c029835d001e11b429d84b0804f0024092802680a73ebc059809107d1007e7f28fe71fbe0ea400f40458112002200fc0051fca3f9c7ef8ed3092611fc8914009800e012418985190006034400480f108ca454c11b812d009612ec2c785ff012614bc62f87ad097e014c1e74009800a001c0248519000603440228b9f022606f40dc80a9025a060412180ed025e039400e879f0d061a343da81e907a2006c00482d3003e04a459f4045800e012418985190006034402281e9009e12ec1af812d025e017c3078451270e4e5420d87f104d1017e3d6800f048606f2007c28b034a11ac0074045808a017c3cf80650d1a01840154065800e01240de406187460b4c82683ad2079017e003804906261d6c00180d10f5a146c0de8243065e02a40dc821d04321e6c8cc80d2808b001c024800301a20f441e6837f06fa0114029c68d0379011e0029116808b000c06887ad08ae146c25d812d01da04bc072801d07ba44b43b7808c806337147ef83a71fc500ae0028bb1014a301a014c00517962ec45df84410b21009612f8fea803f001417e931518c9006e0028c02802f06cc2cd81bc801f146c0914009800a2efc5d882d30251001e002800301a2001c1878009003e003c387861f0a6a05342ae85851d35003e00f81c90012000c0688007061e003c00b823d004a048408f8119021a150403282010276030c30084ed09d6006c2624025847a18bc00180d1001e072418784cb0c6e12e474d806522a616bc100813b0c0221f40938125003705fc2e8828d07721a041e84017800a001c004801f0006034400780170a6a0724187800301a20cbc2c6869709723a6c4298647092208b4032820108ee187428b8558802f000c06880070012003c00f81c9061e14640e68399096e0e4c26591d708ae07a425c8e9b0276032c0928017003644a414690ed0a8e10e412b876f0345006e28c81e7039a11dc1958045045a158400d4021800a30145d89339180d007e05d8008803700ac2d4400f82220f7a004c005000e0c3c00180d1004a002400787090a6a053400d801f039208f42ae8065025e04348d482ed0ad20d9200fc00500360094004800301a2001c00787170a6a0c3c1988eb9003e043417082fa803f) (ReplayFast.packedGroup 5 0x3b8005001a002c0008007000603440078a6d164a2f8c1838755002203c418f82370dae042c363926911a614d45f2863906524b3c0048b710fee01f412387e3037e01ec117814e8023003c00680070002000c068800517962c9453680110026168434a8008802700145f18bdf0f860c9c01a4011800a2f8c5f28543259d003600280010006034400584bb00b20e5c003801f24fd002e000800700060344005831f096e0014356800d14da2f8c0198bbe801b1bbc356800d0522004400280430ed214349b08a7e8023001454d8c67026e30a2006c0050d5a02549cb85350e66146c23e8043017a03f43b3837503e230a2005c00d000e002c37790e2801b000c068800100d600140f4800d000e0124000845b012a003c5368b2517962ec45ef8bbf06a611342f982d72076015483a82630ede41da007c007003d003600180d1000200340448457225100363d180db00c5002e0028a6d22ce2f8a004c00514da2c945f18b7115a20c0c0e083210eaa091c171922c8003000415d842100a100060028007000603440048001023e04940068011173e0a3c044801b00160c7c11b8edd001d002e002853f04be3c0485c8f53002642fc0d4819d1f1e002c7ee401388e20ea40794011801a000408f800900060344008831f046e15ec76e86e70996151c0164011800a005a006c0050002047c004800301a21ea40068b9f0e460224007c4170995003600487a90f5e000400180d1001a003c2898465008201342ff400f800a002412f800517c2318c61e831b004500360448001800a0024003800301a200045cf8113002604b4078853f04be003c00680bb1d79003e002800301a200045cf8113025a03c400480130f52477c00c803480030014004800301a2003c008800f0012001c017800301a2005400e800120a214fc468856f01e208dc2a3812d11a604440898021047e3fba010cdcf0042455c1d8803720950006002800301a20004008401d80060024007802f0ba60056002801520a2373c9a690548003146c3ae853f0a2603c42328237091a15ec000822a802b001432b9051002a005e29f849e802b001482a838d08e6136c440884e80230c7c24f400f800a002400180d11d821ebc3d48011001e19c43448015063e009200ac51b0a7e0ccc0788237091a1e6c172822a801f004400180d100121ea43d78ec1000e003c00a8005025a044c18f825f209e37348298ee9076a2ec45988bf9180a2df423d8358802b04b4089851b0a7e144c2328237091a022c4698705054a3812007c005025e03c429f825f1c1a413c6e69053076a003a008c0090f5e174c00180070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33488 : (runProg 6 (evenMask 217) (s33488,get4 s33488 0) p33488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R Z7652 u24 24),(R u1 Z3 1)⟩,⟨Z1145,(R Z4695 u112 112),Z1145,Z1145⟩,⟨Z1957,(R Z5779 u112 112),Z1957,Z1957⟩,⟨Z2764,Z6951,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z176 76),Z3730,(R Z7752 u108 108),(R u76 Z176 76)⟩,⟨Z1351,(R Z5478 u60 60),Z1351,Z1351⟩,⟨Z2152,Z6000,Z2152,Z2152⟩,⟨Z2880,(R Z7120 u7 7),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z525 15),(R Z4328 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1504 29),(R Z5579 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,(R Z6376 u108 108),Z2329,Z2329⟩,⟨(R Z3022 u60 60),(R Z7291 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4533 u96 96) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1811,Z5670,Z1811,Z1811⟩,⟨Z2575,(R Z6628 u64 64),Z2575,Z2575⟩,⟨(R (R Z3234 u47 47) u64 64),Z7542,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3538,(R (R Z7669 u24 24) u108 108),(R u65 Z28 65)⟩,⟨Z1183,(R Z4722 u60 60),Z1183,Z1183⟩,⟨(R u39 Z1983 39),Z5805,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2783,(R Z7039 u7 7),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z259 8),Z3769,(R Z7793 u64 64),(R u8 Z259 8)⟩,⟨Z1386,Z5504,Z1386,Z1386⟩,⟨(R Z2188 u108 108),Z6084,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2927 113),(R Z7143 u7 7),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4415,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5601 u96 96),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6440,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3043,(R Z7332 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4551 u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1828,(R Z5700 u112 112),Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R Z6700 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3295,(R (R Z7577 u24 24) u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R Z7696 u64 64),(R u65 Z63 65)⟩,⟨(R u84 Z1240 84),Z5429,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u8 Z2043 8),(R Z5847 u60 60),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2818,(R Z7066 u7 7),Z2818,Z2818⟩⟩,⟨⟨(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24),Z3837,Z7844,(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5527 u112 112),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2234,Z6184,Z2234,Z2234⟩,⟨(R Z2970 u60 60),Z7175,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z4459 u60 60),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5621,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6504,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3091,Z7364,Z3091,Z3091⟩⟩,⟨⟨(R u29 Z1044 29),Z4594,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z5721 u96 96),Z1854,Z1854⟩,⟨(R u84 Z2663 84),Z6809,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3328,Z7601,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7733,(R u1 Z104 1)⟩,⟨Z1321,Z5452,Z1321,Z1321⟩,⟨(R u45 Z2089 45),(R Z5865 u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7101 u7 7),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z3876,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1477 29),Z5553,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6256,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2991,(R Z7235 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u84 Z921 84),Z4500,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1751,(R Z5647 u60 60),Z1751,Z1751⟩,⟨(R u49 Z2526 49),Z6560,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7504 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4662 u60 60),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1920 u103 103),(R (R (R Z5744 u60 60) u96 96) u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),Z6851,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3397,(R Z7634 u24 24),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3496,(R Z7656 u24 24),(R u1 Z10 1)⟩,⟨Z1166,(R (R Z4700 u60 60) u112 112),Z1166,Z1166⟩,⟨Z1963,(R Z5783 u60 60),Z1963,Z1963⟩,⟨Z2771,(R (R Z6981 u24 24) u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3737,(R Z7762 u64 64),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1356,Z5492,Z1356,Z1356⟩,⟨Z2158,Z6012,Z2158,Z2158⟩,⟨Z2884,(R (R Z7127 u7 7) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R Z536 u12 12),(R Z4351 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),Z5583,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6392,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3028,Z7312,Z3028,Z3028⟩⟩,⟨⟨Z988,(R Z4538 u96 96),Z988,Z988⟩,⟨Z1815,Z5676,Z1815,Z1815⟩,⟨(R u49 Z2579 49),(R Z6644 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3244,(R Z7546 u108 108),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R (R Z7677 u24 24) u64 64),(R u65 Z34 65)⟩,⟨Z1190,(R Z4727 u60 60),Z1190,Z1190⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),(R Z5809 u112 112),(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨Z2787,(R Z7044 u7 7),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z282 78),Z3793,(R Z7801 u108 108),(R u78 Z282 78)⟩,⟨Z1402,(R Z5510 u96 96),Z1402,Z1402⟩,⟨Z2199,(R Z6108 u7 7),Z2199,Z2199⟩,⟨(R u113 Z2939 113),(R Z7148 u7 7),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4428 u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5605 u60 60) u96 96),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6456 u24 24),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3047,(R (R Z7336 u24 24) u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1031 84),Z4568,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1832,(R Z5705 u60 60),Z1832,Z1832⟩,⟨Z2626,(R Z6730 u64 64),Z2626,Z2626⟩,⟨(R (R Z3313 u96 96) u112 112),Z7588,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7707,(R u65 Z67 65)⟩,⟨(R u29 Z1267 29),Z5434,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2047,(R Z5851 u60 60),Z2047,Z2047⟩,⟨Z2831,(R Z7084 u7 7),Z2831,Z2831⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3849,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1443,Z5531,Z1443,Z1443⟩,⟨(R Z2238 u108 108),Z6200,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2976,(R Z7214 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4472 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5633 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6520,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3100,(R Z7369 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4604 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),(R Z5732 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2668,Z6830,Z2668,Z2668⟩,⟨Z3339,(R Z7605 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,Z7737,(R u65 Z118 65)⟩,⟨Z1328,(R Z5457 u96 96),Z1328,Z1328⟩,⟨(R u109 Z2116 109),(R Z5869 u60 60),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7106 u7 7) u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z489 76),Z3880,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1486 93),Z5558,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6272,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z2995,Z7245,Z2995,Z2995⟩⟩,⟨⟨Z926,Z4507,Z926,Z926⟩,⟨Z1756,Z5652,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z6572,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3181 u64 64),Z7514,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1125,Z4668,Z1125,Z1125⟩,⟨Z1937,(R Z5748 u96 96),Z1937,Z1937⟩,⟨Z2734,(R Z6856 u108 108),Z2734,Z2734⟩,⟨Z3413,(R Z7638 u24 24),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7661 u24 24),(R u65 Z20 65)⟩,⟨(R (R Z1173 u7 7) u24 24),(R Z4705 u112 112),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z1968,Z5796,Z1968,Z1968⟩,⟨Z2775,(R Z6994 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z3758,Z7772,(R u65 Z226 65)⟩,⟨Z1362,(R Z5496 u60 60),Z1362,Z1362⟩,⟨Z2179,(R Z6028 u64 64),Z2179,Z2179⟩,⟨Z2889,(R Z7131 u7 7),Z2889,Z2889⟩⟩,⟨⟨(R u76 Z547 76),Z4366,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1535 93),(R Z5587 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z6408,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3032,Z7324,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4542 u60 60) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1820,Z5689,Z1820,Z1820⟩,⟨(R u49 Z2590 49),Z6660,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3255,(R Z7567 u24 24),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R Z7683 u24 24),(R u1 Z38 1)⟩,⟨Z1196,Z5418,Z1196,Z1196⟩,⟨(R u39 Z2032 39),Z5813,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2797 39),(R Z7055 u7 7),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u78 Z293 78),Z3800,(R Z7816 u64 64),(R u78 Z293 78)⟩,⟨Z1408,Z5517,Z1408,Z1408⟩,⟨Z2209,(R Z6128 u7 7),Z2209,Z2209⟩,⟨Z2953,(R (R (R Z7157 u7 7) u64 64) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4434,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5612 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2494 49),(R Z6472 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3051,(R Z7340 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1035 84),Z4576,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1836,(R (R Z5712 u96 96) u112 112),Z1836,Z1836⟩,⟨(R Z2651 u20 20),(R Z6763 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3317,Z7592,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R (R Z7717 u64 64) u108 108),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z5439,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,(R Z5855 u112 112),Z2068,Z2068⟩,⟨(R Z2837 u103 103),(R (R Z7088 u7 7) u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z3855,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5537 u96 96) u112 112),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2243,Z6220,Z2243,Z2243⟩,⟨Z2983,Z7221,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4486,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5637,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6535,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3104 u108 108),Z7390,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4611 u60 60),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u108 108),(R Z5736 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2672 84),Z6839,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3355,Z7609,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R Z7741 u108 108),(R u65 Z128 65)⟩,⟨Z1337,(R (R Z5461 u60 60) u96 96),Z1337,Z1337⟩,⟨Z2133,Z5964,Z2133,Z2133⟩,⟨Z2871,(R (R Z7110 u7 7) u24 24),Z2871,Z2871⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z3884,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u93 Z1492 93),Z5570,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6288,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R Z7256 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z954,(R Z4516 u96 96),Z954,Z954⟩,⟨Z1762,(R (R Z5658 u96 96) u112 112),Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6588,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3196,(R Z7530 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z1134,(R Z4676 u112 112),Z1134,Z1134⟩,⟨Z1945,(R Z5752 u96 96),Z1945,Z1945⟩,⟨Z2749,(R Z6864 u108 108),Z2749,Z2749⟩,⟨Z3427,(R Z7643 u24 24),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7665 u24 24),(R u65 Z24 65)⟩,⟨Z1179,(R Z4711 u60 60),Z1179,Z1179⟩,⟨Z1973,Z5801,Z1973,Z1973⟩,⟨Z2779,(R (R Z7021 u64 64) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R Z244 u77 77),Z3763,(R Z7780 u108 108),(R Z244 u77 77)⟩,⟨Z1370,(R (R Z5500 u60 60) u112 112),Z1370,Z1370⟩,⟨(R Z2184 u108 108),(R Z6056 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z7138 u7 7) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4402 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5593 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6424 u108 108),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3037,Z7328,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4546 u96 96),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1824,(R Z5695 u60 60),Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6676,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3261,(R (R Z7571 u24 24) u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,Z7688,(R u1 Z43 1)⟩,⟨Z1200,Z5425,Z1200,Z1200⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5839,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u39 Z2807 39),(R Z7060 u7 7),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3826,(R (R Z7831 u64 64) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1412,(R Z5521 u96 96),Z1412,Z1412⟩,⟨Z2230,(R Z6164 u7 7),Z2230,Z2230⟩,⟨Z2965,(R Z7168 u7 7),Z2965,Z2965⟩⟩,⟨⟨(R u78 Z715 78),(R Z4451 u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5616,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6488 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3083,Z7353,Z3083,Z3083⟩⟩,⟨⟨(R u84 Z1039 84),Z4582,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1845,(R Z5716 u96 96),Z1845,Z1845⟩,⟨Z2659,Z6796,Z2659,Z2659⟩,⟨Z3322,Z7597,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7726 u64 64),(R u1 Z91 1)⟩,⟨Z1307,Z5445,Z1307,Z1307⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z5859,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2841,(R Z7097 u7 7),Z2841,Z2841⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R u29 Z1468 29),(R Z5541 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2263 u60 60),Z6240,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2987,(R (R Z7231 u24 24) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R Z906 u20 20),(R Z4494 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1736,(R Z5643 u112 112),Z1736,Z1736⟩,⟨Z2522,(R Z6543 u108 108),Z2522,Z2522⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7493,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1114,(R Z4654 u112 112),Z1114,Z1114⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5740 u60 60) u96 96),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2681,(R Z6847 u64 64),Z2681,Z2681⟩,⟨Z3378,(R (R Z7617 u64 64) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R Z7747 u64 64),Z141⟩,⟨Z1347,(R Z5470 u60 60),Z1347,Z1347⟩,⟨Z2147,(R Z5984 u24 24),Z2147,Z2147⟩,⟨Z2876,(R (R Z7116 u7 7) u24 24),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z504 78),Z4318,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5575,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2322 109),Z6360,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3017,(R Z7271 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R Z960 u20 20),(R Z4526 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u39 Z1771 39),(R Z5662 u96 96),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2555 113),(R Z6604 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3207,(R Z7538 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z1140,Z4687,Z1140,Z1140⟩,⟨Z1950,(R Z5769 u112 112),Z1950,Z1950⟩,⟨Z2754,(R (R Z6868 u64 64) u108 108),Z2754,Z2754⟩,⟨Z3463,(R Z7647 u24 24),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R (R Z7653 u24 24) u108 108),(R u1 Z5 1)⟩,⟨Z1146,(R Z4696 u112 112),Z1146,Z1146⟩,⟨Z1960,(R (R Z5780 u60 60) u112 112),Z1960,Z1960⟩,⟨Z2768,Z6960,Z2768,Z2768⟩⟩,⟨⟨(R u84 Z177 84),Z3732,(R (R Z7753 u64 64) u108 108),(R u84 Z177 84)⟩,⟨Z1353,Z5479,Z1353,Z1353⟩,⟨Z2153,(R Z6003 u108 108),Z2153,Z2153⟩,⟨Z2881,(R (R Z7121 u7 7) u108 108),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z529 15),Z4332,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1505 29),(R Z5580 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z6380,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3023 u60 60),Z7307,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4534 u96 96) u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1812 u103 103),Z5671,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6632 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7543,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R (R Z7670 u24 24) u108 108),(R u65 Z29 65)⟩,⟨Z1184,(R Z4723 u60 60),Z1184,Z1184⟩,⟨(R u39 Z1989 39),Z5806,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2784,(R Z7040 u7 7),Z2784,Z2784⟩⟩,⟨⟨(R u8 Z263 8),Z3771,(R Z7795 u64 64),(R u8 Z263 8)⟩,⟨Z1395,(R Z5506 u60 60),Z1395,Z1395⟩,⟨Z2189,Z6092,Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R (R Z7144 u7 7) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z599 76),Z4418,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1566 29),(R Z5602 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6444,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3044,(R Z7333 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4552 u96 96),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1829,(R Z5701 u112 112),Z1829,Z1829⟩,⟨(R u113 Z2615 113),Z6704,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3301,Z7579,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,Z7697,(R u65 Z64 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5430,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2044,Z5848,Z2044,Z2044⟩,⟨Z2820,(R (R Z7067 u7 7) u64 64),Z2820,Z2820⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z3843,Z7846,(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5528,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2235,(R Z6188 u24 24),Z2235,Z2235⟩,⟨(R Z2972 u60 60),(R Z7176 u24 24),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4462,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5622 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6508 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3093,Z7365,Z3093,Z3093⟩⟩,⟨⟨(R u29 Z1051 29),Z4595,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1856,(R (R Z5722 u60 60) u96 96),Z1856,Z1856⟩,⟨(R u84 Z2664 84),(R Z6817 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3331,Z7602,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R Z7734 u108 108),(R u65 Z115 65)⟩,⟨Z1322,Z5453,Z1322,Z1322⟩,⟨(R u45 Z2095 45),(R (R Z5866 u60 60) u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2863 u24 24),(R Z7102 u7 7),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3877,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5555,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2299 45),Z6260,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,(R Z7236 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z922 84),(R Z4502 u60 60),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1752,Z5648,Z1752,Z1752⟩,⟨(R u49 Z2528 49),Z6564,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3158,(R (R Z7505 u24 24) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z1120,(R Z4663 u60 60),Z1120,Z1120⟩,⟨Z1924,(R (R Z5745 u96 96) u112 112),Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6853,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3401,(R Z7635 u24 24),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7658 u24 24),(R u1 Z11 1)⟩,⟨(R (R Z1169 u7 7) u24 24),(R Z4702 u112 112),(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨Z1964,Z5784,Z1964,Z1964⟩,⟨Z2772,Z6984,Z2772,Z2772⟩⟩,⟨⟨Z194,Z3738,(R Z7767 u64 64),Z194⟩,⟨Z1357,Z5493,Z1357,Z1357⟩,⟨Z2159,Z6016,Z2159,Z2159⟩,⟨Z2885,(R Z7128 u7 7),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z541 76),(R Z4352 u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5584 u60 60),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2335 45),Z6396,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3029,(R Z7320 u24 24),Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4539 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1817 u103 103),(R Z5677 u60 60),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),(R Z6648 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3245,(R (R Z7551 u64 64) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7679 u24 24),Z35⟩,⟨Z1191,(R Z4728 u60 60),Z1191,Z1191⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),(R Z5810 u112 112),(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨(R u39 Z2793 39),(R Z7045 u7 7),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z283,Z3794,(R (R Z7802 u64 64) u108 108),Z283⟩,⟨Z1404,Z5512,Z1404,Z1404⟩,⟨Z2203,(R Z6116 u7 7),Z2203,Z2203⟩,⟨Z2942,(R Z7149 u7 7),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4429,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5606 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z6460 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3048,(R Z7337 u24 24),Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4572 u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1833,(R Z5706 u60 60),Z1833,Z1833⟩,⟨Z2628,(R (R Z6736 u7 7) u24 24),Z2628,Z2628⟩,⟨(R (R Z3314 u96 96) u112 112),Z7589,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7711 u64 64),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),Z5436,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2048 8),Z5852,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2834 u103 103),(R Z7085 u7 7),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3850,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5533 u96 96),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R Z2239 u108 108),Z6204,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2978,(R Z7215 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4474,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5634,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6524,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3101 u108 108),(R Z7370 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u93 Z1076 93),Z4605,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),(R (R Z5733 u96 96) u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u84 Z2669 84),Z6831,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3341,Z7606,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,Z7738,(R u65 Z125 65)⟩,⟨Z1329,(R Z5458 u96 96),Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z5871,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R (R Z7107 u7 7) u24 24),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z491 78),Z3881,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1488 93),(R Z5567 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z6276,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2996,(R Z7247 u64 64),Z2996,Z2996⟩⟩,⟨⟨Z927,Z4510,Z927,Z927⟩,⟨Z1759,(R Z5654 u96 96),Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R Z6576 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3182 u64 64),Z7522,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1127,Z4670,Z1127,Z1127⟩,⟨Z1940,(R Z5749 u96 96),Z1940,Z1940⟩,⟨Z2742,Z6857,Z2742,Z2742⟩,⟨Z3417,(R Z7640 u24 24),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7662 u24 24),(R u65 Z21 65)⟩,⟨Z1175,(R Z4706 u112 112),Z1175,Z1175⟩,⟨Z1969,Z5798,Z1969,Z1969⟩,⟨Z2776,(R Z7008 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R Z7775 u64 64),(R u65 Z227 65)⟩,⟨Z1365,Z5497,Z1365,Z1365⟩,⟨Z2180,Z6036,Z2180,Z2180⟩,⟨Z2891,(R Z7133 u7 7),Z2891,Z2891⟩⟩,⟨⟨(R u76 Z548 76),Z4370,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5588,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6412,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3033,(R Z7325 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4543 u60 60) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1821,(R Z5690 u60 60),Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6664,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3258,(R Z7568 u24 24),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R (R Z7684 u24 24) u64 64),(R u1 Z39 1)⟩,⟨Z1197,Z5419,Z1197,Z1197⟩,⟨(R u39 Z2033 39),(R Z5814 u60 60),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u39 Z2801 39),(R (R Z7056 u7 7) u24 24),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z296 u72 72),Z3813,(R (R Z7822 u64 64) u108 108),(R Z296 u72 72)⟩,⟨Z1409,(R Z5518 u60 60),Z1409,Z1409⟩,⟨(R Z2210 u47 47),(R Z6132 u7 7),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2956,(R (R Z7162 u7 7) u64 64),Z2956,Z2956⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4436,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5613,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2496 49),(R Z6476 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3079,(R Z7341 u24 24),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4578 u60 60),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1837,(R Z5713 u96 96),Z1837,Z1837⟩,⟨(R (R Z2652 u20 20) u60 60),Z6766,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3318,Z7593,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3637,Z7720,Z87⟩,⟨(R u93 Z1293 93),(R Z5440 u60 60),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5856 u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R Z2838 u103 103),(R Z7089 u7 7),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z3857,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1454 84),(R Z5538 u96 96),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2244,Z6224,Z2244,Z2244⟩,⟨Z2984,(R Z7227 u24 24),Z2984,Z2984⟩⟩,⟨⟨Z883,Z4487,Z883,Z883⟩,⟨Z1723,(R Z5638 u112 112),Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6536,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3105,(R Z7396 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z1091,Z4615,Z1091,Z1091⟩,⟨Z1871,(R Z5737 u96 96),Z1871,Z1871⟩,⟨(R u84 Z2673 84),Z6840,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3357,Z7610,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,Z7742,(R u65 Z129 65)⟩,⟨Z1341,(R Z5462 u96 96),Z1341,Z1341⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨Z2873,(R (R (R Z7111 u7 7) u24 24) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z501 76),Z3885,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),Z5571,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R Z6292 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3011,Z7257,Z3011,Z3011⟩⟩,⟨⟨(R Z957 u20 20),(R Z4518 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1763,(R Z5659 u96 96),Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z6592,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3200,Z7531,Z3200,Z3200⟩⟩,⟨⟨Z1135,Z4680,Z1135,Z1135⟩,⟨Z1946,Z5757,Z1946,Z1946⟩,⟨Z2750,(R Z6865 u108 108),Z2750,Z2750⟩,⟨Z3430,(R Z7644 u24 24),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R (R Z7666 u24 24) u64 64),(R u65 Z25 65)⟩,⟨Z1180,Z4714,Z1180,Z1180⟩,⟨Z1974,(R Z5802 u112 112),Z1974,Z1974⟩,⟨Z2780,(R Z7026 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z247,Z3764,(R (R Z7781 u64 64) u108 108),Z247⟩,⟨Z1376,(R Z5501 u112 112),Z1376,Z1376⟩,⟨(R Z2185 u108 108),Z6060,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2901 49),(R Z7139 u7 7),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4404 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5595 u60 60),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2420 109),Z6428,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3038,Z7329,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4547 u96 96),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1825,Z5697,Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6680,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3263,(R Z7572 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7689,(R u1 Z44 1)⟩,⟨(R u84 Z1228 84),(R Z5426 u112 112),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z2038 39),Z5841,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2809,(R Z7062 u7 7),Z2809,Z2809⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3827,(R (R Z7832 u64 64) u108 108),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1413,Z5522,Z1413,Z1413⟩,⟨Z2231,(R (R Z6168 u7 7) u64 64),Z2231,Z2231⟩,⟨Z2966,(R (R Z7169 u7 7) u64 64),Z2966,Z2966⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4452 u112 112),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5618,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3085,(R Z7361 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u84 Z1040 84),Z4584,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1847,(R Z5718 u96 96),Z1847,Z1847⟩,⟨Z2660,Z6797,Z2660,Z2660⟩,⟨Z3324,(R Z7598 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7729 u64 64),(R u1 Z92 1)⟩,⟨Z1309,Z5447,Z1309,Z1309⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5861 u60 60),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2843,(R Z7098 u7 7),Z2843,Z2843⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3873,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1470 29),Z5545,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2264 u12 12),Z6244,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2988,(R Z7232 u24 24),Z2988,Z2988⟩⟩,⟨⟨(R Z907 u20 20),(R Z4496 u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1737,(R (R Z5644 u60 60) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2523 49),(R Z6544 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7500 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4655 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5741 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6848,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3392,Z7625,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3725,(R Z7748 u108 108),(R u8 Z148 8)⟩,⟨Z1348,Z5471,Z1348,Z1348⟩,⟨Z2149,Z5988,Z2149,Z2149⟩,⟨Z2877,(R (R (R Z7117 u7 7) u24 24) u64 64),Z2877,Z2877⟩⟩,⟨⟨Z505,Z4320,Z505,Z505⟩,⟨Z1500,Z5576,Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6364,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,(R Z7273 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z967 84),(R Z4527 u96 96),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,Z5666,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6608,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3208,(R Z7539 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z1142,Z4688,Z1142,Z1142⟩,⟨Z1951,(R Z5776 u60 60),Z1951,Z1951⟩,⟨Z2757,Z6876,Z2757,Z2757⟩,⟨Z3464,(R Z7648 u24 24),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7654 u24 24),(R u1 Z8 1)⟩,⟨Z1148,(R (R Z4698 u60 60) u112 112),Z1148,Z1148⟩,⟨Z1961,(R Z5781 u112 112),Z1961,Z1961⟩,⟨Z2769,(R Z6970 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3733,(R Z7758 u64 64),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1354,Z5490,Z1354,Z1354⟩,⟨Z2156,(R Z6004 u108 108),Z2156,Z2156⟩,⟨Z2882,(R Z7122 u7 7),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z530 15),Z4342,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 Z1507 29),(R Z5581 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z6384,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3024 u60 60),(R Z7308 u24 24),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z979,(R (R Z4535 u96 96) u112 112),Z979,Z979⟩,⟨(R Z1813 u103 103),Z5673,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),(R Z6636 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3237 u47 47),Z7544,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,(R (R Z7671 u24 24) u108 108),(R u65 Z30 65)⟩,⟨Z1186,(R Z4724 u60 60),Z1186,Z1186⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5807 u112 112),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2785,(R (R Z7041 u7 7) u24 24),Z2785,Z2785⟩⟩,⟨⟨(R Z272 u14 14),Z3773,(R Z7797 u108 108),(R Z272 u14 14)⟩,⟨Z1396,(R Z5507 u60 60),Z1396,Z1396⟩,⟨Z2197,Z6096,Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R (R Z7145 u7 7) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4422,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5603 u96 96) u112 112),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6448 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3045,(R Z7334 u24 24),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1029 84),Z4556,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1830,Z5703,Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R Z6708 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R Z3311 u112 112),Z7580,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R Z7698 u108 108),(R u65 Z65 65)⟩,⟨Z1254,(R Z5432 u96 96),Z1254,Z1254⟩,⟨(R u8 Z2045 8),Z5849,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2822,(R Z7082 u7 7),Z2822,Z2822⟩⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24),Z3847,(R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24),(R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24)⟩,⟨(R u84 Z1441 84),(R Z5529 u60 60),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2236 u108 108),Z6192,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2973,Z7206,Z2973,Z2973⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4466,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5623,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6512,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3096,Z7366,Z3096,Z3096⟩⟩,⟨⟨(R u29 Z1056 29),Z4600,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1857,(R Z5723 u96 96),Z1857,Z1857⟩,⟨Z2666,(R Z6818 u24 24),Z2666,Z2666⟩,⟨Z3335,Z7603,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,Z7735,(R u65 Z116 65)⟩,⟨Z1323,(R Z5454 u96 96),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R (R Z5867 u60 60) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7103 u7 7),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z3878,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 Z1484 93),(R Z5556 u60 60),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2300 45),Z6264,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2993,(R (R Z7237 u24 24) u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z923 84),(R Z4504 u60 60),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1753,Z5649,Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R Z6567 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3179 u64 64),(R Z7507 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4664 u60 60),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1931,(R (R Z5746 u96 96) u112 112),Z1931,Z1931⟩,⟨(R u113 Z2720 113),Z6854,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3410,(R (R Z7636 u24 24) u108 108),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R (R Z7659 u24 24) u64 64),(R u1 Z18 1)⟩,⟨(R (R Z1171 u7 7) u24 24),(R Z4703 u112 112),(R (R Z1171 u7 7) u24 24),(R (R Z1171 u7 7) u24 24)⟩,⟨Z1966,(R Z5786 u60 60),Z1966,Z1966⟩,⟨Z2773,Z6989,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z200 1),Z3741,(R Z7769 u108 108),(R u1 Z200 1)⟩,⟨Z1359,(R Z5494 u112 112),Z1359,Z1359⟩,⟨Z2170,Z6020,Z2170,Z2170⟩,⟨Z2886,(R Z7129 u7 7),Z2886,Z2886⟩⟩,⟨⟨(R u76 Z542 76),Z4362,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1533 93),(R Z5585 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),(R Z6400 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3030,Z7322,Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4540 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,Z5678,Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3246,Z7559,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7680 u24 24),(R u1 Z36 1)⟩,⟨Z1193,Z4730,Z1193,Z1193⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),(R Z5811 u60 60),(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,⟨(R u39 Z2795 39),(R Z7047 u7 7),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u78 Z290 78),Z3797,(R Z7807 u64 64),(R u78 Z290 78)⟩,⟨Z1406,Z5514,Z1406,Z1406⟩,⟨Z2204,(R Z6120 u7 7),Z2204,Z2204⟩,⟨Z2946,(R Z7150 u7 7),Z2946,Z2946⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4430,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1592 93),(R Z5607 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),(R Z6464 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3049,(R Z7338 u24 24),Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1033 84),Z4574,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1834,(R Z5708 u96 96),Z1834,Z1834⟩,⟨(R Z2649 u60 60),(R Z6740 u7 7),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7590 u108 108),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R Z7712 u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),Z5437,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2049 8),(R Z5853 u112 112),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2835,(R Z7086 u7 7),Z2835,Z2835⟩⟩,⟨⟨(R Z429 u13 13),Z3852,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u84 Z1448 84),(R Z5535 u96 96),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2240 u108 108),(R Z6208 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2979,Z7218,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4476,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5635 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6528,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3102 u108 108),(R Z7376 u64 64),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u93 Z1077 93),Z4606,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1868 u108 108),(R Z5734 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2670 84),Z6836,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3351,Z7607,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,Z7739,(R u65 Z126 65)⟩,⟨Z1330,(R (R Z5459 u96 96) u112 112),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z5956,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,(R (R Z7108 u7 7) u24 24),Z2868,Z2868⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z3882,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 Z1489 93),Z5568,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6280,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z7248,Z2997,Z2997⟩⟩,⟨⟨Z934,Z4512,Z934,Z934⟩,⟨Z1760,(R Z5656 u96 96),Z1760,Z1760⟩,⟨(R u113 Z2549 113),Z6580,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3183,Z7523,Z3183,Z3183⟩⟩,⟨⟨Z1132,Z4672,Z1132,Z1132⟩,⟨Z1942,(R (R Z5750 u60 60) u96 96),Z1942,Z1942⟩,⟨Z2743,(R Z6862 u64 64),Z2743,Z2743⟩,⟨Z3418,(R Z7641 u24 24),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R Z7663 u24 24),(R u65 Z22 65)⟩,⟨Z1177,(R Z4707 u112 112),Z1177,Z1177⟩,⟨Z1971,(R Z5799 u60 60),Z1971,Z1971⟩,⟨Z2777,(R Z7009 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7776 u108 108),(R u65 Z232 65)⟩,⟨Z1368,Z5498,Z1368,Z1368⟩,⟨Z2182,Z6040,Z2182,Z2182⟩,⟨Z2892,(R Z7135 u7 7),Z2892,Z2892⟩⟩,⟨⟨Z554,(R Z4378 u96 96),Z554,Z554⟩,⟨Z1553,Z5589,Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6416,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3034,Z7326,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4544 u60 60) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1822,Z5691,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6668,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3259,(R Z7569 u24 24),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3586,(R (R Z7686 u24 24) u64 64),(R u1 Z41 1)⟩,⟨Z1198,(R Z5420 u96 96),Z1198,Z1198⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z5815 u60 60),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2802,(R Z7058 u7 7),Z2802,Z2802⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3818,(R Z7825 u108 108),(R (R Z347 u72 72) u79 79)⟩,⟨Z1410,Z5519,Z1410,Z1410⟩,⟨(R Z2212 u47 47),(R Z6136 u7 7),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2963,(R Z7165 u7 7),Z2963,Z2963⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4442,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5614 u60 60),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2497 49),(R Z6480 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3080,(R (R Z7342 u24 24) u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4579 u60 60),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1838,(R (R Z5714 u60 60) u96 96),Z1838,Z1838⟩,⟨(R (R Z2653 u20 20) u60 60),Z6770,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3319,Z7595,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7722 u64 64),Z88⟩,⟨(R u93 Z1299 93),Z5441,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5857 u60 60),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2839 u103 103),(R (R Z7094 u7 7) u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1455 76),(R (R Z5539 u60 60) u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2247,Z6228,Z2247,Z2247⟩,⟨Z2985,(R Z7229 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R Z904 u20 20),Z4488,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1734,Z5639,Z1734,Z1734⟩,⟨(R u113 Z2519 113),Z6539,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7490,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1095,Z4619,Z1095,Z1095⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5738 u96 96) u112 112),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u84 Z2674 84),(R Z6841 u108 108),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3359,(R Z7611 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,Z7743,(R u65 Z130 65)⟩,⟨Z1342,(R Z5463 u96 96),Z1342,Z1342⟩,⟨Z2138,Z5976,Z2138,Z2138⟩,⟨Z2874,(R (R Z7112 u7 7) u24 24),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z502 78),(R Z3930 u96 96),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1495 93),Z5573,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6352,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3012,(R Z7258 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R Z958 u20 20),(R Z4519 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1765,(R (R Z5660 u60 60) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3205,(R Z7532 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z1137,(R Z4683 u60 60),Z1137,Z1137⟩,⟨Z1947,(R Z5758 u60 60),Z1947,Z1947⟩,⟨Z2751,(R Z6866 u108 108),Z2751,Z2751⟩,⟨Z3460,(R (R Z7645 u24 24) u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R (R Z7667 u24 24) u108 108),(R u65 Z26 65)⟩,⟨Z1181,Z4715,Z1181,Z1181⟩,⟨Z1975,Z5803,Z1975,Z1975⟩,⟨Z2781,Z7029,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z250 8),Z3765,(R Z7786 u64 64),(R u8 Z250 8)⟩,⟨Z1380,(R Z5502 u112 112),Z1380,Z1380⟩,⟨(R Z2186 u108 108),Z6068,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2916,(R Z7140 u7 7),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z594 76),Z4406,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1557 29),(R Z5598 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6432,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3041,Z7330,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4548 u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1826,(R Z5698 u112 112),Z1826,Z1826⟩,⟨(R u113 Z2612 113),(R Z6688 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3291,(R Z7574 u24 24),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z7690 u108 108),(R u1 Z45 1)⟩,⟨Z1231,Z5427,Z1231,Z1231⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z5844 u60 60) u112 112),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2815,(R Z7063 u7 7),Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3829,Z7835,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1414,Z5525,Z1414,Z1414⟩,⟨Z2232,Z6172,Z2232,Z2232⟩,⟨(R Z2968 u60 60),(R (R Z7171 u7 7) u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4456,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5619,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6496,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3087,Z7362,Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1041 84),Z4586,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1848,(R Z5719 u96 96),Z1848,Z1848⟩,⟨(R u84 Z2661 84),Z6798,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3325,Z7599,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,Z7730,(R u1 Z102 1)⟩,⟨Z1310,(R Z5449 u112 112),Z1310,Z1310⟩,⟨Z2083,(R (R Z5863 u60 60) u112 112),Z2083,Z2083⟩,⟨Z2846,(R Z7099 u7 7),Z2846,Z2846⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3874,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1474 29),(R Z5548 u60 60),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6248 u24 24),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2989,(R Z7233 u24 24),Z2989,Z2989⟩⟩,⟨⟨Z908,Z4498,Z908,Z908⟩,⟨Z1749,(R Z5645 u112 112),Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7501 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4656 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5742 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2687 49),(R Z6849 u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3393,(R Z7631 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3726,(R Z7749 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z1349,Z5475,Z1349,Z1349⟩,⟨Z2150,Z5992,Z2150,Z2150⟩,⟨Z2878,(R Z7118 u7 7),Z2878,Z2878⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨(R u29 Z1501 29),(R Z5577 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6368,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3020 u60 60),(R (R Z7277 u64 64) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u84 Z968 84),(R Z4528 u96 96),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1799,(R Z5667 u112 112),Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z6612,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3209,Z7540,Z3209,Z3209⟩⟩,⟨⟨Z1143,Z4692,Z1143,Z1143⟩,⟨Z1954,Z5777,Z1954,Z1954⟩,⟨Z2762,(R Z6882 u64 64),Z2762,Z2762⟩,⟨Z3465,(R Z7650 u24 24),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7655 u24 24),(R u1 Z9 1)⟩,⟨Z1161,(R (R Z4699 u60 60) u112 112),Z1161,Z1161⟩,⟨Z1962,(R Z5782 u112 112),Z1962,Z1962⟩,⟨Z2770,(R Z6971 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z182 76),Z3735,Z7761,(R u76 Z182 76)⟩,⟨Z1355,(R Z5491 u60 60),Z1355,Z1355⟩,⟨Z2157,Z6008,Z2157,Z2157⟩,⟨Z2883,(R Z7124 u7 7),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z531 15),(R Z4350 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1509 29),Z5582,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z6388,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,Z7311,Z3026,Z3026⟩⟩,⟨⟨Z980,(R (R Z4536 u96 96) u112 112),Z980,Z980⟩,⟨(R Z1814 u103 103),(R Z5675 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6640 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3242,(R Z7545 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u65 Z32 65)⟩,⟨Z1187,(R Z4726 u60 60),Z1187,Z1187⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R Z5808 u60 60) u112 112),(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨Z2786,(R Z7043 u7 7),Z2786,Z2786⟩⟩,⟨⟨(R u78 Z281 78),Z3774,(R Z7798 u108 108),(R u78 Z281 78)⟩,⟨Z1401,Z5508,Z1401,Z1401⟩,⟨Z2198,(R Z6104 u7 7),Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R Z7146 u7 7),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4426 u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1568 29),(R Z5604 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6452 u24 24),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3046,(R Z7335 u24 24),Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1030 84),Z4564,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1831,Z5704,Z1831,Z1831⟩,⟨(R u113 Z2617 113),(R Z6712 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3312 u96 96),(R Z7587 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7704 u64 64),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),Z5433,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2046 8),(R Z5850 u60 60),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2828,(R (R Z7083 u7 7) u24 24),Z2828,Z2828⟩⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24),Z3848,(R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24),(R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24)⟩,⟨(R u76 Z1442 76),Z5530,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2237 u108 108),Z6196,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2975,Z7207,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4470 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5632,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6516,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3099 u108 108),Z7368,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4603 u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,(R Z5724 u96 96),Z1860,Z1860⟩,⟨(R u84 Z2667 84),(R (R Z6828 u24 24) u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3337,(R Z7604 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,Z7736,(R u65 Z117 65)⟩,⟨Z1327,(R Z5455 u96 96),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R Z5868 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7105 u7 7),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),Z3879,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1485 93),Z5557,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),(R Z6268 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2994,Z7240,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z924 84),Z4506,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1755,(R Z5650 u60 60),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6568 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3180 u64 64),(R (R Z7511 u24 24) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1124,Z4667,Z1124,Z1124⟩,⟨Z1936,(R (R Z5747 u60 60) u96 96),Z1936,Z1936⟩,⟨Z2731,(R Z6855 u64 64),Z2731,Z2731⟩,⟨Z3412,(R Z7637 u24 24),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R (R Z7660 u24 24) u108 108),(R u65 Z19 65)⟩,⟨(R (R Z1172 u7 7) u24 24),(R Z4704 u112 112),(R (R Z1172 u7 7) u24 24),(R (R Z1172 u7 7) u24 24)⟩,⟨Z1967,(R Z5787 u60 60),Z1967,Z1967⟩,⟨Z2774,(R Z6991 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7770,(R u65 Z221 65)⟩,⟨Z1360,Z5495,Z1360,Z1360⟩,⟨Z2171,Z6024,Z2171,Z2171⟩,⟨Z2888,(R (R Z7130 u7 7) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z546 76),Z4363,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5586,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2360 109),(R Z6404 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3031,Z7323,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4541 u60 60) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1819,(R Z5688 u112 112),Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z6656,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3254,(R Z7565 u64 64),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R (R Z7681 u24 24) u64 64),(R u1 Z37 1)⟩,⟨Z1195,Z4731,Z1195,Z1195⟩,⟨Z2030,Z5812,Z2030,Z2030⟩,⟨Z2796,(R Z7054 u7 7),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z291 78),Z3799,Z7810,(R u78 Z291 78)⟩,⟨Z1407,(R Z5516 u112 112),Z1407,Z1407⟩,⟨Z2205,(R (R Z6124 u7 7) u24 24),Z2205,Z2205⟩,⟨Z2952,(R (R Z7151 u7 7) u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4432,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1594 93),Z5611,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),(R (R Z6468 u24 24) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3050,(R Z7339 u24 24),Z3050,Z3050⟩⟩,⟨⟨(R u84 Z1034 84),Z4575,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1835,(R Z5710 u96 96),Z1835,Z1835⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6747 u7 7) u64 64),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7591,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7715 u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),(R Z5438 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2050 8),(R (R Z5854 u60 60) u112 112),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2836 u103 103),(R Z7087 u7 7),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1449 76),(R Z5536 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2241,Z6212,Z2241,Z2241⟩,⟨Z2982,Z7219,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4479,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6532 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3103 u108 108),(R (R Z7382 u64 64) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u93 Z1082 93),Z4607,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u108 108),(R (R Z5735 u60 60) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2671,(R Z6838 u64 64),Z2671,Z2671⟩,⟨Z3352,Z7608,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R Z7740 u64 64),(R u65 Z127 65)⟩,⟨Z1332,(R Z5460 u96 96),Z1332,Z1332⟩,⟨(R u109 Z2128 109),(R Z5960 u7 7),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2869,(R (R Z7109 u7 7) u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z3883,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u93 Z1490 93),(R Z5569 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6284,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2998,(R Z7250 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z936,(R Z4514 u96 96),Z936,Z936⟩,⟨Z1761,(R Z5657 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z6584,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3195,(R Z7524 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z1133,(R Z4674 u112 112),Z1133,Z1133⟩,⟨Z1943,(R (R Z5751 u60 60) u96 96),Z1943,Z1943⟩,⟨Z2748,(R Z6863 u108 108),Z2748,Z2748⟩,⟨Z3422,(R (R Z7642 u24 24) u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7664 u24 24),(R u65 Z23 65)⟩,⟨Z1178,(R Z4708 u112 112),Z1178,Z1178⟩,⟨Z1972,Z5800,Z1972,Z1972⟩,⟨Z2778,(R Z7017 u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z7779 u108 108),(R u65 Z233 65)⟩,⟨Z1369,(R Z5499 u112 112),Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6052,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2893,(R Z7137 u7 7),Z2893,Z2893⟩⟩,⟨⟨(R Z564 u79 79),Z4386,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1554 29),Z5592,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6420,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3035,Z7327,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4545 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1823,Z5694,Z1823,Z1823⟩,⟨(R u113 Z2603 113),(R Z6672 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3260,(R Z7570 u24 24),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R (R Z7687 u24 24) u64 64),(R u1 Z42 1)⟩,⟨Z1199,Z5424,Z1199,Z1199⟩,⟨(R u39 Z2036 39),Z5816,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u39 Z2803 39),(R Z7059 u7 7),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3823,(R (R Z7826 u64 64) u108 108),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1411,Z5520,Z1411,Z1411⟩,⟨Z2229,(R Z6148 u7 7),Z2229,Z2229⟩,⟨Z2964,(R (R Z7166 u7 7) u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4450 u112 112),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5615,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),(R Z6484 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3082,(R Z7352 u64 64),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4580 u60 60),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1840,(R Z5715 u96 96),Z1840,Z1840⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6778 u64 64),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3320,(R Z7596 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,Z7725,(R u1 Z90 1)⟩,⟨Z1304,(R Z5443 u96 96),Z1304,Z1304⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5858,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2840,(R (R Z7095 u7 7) u24 24),Z2840,Z2840⟩⟩,⟨⟨(R Z455 u77 77),Z3866,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5540 u96 96),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨Z2253,(R Z6232 u64 64),Z2253,Z2253⟩,⟨Z2986,(R Z7230 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R Z905 u20 20),Z4492,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1735,Z5641,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6540,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7492,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1101,Z4652,Z1101,Z1101⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5739 u96 96),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2675,Z6842,Z2675,Z2675⟩,⟨Z3375,(R Z7612 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z7745,Z139⟩,⟨Z1343,(R Z5468 u112 112),Z1343,Z1343⟩,⟨Z2144,Z5980,Z2144,Z2144⟩,⟨Z2875,(R (R Z7115 u7 7) u24 24),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z503 78),Z3950,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1497 93),(R Z5574 u60 60),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R Z6356 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3016,(R Z7264 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R Z959 u20 20),(R Z4520 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z1770 39),(R Z5661 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),(R Z6600 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3206,Z7533,Z3206,Z3206⟩⟩,⟨⟨Z1139,(R Z4684 u60 60),Z1139,Z1139⟩,⟨Z1948,Z5768,Z1948,Z1948⟩,⟨Z2752,(R Z6867 u108 108),Z2752,Z2752⟩,⟨Z3462,(R Z7646 u24 24),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R (R Z7668 u24 24) u108 108),(R u65 Z27 65)⟩,⟨Z1182,Z4719,Z1182,Z1182⟩,⟨Z1976,(R Z5804 u60 60),Z1976,Z1976⟩,⟨Z2782,(R Z7030 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u8 Z251 8),Z3767,Z7789,(R u8 Z251 8)⟩,⟨Z1383,(R Z5503 u60 60),Z1383,Z1383⟩,⟨Z2187,Z6080,Z2187,Z2187⟩,⟨(R u113 Z2921 113),(R Z7141 u7 7),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4410 u60 60),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1564 29),(R Z5599 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2446,Z6436,Z2446,Z2446⟩,⟨Z3042,(R Z7331 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4550 u96 96),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1827,(R (R Z5699 u60 60) u112 112),Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z6696,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3292,(R Z7576 u24 24),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z7694,(R u65 Z62 65)⟩,⟨(R u84 Z1234 84),(R Z5428 u60 60),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z5846 u112 112),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2817,(R Z7064 u7 7),Z2817,Z2817⟩⟩,⟨⟨(R u8 Z366 8),Z3830,(R Z7841 u64 64),(R u8 Z366 8)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5526,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2233,Z6180,Z2233,Z2233⟩,⟨(R Z2969 u60 60),(R (R Z7172 u7 7) u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R Z4458 u60 60),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨Z1659,(R Z5620 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z6500,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3089,(R Z7363 u108 108),Z3089,Z3089⟩⟩,⟨⟨Z1042,Z4588,Z1042,Z1042⟩,⟨Z1850,(R (R Z5720 u96 96) u112 112),Z1850,Z1850⟩,⟨Z2662,(R Z6805 u64 64),Z2662,Z2662⟩,⟨Z3326,Z7600,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R Z7731 u64 64),(R u1 Z103 1)⟩,⟨Z1316,(R Z5451 u60 60),Z1316,Z1316⟩,⟨(R u45 Z2084 45),(R Z5864 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,(R (R Z7100 u7 7) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3875,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1476 29),Z5552,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6252,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2990,(R Z7234 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u84 Z920 84),Z4499,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1750,(R Z5646 u112 112),Z1750,Z1750⟩,⟨(R u49 Z2525 49),Z6552,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7503 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1118 u24 24),Z4660,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1917 109),(R (R Z5743 u96 96) u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),Z6850,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3395,(R Z7633 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3729,(R Z7751 u108 108),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1350,(R Z5476 u112 112),Z1350,Z1350⟩,⟨Z2151,Z5996,Z2151,Z2151⟩,⟨Z2879,(R Z7119 u7 7),Z2879,Z2879⟩⟩,⟨⟨(R u15 Z524 15),(R Z4326 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1502 29),(R (R Z5578 u60 60) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6372,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3021 u60 60),Z7285,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4532 u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1800,(R Z5669 u60 60),Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z6620,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3211,Z7541,Z3211,Z3211⟩⟩,⟨⟨Z1144,(R Z4694 u112 112),Z1144,Z1144⟩,⟨Z1956,Z5778,Z1956,Z1956⟩,⟨Z2763,(R (R Z6889 u7 7) u24 24),Z2763,Z2763⟩,⟨Z3467,(R (R Z7651 u24 24) u64 64),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33488 ok33488)
