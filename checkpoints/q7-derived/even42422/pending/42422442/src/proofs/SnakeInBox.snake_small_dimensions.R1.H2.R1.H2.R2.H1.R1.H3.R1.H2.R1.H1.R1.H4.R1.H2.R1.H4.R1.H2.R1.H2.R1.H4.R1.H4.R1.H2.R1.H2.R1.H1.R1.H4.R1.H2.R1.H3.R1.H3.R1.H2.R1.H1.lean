import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s30449 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162467) (lf 7231952435987167510576) (lf 155653)) (node (lf 8633859947400709554314) (lf 918834389742878774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 1008923972597448790) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1044917583901540360) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246859) (lf 774708756574732316) (lf 8781713137456840015942) (lf 10537246859)) (node (lf 1466419) (lf 7527172387765978988572) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1130534357884059662) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 1062977062656868360) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230218758660702340) (lf 1144013272338382900) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937331252) (lf 7822284272944942678060) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778333) (lf 792724804284579878) (lf 778333) (lf 778333)) (node (lf 1040481) (lf 6789194535126662774806) (lf 1040481) (lf 1040481))) (node (node (lf 8191210140077751713934) (lf 117658683932758) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 954862085371232308) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 138001863344196) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408183) (lf 8560081973902582349860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3252619) (lf 8781541988576371720240) (lf 1335443)) (node (lf 103915728511117) (lf 109961364340808) (lf 103915728511117) (lf 103915728511117)) (node (lf 127557309112516) (lf 138000520839176) (lf 127557309112516) (lf 127557309112516)) (node (lf 8389500973) (lf 1062939679260966920) (lf 8389500973) (lf 8389500973))) (node (node (lf 10671480971) (lf 819741998096760862) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 7895981169550786134046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1130533258775068692) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 882782498684698636) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782161559) (lf 900825483422752832) (lf 118209782161559) (lf 118209782161559)) (node (lf 1007659) (lf 954857687324721196) (lf 1007659) (lf 1007659)) (node (lf 1826971) (lf 1130533259983028262) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 8560181045397803286550) (lf 3449251) (lf 3449251))) (node (node (lf 3020201989) (lf 783712107270357020) (lf 3020201989) (lf 3020201989)) (node (lf 106115624304824) (lf 9371846809433940754486) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1062958374113345606) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 891802892078989348) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 8707746009480191049784) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 6346391615862070296604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 138004682096648) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 96762929217544) (lf 8523735087) (lf 8523735087))) (node (node (lf 13960085644) (lf 864785690951942188) (lf 13960085644) (lf 13960085644)) (node (lf 9002857884217955877012) (lf 7527136360068471586846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1071941933532561430) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 8560226076996030562318) (lf 16577650871) (lf 16577650871))) (node (node (lf 12349284502) (lf 107215269625920) (lf 12349284502) (lf 12349284502)) (node (lf 2056347) (lf 7527136368864564609070) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 138000521166896) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 828759092217905184) (lf 3326231) (lf 3326231))) (node (node (lf 1035923583015338118) (lf 963857191877132318) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 918839885421969472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 127553751547992) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 8781713118765142343716) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 109961363914819) (lf 8707755023276515573828) (lf 11208417415)) (node (lf 1450033) (lf 7379481341585722294300) (lf 1450033) (lf 1450033)) (node (lf 7449747471) (lf 1107970729880502284) (lf 7449747471) (lf 7449747471)) (node (lf 909393) (lf 1044942872669356040) (lf 909393) (lf 909393))) (node (node (lf 117108257235091) (lf 1008901980485607470) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 9371954882630858309662) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 1130500274499485732) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 6789194534027151147028) (lf 2089211) (lf 2089211))) (node (node (lf 846763051944411276) (lf 1008918473160097859) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 9371900848231422787630) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 1130517868027969592) (lf 6376054815) (lf 6376054815)) (node (lf 3440941) (lf 127550328864800) (lf 3440941) (lf 3440941))) (node (node (lf 3825508361) (lf 900815593186852910) (lf 3825508361) (lf 3825508361)) (node (lf 127008023060679) (lf 9371900862525073948744) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1130538761970434152) (lf 7047274535) (lf 7047274535)) (node (lf 3539287) (lf 8707691956389057855526) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 8560118009296671146032) (lf 1106053)) (node (lf 59926403915789) (lf 100065759690806) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 85221546491912) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241481) (lf 114354578259976) (lf 15638241481) (lf 15638241481))) (node (node (lf 10537246853) (lf 918820090991370268) (lf 8781695128555888640080) (lf 10537246853)) (node (lf 16308936883) (lf 9371846795140289593372) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 738675560972320788) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056519836713138) (lf 1099008059235991560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327059) (lf 900819985864613942) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719513) (lf 9371810775139363586092) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007711) (lf 828753599156125734) (lf 1007711) (lf 1007711)) (node (lf 1024065) (lf 8707655918795945803798) (lf 1024065) (lf 1024065))) (node (node (lf 53330676293661) (lf 1144031966183538774) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325175) (lf 9371909858729212428340) (lf 17114325175) (lf 17114325175)) (node (lf 15101313232) (lf 1130533261996294212) (lf 15101313232) (lf 15101313232)) (node (lf 3277113) (lf 7231952429390097743908) (lf 3277113) (lf 3277113)))) (node (node (node (lf 872488965) (lf 3449251) (lf 1071953475720118320) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1008918476918358092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 138001863180296) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 882796790993436680) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745353871) (lf 918821190502998046) (lf 11745353871) (lf 11745353871)) (node (lf 134702322573461) (lf 7084333437505344225310) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 1107970730417373204) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798732086116386390102) (lf 9076861010750892507148) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118208171532423) (lf 954868685058244672) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 9371909854331165917228) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1107976778201088038) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 828752495148040224) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631049378) (lf 900805697582202908) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 9371909859828724056118) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1098987171132375110) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 936838888352776228) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 89620667891740) (lf 936849883469054008) (lf 1006706695)) (node (lf 105015240155303) (lf 711654511353249820) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 138005219033096) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 1098975073886666760) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10134659219) (lf 963864884028997667) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 864777998195752990) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 91269867290656) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896681) (lf 9003083042754686468110) (lf 16577896681) (lf 16577896681))) (node (node (lf 253979) (lf 918844280247222339) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 864786794288775214) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1062946279485440048) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 1062946276330831904) (lf 3473693) (lf 3473693))) (node (node (lf 3825524773) (lf 783720903363379244) (lf 3825524773) (lf 3825524773)) (node (lf 117111478853765) (lf 9371900858127027437632) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 138004547862616) (lf 15638241445) (lf 15638241445)) (node (lf 3490127) (lf 7305703377987562766374) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188989884648439812) (lf 116559172534356) (lf 1071964470836396100) (lf 1188989884648439812)) (node (lf 4362477615) (lf 9371729701549977747484) (lf 4362477615) (lf 4362477615)) (node (lf 12322920481182422974478) (lf 738675560569667598) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 7315726417) (lf 936857579513495560) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516339658901) (lf 1144009973803499566) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 7895990184446622285868) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1130512369127571492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852565098911132447113276) (lf 891794095985967124) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414155484147122316) (lf 1144026463994478659) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 1008901982364893230) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1130531062167699512) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 6494001601647080685604) (lf 3359023) (lf 3359023))) (node (node (lf 7046897713) (lf 95667713179694) (lf 7046897713) (lf 7046897713)) (node (lf 8486466154191170060422) (lf 1144024264971616328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1130537662727225452) (lf 7986798663) (lf 7986798663)) (node (lf 3293529) (lf 8781541983078813581350) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 7305793455477668479024) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 954868684320047168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 137998641561608) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 747687700647411720) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758603405) (lf 1008892084880957468) (lf 1071984262045827160) (lf 13758603405)) (node (lf 1482805) (lf 963856090486456348) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 882790749048438804) (lf 16309199059) (lf 16309199059)) (node (lf 13724936101522781798452) (lf 792710503452639244) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 87421443301523) (lf 1008906383028650038) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526453) (lf 9371846803936382615596) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 891803996086911014) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 7231952421693516349462) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 1144037461594194016) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1107993270875504708) (lf 942183) (lf 942183)) (node (lf 3473723) (lf 8707691955289546227748) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 9076843016143592292400) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 116558434107476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 138002668584968) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307833036972) (lf 1044926379994693640) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 11879440525) (lf 963877533244899358) (lf 11879440525) (lf 11879440525)) (node (lf 134702591025317) (lf 7379508364282998194206) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 828747553654112278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113039213249465437307715638) (lf 7674584203072756809742) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 7896026202252887867526) (lf 963875879145463872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 8264952088618760306734) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1130504673351368752) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 1044925280483049504) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 1008892088639291420) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 7527172407557188288576) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 138002668650576) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 9002947946860493013028) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543626759) (lf 94568939978796) (lf 1062950674377670712) (lf 1543626759)) (node (lf 131403384971407) (lf 7379472334386467536924) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 792718755963994124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 101160975794184) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 1008913530458210348) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 8265042151815214858270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 8255111200) (lf 65426781003799) (lf 65426781003799)) (node (lf 16510779624) (lf 6493992585651732906004) (lf 16510779624) (lf 16510779624))) (node (node (lf 1269899) (lf 1008916280780783688) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 900815591307804718) (lf 4094074909) (lf 4094074909)) (node (lf 1008927826794610844) (lf 1130534360165761072) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3408159) (lf 1062950674377408544) (lf 3408159) (lf 3408159))) (node (node (lf 3288653833) (lf 900814493675225132) (lf 3288653833) (lf 3288653833)) (node (lf 8412670172896167502018) (lf 1008911877969543232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 138005219033176) (lf 16443547845) (lf 16443547845)) (node (lf 3424597) (lf 8707655927592038826022) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13624254603) (lf 123156242301024) (lf 9076861041537218084932) (lf 13624254603)) (node (lf 401453) (lf 819740902410338332) (lf 401453) (lf 401453)) (node (lf 1712209) (lf 882790748645785614) (lf 1712209) (lf 1712209)) (node (lf 7315529777) (lf 1071965570347876360) (lf 7315529777) (lf 7315529777))) (node (node (lf 117110136316053) (lf 900818886352986164) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 7527082324569524437036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1044925283906158628) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555360443678942) (lf 9076861015148939018260) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 86440483642843358226989070) (lf 963886881576763476) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228309039) (lf 819754096549871668) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 1130534360702631992) (lf 14967038111) (lf 14967038111)) (node (lf 3506479) (lf 8560036937906308562980) (lf 3506479) (lf 3506479))) (node (node (lf 3154485291) (lf 918833290231250996) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 9371909871923351961676) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1130537662861443182) (lf 16577798375) (lf 16577798375)) (node (lf 3440987) (lf 1062940778773020710) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3228021) (lf 8781532981377116962864) (lf 1597575)) (node (lf 130303739125925) (lf 1144019868669952064) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 90170355646472) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 891802890870751240) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980775231620) (lf 1144000075715338268) (lf 9076861061328427384936) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 1144000075715805212) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 85222083985428) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 8707655913298387664908) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615985504407) (lf 100063880175670) (lf 100615985504407) (lf 100615985504407)) (node (lf 499755) (lf 918828890305691692) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 137999850078246) (lf 1810587) (lf 1810587)) (node (lf 3285391) (lf 8707691947592964833302) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 139646433460291) (lf 1400995) (lf 1400995)) (node (lf 96716463925156082222497824) (lf 7527172402059630149686) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990885) (lf 108859906261062) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 7674728330355460833316) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 7305793459875714990136) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 1144031963297857622) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 138004279394312) (lf 59928551661581) (lf 59928551661581)) (node (lf 909419) (lf 828759092217905160) (lf 909419) (lf 909419))) (node (node (lf 11812323468) (lf 107212987924510) (lf 11812323468) (lf 11812323468)) (node (lf 6936804533563976614036) (lf 8264961087021922041886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 1044920335768289302) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783959) (lf 6789194530728616263694) (lf 17114783959) (lf 17114783959))) (node (node (lf 101165338640532) (lf 1008911876090257472) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466523) (lf 7527091332868290822190) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1130512369932877872) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 828753594659684384) (lf 3178773) (lf 3178773))) (node (node (lf 100617059360903) (lf 810734804546256926) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 900825486912454720) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1130533262801600592) (lf 7852630117) (lf 7852630117)) (node (lf 3440973) (lf 1098968476817227812) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4765048839) (lf 100066498117686) (lf 9003074058645175894072) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 8264916049926136627228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 1130531059214909452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976881) (lf 1098979471933243400) (lf 7449976881) (lf 7449976881))) (node (node (lf 10182981059645083369476) (lf 864786790463569966) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407757334) (lf 7896161313535881281566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 129752774836256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510681272) (lf 6494001592850987663380) (lf 16510681272) (lf 16510681272))) (node (node (lf 85837127663781805736280084) (lf 954875276826345539) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 918829989817319470) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 882806692436803640) (lf 8523620447) (lf 8523620447)) (node (lf 3522847) (lf 1098986069003108384) (lf 3522847) (lf 3522847))) (node (node (lf 7046750217) (lf 94568201551916) (lf 7046750217) (lf 7046750217)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1130534363923857512) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 7231952430489609371686) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1155085) (lf 10201563203) (lf 1062958370959065158) (lf 1155085)) (node (lf 11879702701) (lf 7896071240443822080028) (lf 11879702701) (lf 11879702701)) (node (lf 663625) (lf 1044920335231418382) (lf 663625) (lf 663625)) (node (lf 663601) (lf 127550328864776) (lf 663601) (lf 663601))) (node (node (lf 117110136283269) (lf 1008905279020490804) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 8264961094718503436332) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346977364) (lf 1071946879522947108) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9408965512754617893054) (lf 7674584207470803320854) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 855771350710796430) (lf 116561319788628) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 8265042163909842763828) (lf 8523341871) (lf 8523341871)) (node (lf 53332287299617) (lf 891820488761327684) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 7231916400593078714404) (lf 3424565) (lf 3424565))) (node (node (lf 11611234443) (lf 98966248063028) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 9371909876321398472788) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 76967961526280) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 9003056034351061729318) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155659) (lf 3195235) (lf 7305739412282139934768) (lf 155659)) (node (lf 1417261) (lf 954863186761908278) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 9371954913417183887446) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 90162369658888) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 864780749122306076) (lf 9076861042636729712710) (lf 11610988683)) (node (lf 3691421747) (lf 7822320292945868685340) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1098963530759962638) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 1071984262045827080) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957683957892) (lf 1144013269854871604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 7896071249239915102252) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 792724802137096230) (lf 761939) (lf 761939)) (node (lf 1040449) (lf 7305703369191469744150) (lf 1040449) (lf 1040449))) (node (node (lf 35736342749213) (lf 117656066375747) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114341567) (lf 9371900851529957670964) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 1044942876092203076) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424567) (lf 8707655926492527198244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3277175) (lf 8560226095687728234544) (lf 1597587)) (node (lf 130304007577741) (lf 1144024266716463176) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 101165472088072) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1098968476816801800) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745222795) (lf 864777994370547742) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025196665124454420) (lf 8264916051025648255006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327135158293) (lf 1071941933398343700) (lf 64327135158293) (lf 64327135158293)) (node (lf 1103514964915290292) (lf 8707745985290935238668) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488019) (lf 900827140743299136) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 9371900847131911159852) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1071947981182058534) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 8781695096670051434518) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 810733705034629148) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304816) (lf 918834387863830582) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 1130533262130511942) (lf 1892547) (lf 1892547)) (node (lf 3260741) (lf 8560181053094384680996) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 9002893914660080746552) (lf 13221798021)) (node (lf 97318524510375) (lf 7084261378811794538524) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939107644646129676) (lf 134150821412872) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485231) (lf 1044931877552914440) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 900827139401121836) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 7822284265248361283614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 1098963531296833558) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310421687) (lf 9002947934765865107470) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12349284500) (lf 1144019866924613667) (lf 12349284500) (lf 12349284500)) (node (lf 9224227824150015983770) (lf 7822284274044454305838) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 1044931880975925296) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 882802288551657504) (lf 3375389) (lf 3375389))) (node (node (lf 1035927981061849222) (lf 1008893188150919198) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 9371864829330008408128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 138004279394392) (lf 15906709733) (lf 15906709733)) (node (lf 3408207) (lf 9003074047650059616292) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 109964250251336) (lf 8781541999571487998020) (lf 13355901063)) (node (lf 3288719405) (lf 7895990175650529263644) (lf 3288719405) (lf 3288719405)) (node (lf 7449665551) (lf 698139315632504846) (lf 7449665551) (lf 7449665551)) (node (lf 909361) (lf 1062957271447273480) (lf 909361) (lf 909361))) (node (node (lf 99516339626131) (lf 1008913530592428078) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 1144001175227432990) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 828752501791981604) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 8707655917696434176020) (lf 2056435) (lf 2056435))) (node (node (lf 990878240020267148) (lf 1008918479804039244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 8265105211006091182126) (lf 12685058205) (lf 12685058205)) (node (lf 1040479) (lf 101165472350264) (lf 1040479) (lf 1040479)) (node (lf 3457325) (lf 1062977062656868384) (lf 3457325) (lf 3457325))) (node (node (lf 7046897701) (lf 918829991696367662) (lf 7046897701) (lf 7046897701)) (node (lf 1035945575462789314) (lf 963880279742267464) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 1071986464089030764) (lf 7986864231) (lf 7986864231)) (node (lf 3178841) (lf 8781478932684030279718) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 8707691961886615994416) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 1144014371111813174) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852041) (lf 137998104625160) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108541542600) (lf 5905842184) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11610988677) (lf 954848888547205148) (lf 8781713142954398154832) (lf 11610988677)) (node (lf 12282388627) (lf 8265060165114212745244) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 747682760227078164) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1108015258624950280) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 954863182198366262) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 7527172396562072010796) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 1130504672680280102) (lf 680011) (lf 680011)) (node (lf 8389402689) (lf 8781442895090918227990) (lf 8389402689) (lf 8389402689))) (node (node (lf 1297089471455674396) (lf 123156242071648) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12819226783) (lf 1008905280899776564) (lf 12819226783) (lf 12819226783)) (node (lf 15101296848) (lf 1071964473856475204) (lf 15101296848) (lf 15101296848)) (node (lf 3359035) (lf 7674674287159932289060) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 8707908134668730171440) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 112160387596364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 108862053597192) (lf 15772246155) (lf 15772246155)) (node (lf 130307833233612) (lf 891803990382395400) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 96217938911371) (lf 954849988058832926) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 7895990176750040891422) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 738675561106538518) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386258998) (lf 1044913185855111182) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6715326495144419672198) (lf 954868679756505152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 1008900882853265452) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1130538757541249062) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 882795691481792544) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284114751620) (lf 918820096091717660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 1008906380411404342) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1130537660177088582) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 8560226089090658467876) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 85772108062748) (lf 8560226100085774745656) (lf 1543577607)) (node (lf 97318524477583) (lf 6641602571436743295004) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 698139315498287116) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 882806686598234120) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 963864884029186092) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 9371810767442782191646) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 137999849668640) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896633) (lf 882786895388737556) (lf 16577896633) (lf 16577896633))) (node (node (lf 1286299) (lf 954873077803057219) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 9371810776238875213870) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1062946277337956400) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 1071953475719790624) (lf 3490077) (lf 3490077))) (node (node (lf 2617548809) (lf 810742501127651372) (lf 2617548809) (lf 2617548809)) (node (lf 125908377247941) (lf 8265105220901695832128) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 130852286480472) (lf 16443613413) (lf 16443613413)) (node (lf 3539279) (lf 7674638259462424887334) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1006739467) (lf 116558433779779) (lf 8707908145663846449220) (lf 1006739467)) (node (lf 401455) (lf 7379508363183486566428) (lf 401455) (lf 401455)) (node (lf 12322920488879407054862) (lf 747682759824424974) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7315726385) (lf 108857557303304) (lf 7315726385) (lf 7315726385))) (node (node (lf 117108525703317) (lf 1144009971319988270) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 8264925065921484406828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 936838892849070116) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 8707754996888236507156) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1144026468625399884) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 9371954891426951331886) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 1062950677531951160) (lf 17114603743) (lf 17114603743)) (node (lf 3408175) (lf 6789149506826970382372) (lf 3408175) (lf 3408175))) (node (node (lf 7046832137) (lf 1144009973065302062) (lf 7046832137) (lf 7046832137)) (node (lf 1035945575395639430) (lf 8265096220299510841420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1108015261108060268) (lf 7986798631) (lf 7986798631)) (node (lf 3342681) (lf 8560226090190170095654) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 882802289893998640) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 963875883574804544) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147973) (lf 85222217662472) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 792723697592205320) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758734477) (lf 1008913529384468508) (lf 1071986461069115480) (lf 13758734477)) (node (lf 31339638579237) (lf 9371909845535072895004) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 891797948303196180) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781667380) (lf 7674584201973245181964) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 100615582834835) (lf 1008906378532118582) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 7822338316140471222316) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 1130512369261789222) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 7674674279463350894614) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 1144037459110920259) (lf 417827) (lf 417827)) (node (lf 4362543153) (lf 7527136373262611120182) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 1130517868967493702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 8781478931584518651940) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 8781713125362212110384) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1144030863786229844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 10402594824) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 1062940778772611080) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14026924173) (lf 1008893184392585246) (lf 14026924173) (lf 14026924173)) (node (lf 134702591025301) (lf 8264952079822667284510) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 882790749182656534) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 8707601871202370748430) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900678) (lf 963877535526600768) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564827) (lf 810743598760230958) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 882802294390292528) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 1062939679260966944) (lf 3195149) (lf 3195149))) (node (node (lf 3691372583) (lf 85772108529692) (lf 3691372583) (lf 3691372583)) (node (lf 1630403) (lf 7822320312737077985344) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1044949473161969744) (lf 7852597349) (lf 7852597349)) (node (lf 3342663) (lf 9076734923155465437220) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 95668451606574) (lf 1071957873766629432) (lf 4764852231)) (node (lf 131403384938639) (lf 7527046286976412385308) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 882790748511567884) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976937) (lf 1044936275599491080) (lf 7449976937) (lf 7449976937))) (node (node (lf 7748434236364146507923) (lf 94568939749420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 900806795214782494) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 127553751547936) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306679992) (lf 7674584206371291693076) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1286173) (lf 109959484866627) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 9371846805035894243374) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 1098975076504469552) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 107758045659168) (lf 3440927) (lf 3440927))) (node (node (lf 7046832167) (lf 918828892184739884) (lf 7046832167) (lf 7046832167)) (node (lf 7822338331541218279556) (lf 9371954901322555981888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1062977065811017832) (lf 16443547813) (lf 16443547813)) (node (lf 3473749) (lf 8781442903887011250214) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11476787339) (lf 123155503644739) (lf 936857580050448454) (lf 11476787339)) (node (lf 4362477613) (lf 7379562406379015110684) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 1130511268139532302) (lf 5436448841) (lf 5436448841)) (node (lf 860241) (lf 1098987168514752520) (lf 860241) (lf 860241))) (node (node (lf 99516339626117) (lf 918833285130903604) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7896017206044386557996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1062939682415673380) (lf 48934106603593) (lf 48934106603593)) (node (lf 1148555360443678910) (lf 792716001010778134) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 86441664369572614550798358) (lf 1008922871206674499) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 7379562419573154644020) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1130537659237564472) (lf 17114587295) (lf 17114587295)) (node (lf 3522863) (lf 8707610890496253411364) (lf 3522863) (lf 3522863))) (node (node (lf 3154468875) (lf 954862087250280500) (lf 3154468875) (lf 3154468875)) (node (lf 40136939708425) (lf 1008918475039309900) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1108016360619688046) (lf 15638257863) (lf 15638257863)) (node (lf 3473755) (lf 1071947978161979430) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 891809489148756016) (lf 1204363)) (node (lf 103915728511141) (lf 954873082366558280) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362699792580) (lf 91269867290632) (lf 114362699792580) (lf 114362699792580)) (node (lf 9224444023324234301610) (lf 936838887815544840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 774708756708950046) (lf 9076870070726705397868) (lf 1171471)) (node (lf 64324987297813) (lf 7084324430306089467934) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369477) (lf 1044920335634071572) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662517) (lf 7231952416195958210572) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171548823) (lf 1144014371850010678) (lf 118208171548823) (lf 118208171548823)) (node (lf 516147) (lf 9371864818334892130348) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1044926383417786406) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 8781478923887937257494) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 139651063988348) (lf 1466531) (lf 1466531)) (node (lf 106115557171377) (lf 7896107283534492270646) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 138001997561926) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 8707745998485074772004) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 7674728341350577111096) (lf 11074117765)) (node (lf 91277957943850287122169894) (lf 123155503874144) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 129752774836232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1040495) (lf 882802288551657480) (lf 1040495) (lf 1040495))) (node (node (lf 13959807116) (lf 1144001175226966046) (lf 13959807116) (lf 13959807116)) (node (lf 9002857885867424759972) (lf 819742001921966110) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 1130531059885998102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783927) (lf 8707691943194918322190) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268885140) (lf 1008913531800387648) (lf 10268885140) (lf 10268885140)) (node (lf 2056371) (lf 8264961095818015064110) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 936845489918836784) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 936839987327189024) (lf 3277077) (lf 3277077))) (node (node (lf 127005875364007) (lf 864778000074801182) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 9371846814931498893376) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1130534362313244752) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 8707908128071660404772) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134610055) (lf 100065759223862) (lf 9076861034940148318264) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 774704906136551452) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 1062934733606715404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909417) (lf 891820483057057800) (lf 909417) (lf 909417))) (node (node (lf 10182981059645553156100) (lf 900827139535339566) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93696104730988573316399126) (lf 954849990743326750) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215052822) (lf 138004682096672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16376463544) (lf 7231871355800711905300) (lf 16376463544) (lf 16376463544))) (node (node (lf 85837127663781805736280076) (lf 954875284275494988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559221) (lf 9371864819434403758126) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 891813891691561016) (lf 6510338079) (lf 6510338079)) (node (lf 3244321) (lf 108857557303328) (lf 3244321) (lf 3244321))) (node (node (lf 3825606693) (lf 1144008873553674284) (lf 3825606693) (lf 3825606693)) (node (lf 1630279) (lf 918844283468480584) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1099005862830047336) (lf 7449944167) (lf 7449944167)) (node (lf 3424599) (lf 7674674288259443916838) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42334217805837) (lf 13087473788) (lf 1071965570348023878) (lf 42334217805837)) (node (lf 12953460911) (lf 8265006121918684200988) (lf 12953460911) (lf 12953460911)) (node (lf 794705) (lf 1130531059349127182) (lf 794705) (lf 794705)) (node (lf 13577299093589848621104) (lf 129749620555784) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 6641530511650192507012) (lf 1008913530995081268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825655861) (lf 819749698503360556) (lf 3825655861) (lf 3825655861)) (node (lf 1549287205854937160) (lf 1098968479434702884) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1040509) (lf 8560027923010472411158) (lf 1040509) (lf 1040509))) (node (node (lf 999886538786652302) (lf 1144030862041055299) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 900818889842688052) (lf 8523341855) (lf 8523341855)) (node (lf 6510288929) (lf 1130512371275055172) (lf 6510288929) (lf 6510288929)) (node (lf 3473717) (lf 7305703376888051138596) (lf 3473717) (lf 3473717))) (node (node (lf 15772000427) (lf 1144013271600185396) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 1008922873085821012) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1062926485121237000) (lf 16040911015) (lf 16040911015)) (node (lf 3375457) (lf 8781713119864653971494) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548875) (lf 3260771) (lf 7674674293757002055728) (lf 548875)) (node (lf 26941055131661) (lf 963870386016665654) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 1144031961553010774) (lf 48933166948361) (lf 48933166948361)) (node (lf 860233) (lf 91262015504392) (lf 860233) (lf 860233))) (node (node (lf 13758472331) (lf 864776894858919964) (lf 1044949469739286608) (lf 13758472331)) (node (lf 12282405043) (lf 8265042150715703230492) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 1107970730014720014) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 1099005860212703240) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309060) (lf 864791194952532022) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107974297) (lf 8265006130714777223212) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 1130500274633703462) (lf 761931) (lf 761931)) (node (lf 8523620417) (lf 792716003695263766) (lf 8523620417) (lf 8523620417))) (node (node (lf 53328528793629) (lf 1144031961552699427) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819292335) (lf 8265105214304626065460) (lf 12819292335) (lf 12819292335)) (node (lf 15101313244) (lf 1130531062973005892) (lf 15101313244) (lf 15101313244)) (node (lf 3473719) (lf 9002803831672416895012) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3309943) (lf 1044931877553242160) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 954875281389813836) (lf 103915460010125) (lf 103915460010125)) (node (lf 630859) (lf 138001057775624) (lf 630859) (lf 630859)) (node (lf 68726792233005) (lf 792724797103849480) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480967) (lf 900806791725080606) (lf 10671480967) (lf 10671480967)) (node (lf 101716973740197) (lf 774706005648179230) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 1130534358286712852) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 8707908114877520871436) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 918839888039215168) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 8265105209906579554348) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 9076861016248450646038) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 819740904289386524) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624272048) (lf 954863184882860086) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 1071965573368102982) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 8707755005684329529380) (lf 3293509) (lf 3293509)))) (node (node (node (lf 882795696851353733) (lf 3473791) (lf 891813887195267128) (lf 882795696851353733)) (node (lf 97318524510351) (lf 7379409283991684235292) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 138005084798984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 1062946276330831880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 918828892922937388) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 7896071241543333707806) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1107970730551590934) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 8781713106670514438158) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269787) (lf 1144019869408149568) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 7896071250339426730030) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1044931878828441648) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 936845484885409824) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707295297670) (lf 86871620157470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 8265096213702441074752) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 129752774836312) (lf 16443580645) (lf 16443580645)) (node (lf 3440975) (lf 9076861023945032040484) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 112161126023244) (lf 1044942872669519940) (lf 13356032135)) (node (lf 35737416622125) (lf 8264925057125391384604) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879407054918) (lf 698140415144149006) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449747505) (lf 1071964470836232200) (lf 7449747505) (lf 7449747505))) (node (node (lf 117108525670547) (lf 95668451377198) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 7379481350381815316524) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 882795697320525860) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 9002803822876323872788) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873428) (lf 112161125793868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 963865986091106350) (lf 12684992669) (lf 12684992669)) (node (lf 778271) (lf 138001058037816) (lf 778271) (lf 778271)) (node (lf 3506477) (lf 1071984262045827104) (lf 3506477) (lf 3506477))) (node (node (lf 7046733833) (lf 963865987970154542) (lf 7046733833) (lf 7046733833)) (node (lf 963880284776317062) (lf 1008916276016054344) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 1130534364192292972) (lf 7449927751) (lf 7449927751)) (node (lf 3211609) (lf 9002839861568947552294) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 9002839867066505691184) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 900825488791502912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874249) (lf 85221680726024) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 127550328406024) (lf 1925227) (lf 1925227))) (node (node (lf 13758472325) (lf 963856087935901724) (lf 9076861048134287851600) (lf 13758472325)) (node (lf 16308953267) (lf 918820094212669468) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 792718756500865044) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 1099009158747635720) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777031044682629126) (lf 963870386754863158) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639129) (lf 8265042159511796252716) (lf 12416639129) (lf 12416639129)) (node (lf 1007691) (lf 882796796832153638) (lf 1007691) (lf 1007691)) (node (lf 794689) (lf 9002803823975835500566) (lf 794689) (lf 794689))) (node (node (lf 303139) (lf 123153624596547) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 9371954894725486215220) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1130534361507938372) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 828752497295687716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 8781695110963702595632) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 1144026465739718732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1053954476615417994) (lf 138001997414408) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307833233580) (lf 936839987327189000) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96217938911367) (lf 963857187447529502) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 8264925058224903012382) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 747682760361295894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13798700558169410289718) (lf 1071934784021987342) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7895918115861830975622) (lf 954870336271843392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056381) (lf 9371954890327439704108) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 828759098861748272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227913) (lf 936838887815544864) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682161262724) (lf 954848893110747164) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 614467) (lf 9371954895824997842998) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1107994370387132486) (lf 1990819) (lf 1990819)) (node (lf 3227975) (lf 8707800041680603316260) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 89620802109470) (lf 8707800052675719594040) (lf 2617319431)) (node (lf 131403519221927) (lf 6715389547731715719196) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 738675560435449868) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663150) (lf 891813885987192840) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 7822320294045380313118) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254295) (lf 96767425511456) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577798329) (lf 81369766297620) (lf 16577798329) (lf 16577798329))) (node (node (lf 1302683) (lf 954873085252239432) (lf 1302683) (lf 1302683)) (node (lf 8389140541) (lf 7527172397661583638574) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 1130533260654116912) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 1098975073886666784) (lf 3522845) (lf 3522845))) (node (node (lf 7046750245) (lf 819749700382408748) (lf 7046750245) (lf 7046750245)) (node (lf 117111747289221) (lf 963875881695756352) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 138004682096728) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 792724799788285990) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9597722763) (lf 117658684162134) (lf 8781695121958818873412) (lf 9597722763)) (node (lf 4362477615) (lf 810733703155580956) (lf 4362477615) (lf 4362477615)) (node (lf 12322920488879407022094) (lf 792718756098211854) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 893009) (lf 1044943972181000200) (lf 893009) (lf 893009))) (node (node (lf 99516071190661) (lf 864790095440904244) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 783720901484331052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 1130517866685792292) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523800687) (lf 936830092259754004) (lf 8523800687) (lf 8523800687))) (node (node (lf 18144022421519) (lf 963886874261880867) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592303) (lf 1144009971320455214) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 1130533261190987832) (lf 15101321375) (lf 15101321375)) (node (lf 3440943) (lf 7674593222366639472676) (lf 3440943) (lf 3440943))) (node (node (lf 7046897673) (lf 864790094702706740) (lf 7046897673) (lf 7046897673)) (node (lf 1646665) (lf 954875279510765644) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1130538762238869612) (lf 6912794663) (lf 6912794663)) (node (lf 3359067) (lf 8781587019075087368230) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 8560172052492199690288) (lf 1204359)) (node (lf 97318390292645) (lf 1008911879848591424) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 137998775795720) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 828752495148040200) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093893) (lf 89620667662364) (lf 1108015258624950360) (lf 112710479093893)) (node (lf 64324987412517) (lf 1008892086760243228) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1130512368053829652) (lf 14430134419) (lf 14430134419)) (node (lf 13724904574675183108148) (lf 8707601870102859120652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118207768879251) (lf 1008913531129298998) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 7896125292435443646508) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 1130517866820010022) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 828744800714293270) (lf 3219847) (lf 3219847))) (node (node (lf 1351843) (lf 1144037463741677664) (lf 1351843) (lf 1351843)) (node (lf 4362543137) (lf 8265006136212335362102) (lf 4362543137) (lf 4362543137)) (node (lf 1892581) (lf 108857557303323) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 9002839860469435924516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 9003074054247129382960) (lf 4630683653)) (node (lf 1433647) (lf 1008923974476496982) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 16845045768) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307430383788) (lf 1071947978161569800) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14027202703) (lf 89620801880094) (lf 14027202703) (lf 14027202703)) (node (lf 134702859460757) (lf 810734802667208734) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 891797948437413910) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 8781388847497343172622) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551422750854) (lf 1008911876090232867) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 9371756733043346669614) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1130511270421233712) (lf 8389402717) (lf 8389402717)) (node (lf 3244301) (lf 1071946878649925664) (lf 3244301) (lf 3244301))) (node (node (lf 3154436103) (lf 1144000077460652060) (lf 3154436103) (lf 3154436103)) (node (lf 1663171) (lf 7896107289032050409536) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1130531063778312272) (lf 7047258181) (lf 7047258181)) (node (lf 3375437) (lf 1062939679261392932) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617434119) (lf 98966986489908) (lf 1098979471933505592) (lf 2617434119)) (node (lf 7010555477762724118670) (lf 7822194192156302082076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 1130517865075179532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909421) (lf 1062950674377408520) (lf 909421) (lf 909421))) (node (node (lf 1220629) (lf 1144008874291871788) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9371846796239801221150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 138004279394336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510779576) (lf 8781388850795878055956) (lf 16510779576) (lf 16510779576))) (node (node (lf 18143888187405) (lf 109964250021960) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094009373) (lf 7822338317239982850094) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1130537658700693552) (lf 6510338135) (lf 6510338135)) (node (lf 3473695) (lf 1044942872669356064) (lf 3473695) (lf 3473695))) (node (node (lf 3825524745) (lf 963864888458526764) (lf 3825524745) (lf 3825524745)) (node (lf 8412634141899923931268) (lf 1144019866925105216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845)) (node (lf 3539285) (lf 9002803832771928522790) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13624270987) (lf 123158389784672) (lf 8560226107782356140102) (lf 13624270987)) (node (lf 532529) (lf 7527136358968959959068) (lf 532529) (lf 532529)) (node (lf 6510223437) (lf 891797947900542990) (lf 6510223437) (lf 6510223437)) (node (lf 860209) (lf 114355115524104) (lf 860209) (lf 860209))) (node (node (lf 117108525670533) (lf 963869282075697204) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 1062939680268189732) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148555360443547838) (lf 1062931982679539734) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 86441664369572614550798350) (lf 116559172304980) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 8265006135112823734324) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1107986673805738040) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 9002758795676143108132) (lf 3375413) (lf 3375413))) (node (node (lf 7181033515) (lf 963869286505037876) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852103) (lf 1144026463994871884) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831)) (node (lf 3490139) (lf 8707908129171172032550) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 8560181059691454447664) (lf 1335435)) (node (lf 97318390243469) (lf 963880281621315656) (lf 97318390243469) (lf 97318390243469)) (node (lf 127556839325892) (lf 137999849668616) (lf 127556839325892) (lf 127556839325892)) (node (lf 1941613) (lf 90165859352584) (lf 1941613) (lf 1941613))) (node (node (lf 3154370575) (lf 774706001822973982) (lf 9076897092324469669996) (lf 3154370575)) (node (lf 93089501971846011145191444) (lf 7379472335485979164702) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610195) (lf 1130531059751780372) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443547861) (lf 828739303156154380) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615582834823) (lf 1144014369366499382) (lf 100615582834823) (lf 100615582834823)) (node (lf 516139) (lf 7896161321232462676012) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1130531060959739942) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 9002839852772854530070) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 711654513232298012) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 8265042165009354391606) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 1044943975603830854) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 9002893903664964468772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 882806687940509752) (lf 13221601413)) (node (lf 91277957880799342247591950) (lf 1144037460855996512) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344237589254090412032012) (lf 138004547862536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 891809487940616200) (lf 8523735087) (lf 8523735087))) (node (node (lf 114361021612172) (lf 783720904101576748) (lf 114361021612172) (lf 114361021612172)) (node (lf 9002857885867424759956) (lf 9371765731446508404766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 1062934734277804054) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 8781478919489890746382) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165338640532) (lf 105564056027200) (lf 101165338640532) (lf 101165338640532)) (node (lf 1400987) (lf 819750798014988334) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 1130517867491098672) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 1044926379994693664) (lf 3162391) (lf 3162391))) (node (node (lf 819750800901554310) (lf 900806797093830686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926090784102505085681668) (lf 7896125303430559924288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1130537660848177232) (lf 7852564549) (lf 7852564549)) (node (lf 3490125) (lf 8781695104366632828964) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208351879) (lf 105564056256576) (lf 891820484265033796) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 9371720694350722990108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747527) (lf 1130534357749841932) (lf 7449747527) (lf 7449747527)) (node (lf 7449944145) (lf 936856480001851400) (lf 7449944145) (lf 7449944145))) (node (node (lf 86321931657363) (lf 954858784151855150) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 963857189998084126) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 747687708499165220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 747678907909849108) (lf 1024123) (lf 1024123))) (node (node (lf 85837127663780156267462668) (lf 963882476215304259) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 8265096203806836424750) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 1130512370469748792) (lf 778327) (lf 778327)) (node (lf 3375405) (lf 1062963868517138464) (lf 3375405) (lf 3375405))) (node (node (lf 3288637449) (lf 810743600639279150) (lf 3288637449) (lf 3288637449)) (node (lf 5839069255) (lf 9371864833728054919240) (lf 5839069255) (lf 5839069255)) (node (lf 7986815079) (lf 1130537662458789992) (lf 7986815079) (lf 7986815079)) (node (lf 3473751) (lf 828753596807315494) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9887797121270128132100) (lf 139648178307139) (lf 8707908146763358076998) (lf 9887797121270128132100)) (node (lf 12953460909) (lf 864776898684125212) (lf 12953460909) (lf 12953460909)) (node (lf 5436448841) (lf 1062934733740933134) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 130849266401288) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822122132367603810436) (lf 98966986260532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543159) (lf 7379562415175108132908) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054346977352) (lf 1107975678689460260) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8523849825) (lf 8707601875600417259542) (lf 8523849825) (lf 8523849825))) (node (node (lf 999903581552459926) (lf 1144030866671910996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 8265060178308352278580) (lf 12953575607) (lf 12953575607)) (node (lf 6510223393) (lf 1130517868833275972) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 7674638258362913259556) (lf 3522869) (lf 3522869))) (node (node (lf 11745452171) (lf 864791194214334518) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 9371954912317672259668) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 1062927584632881160) (lf 16577781959) (lf 16577781959)) (node (lf 3408225) (lf 9003074048749571244070) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 828759094365454384) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1008906382290452534) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 1144037459111149664) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 101158828113928) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479093899) (lf 900805692213452828) (lf 1098992666073038928) (lf 112710479093899)) (node (lf 12148170899) (lf 900805695703154716) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 698140415546802196) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 1071986461069115400) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 864791188510081078) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 864785694777147436) (lf 12416639157) (lf 12416639157)) (node (lf 761883) (lf 828753601303609382) (lf 761883) (lf 761883)) (node (lf 1024097) (lf 8560081966206000955414) (lf 1024097) (lf 1024097))) (node (node (lf 53330676293663) (lf 1144031961552699459) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819292319) (lf 963869284625989684) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 1062957274601717828) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506487) (lf 9076590807967389319204) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3342711) (lf 1062946276331159600) (lf 1089541)) (node (lf 130303739076749) (lf 963882480644571212) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 107762541953032) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 828753594659684360) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 900827138461597726) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740181) (lf 9371720695450234617886) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 1098963531162615828) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 8781713105571002810380) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488007) (lf 918839882200670272) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 963864886579478572) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1098969578946330662) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 747687700647411744) (lf 3547567) (lf 3547567))) (node (node (lf 810742502000967812) (lf 864776900563173404) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115490054320) (lf 963870384137617462) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 1130534361642156102) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 8781541981979301953572) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3506559) (lf 8560181064089500958776) (lf 1105927)) (node (lf 131403519221931) (lf 8264852999531353325596) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724082885) (lf 135250333057032) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663206) (lf 1071953475719790600) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5570224147) (lf 918841537910636588) (lf 5570224147) (lf 5570224147)) (node (lf 31339772698647) (lf 8265006123018195828766) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254355) (lf 90170355646496) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372058511608756486326) (lf 9076861011850404134926) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 1144019866924638272) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 8265006131814288850990) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1130531061630828592) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 1044931877552914464) (lf 3440925) (lf 3440925))) (node (node (lf 3288653861) (lf 1144001176972279838) (lf 3288653861) (lf 3288653861)) (node (lf 112713432342661) (lf 954868682440998976) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 129750627352664) (lf 15638241477) (lf 15638241477)) (node (lf 3457359) (lf 6789194543922755797030) (lf 3457359) (lf 3457359)))) (node (node (node (lf 891803995751956615) (lf 112160387203139) (lf 1062957271447437380) (lf 891803995751956615)) (node (lf 3288719405) (lf 783712105391308828) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588385046542) (lf 137998239006734) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 893033) (lf 1098986069003108360) (lf 893033) (lf 893033))) (node (node (lf 86321931657349) (lf 95665833664558) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418967) (lf 7527055302971760164908) (lf 135801968418967) (lf 135801968418967)) (node (lf 999917328870719638) (lf 891802896575283236) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389566573) (lf 882786896731209748) (lf 8389566573) (lf 8389566573))) (node (node (lf 990895282651873420) (lf 112158508154947) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864795044384964764) (lf 9371909855430677545006) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8523603999) (lf 1044936279022436408) (lf 8523603999) (lf 8523603999)) (node (lf 3522861) (lf 1071986461069115424) (lf 3522861) (lf 3522861))) (node (node (lf 3825606665) (lf 1008901984243941422) (lf 3825606665) (lf 3825606665)) (node (lf 1035937878814244998) (lf 9371954905720602493000) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 1099008061853302892) (lf 7449927719) (lf 7449927719)) (node (lf 3277145) (lf 8781532975879558823974) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 9076626843361478115376) (lf 1335429)) (node (lf 90673421184014633310388236) (lf 918839887301017664) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745161) (lf 85222083428360) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 129749620097032) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611119757) (lf 963856087936163868) (lf 1062977062656868440) (lf 11611119757)) (node (lf 8929043885775664726162) (lf 954848891231698972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 828747553519894548) (lf 14430150867) (lf 14430150867)) (node (lf 13724936101522781798484) (lf 8707502790911056789516) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10256777044238822162438) (lf 963877534855512118) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288703129) (lf 900814491796176940) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 1130511269750145062) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 9076590800270807924758) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 123158389555296) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 1144013269855338548) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 1098986071620747332) (lf 942181) (lf 942181)) (node (lf 3440955) (lf 8560118002699601379364) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 9003056039848619868208) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 963886878691082324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 114359611817992) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 91265370996744) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206178758790) (lf 963857187447791646) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 783713204902936606) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 792718756635082774) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13798732086115580952630) (lf 6493992582353198022670) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7896026205551489900690) (lf 963875884313002048) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564851) (lf 1144008871808827436) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 828759096714264624) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 90165859352608) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113556504708) (lf 963856092365504540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 1144014369366966326) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1130538759688732742) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260743) (lf 8781587017975575740452) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 86871619690526) (lf 9002947957855609290808) (lf 4764803079)) (node (lf 131403519221903) (lf 7084324429206577840156) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 747682759690207244) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017630382) (lf 936849882931986440) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12013723795) (lf 1008900880973979692) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 7896107270340352737310) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 138000520839200) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443580601) (lf 1098959680723746836) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269907) (lf 963880277192015939) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 8265042160611307880494) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1071953478740197424) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 1044936275599491104) (lf 3359007) (lf 3359007))) (node (node (lf 3825606695) (lf 864785696656195628) (lf 3825606695) (lf 3825606695)) (node (lf 125907840311429) (lf 9371909865326282195008) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 134150821412952) (lf 15906676901) (lf 15906676901)) (node (lf 3391829) (lf 8560081975002093977638) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11476770955) (lf 117657945423939) (lf 8781713136357328388164) (lf 11476770955)) (node (lf 4362477613) (lf 7379517370382741323804) (lf 4362477613) (lf 4362477613)) (node (lf 12322920488879004368910) (lf 828747553117241358) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 892977) (lf 1062958370958917640) (lf 892977) (lf 892977))) (node (node (lf 117108257235077) (lf 864790088998453300) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 9371729710346070769708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 90170356072484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457101795695841518534718) (lf 8781695095570539806740) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 34636696838159) (lf 963886874261880899) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592287) (lf 8264961099116549947444) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 1071957876786708536) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 747687704002871332) (lf 3457327) (lf 3457327))) (node (node (lf 1400875) (lf 900818891721736244) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 963882478765523020) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 1099009161364930670) (lf 16040927463) (lf 16040927463)) (node (lf 3391835) (lf 1044926379995103270) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 8707746005082144538672) (lf 1335431)) (node (lf 97318390292621) (lf 105563317829696) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 10402136072) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 882795691481792520) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552966797) (lf 85770229014556) (lf 8781713156148537688168) (lf 112711552966797)) (node (lf 64325255864357) (lf 9371954881531346681884) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 1130517865612050452) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101521842143284) (lf 6494001588452941152268) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 87421443301511) (lf 100066497888310) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845495992472) (lf 8265060173910305767468) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 91269867700262) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 8560117995003019984918) (lf 3260675) (lf 3260675))) (node (node (lf 1368227) (lf 139648916504700) (lf 1368227) (lf 1368227)) (node (lf 4362477601) (lf 864791192335286326) (lf 4362477601) (lf 4362477601)) (node (lf 1925349) (lf 108862053744710) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 7305793448880598712356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 9076861030542101807152) (lf 4630814725)) (node (lf 25841409253391) (lf 117657945735254) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 127553751547912) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1098969576328445960) (lf 1957999) (lf 1957999))) (node (node (lf 14027202701) (lf 86869740642334) (lf 14027202701) (lf 14027202701)) (node (lf 134702322458773) (lf 7379517371482252951582) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 85222218203158) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 9002758783581515202574) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094462613) (lf 1008911880586788928) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 7379517380278345973806) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 891809493645049904) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 792724797103849504) (lf 3244303) (lf 3244303))) (node (node (lf 6912598055) (lf 774706007527227422) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1062963871671484496) (lf 7047258149) (lf 7047258149)) (node (lf 3391821) (lf 1071946878650351652) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764917767) (lf 98966247596084) (lf 8707908139066776682552) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 7895981168451274506268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 1044920335097200652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 1071957873766367240) (lf 7449976913) (lf 7449976913))) (node (node (lf 46732801187861) (lf 864786796906020910) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 918821193724297246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 129749620097051) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135256306679992) (lf 9002749779680795328532) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 85835946946058649289785356) (lf 1144024264971190339) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 7896125293534955274286) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 1107982275759226928) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 1062957271447273504) (lf 3490079) (lf 3490079))) (node (node (lf 7046897703) (lf 1008900884732313644) (lf 7046897703) (lf 7046897703)) (node (lf 8412670170696942895236) (lf 7822338331533634011208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 1071984265065775208) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359063) (lf 9076590809066900946982) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7453250302387237781643) (lf 10939990140) (lf 1044943972181147718) (lf 7453250302387237781643)) (node (lf 106114751783085) (lf 7822284264148849655836) (lf 106114751783085) (lf 106114751783085)) (node (lf 663629) (lf 85221681332238) (lf 663629) (lf 663629)) (node (lf 7047094321) (lf 1044949469739221000) (lf 7047094321) (lf 7047094321))) (node (node (lf 117110136348821) (lf 1008905283517022260) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 810742499248603180) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 1071946881670430756) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555359906676926) (lf 6493992586751244533782) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 86441664369572064459407374) (lf 116556554731587) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 864790092823658548) (lf 4228243487) (lf 4228243487)) (node (lf 6510288977) (lf 1130538758749208632) (lf 6510288977) (lf 6510288977)) (node (lf 3391797) (lf 6789194542823244169252) (lf 3391797) (lf 3391797))) (node (node (lf 11745468587) (lf 1008905282778824756) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 963886876812034132) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1108019659154571380) (lf 16577847527) (lf 16577847527)) (node (lf 3539291) (lf 8781695105466144456742) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597579) (lf 3211639) (lf 8707755012281399296048) (lf 1597579)) (node (lf 130304007577765) (lf 1008916277895102536) (lf 130304007577765) (lf 130304007577765)) (node (lf 127557309112518) (lf 96767425511432) (lf 127557309112518) (lf 127557309112518)) (node (lf 8389501005) (lf 1044925280483049480) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448981879698046982) (lf 810734798842003486) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337380) (lf 7527046288075924013086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158341) (lf 1062934734143586324) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 8707691942095406694412) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879239) (lf 900825489529700416) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 8265096202707324796972) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1062940781927301158) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 891795195497594902) (lf 3326211) (lf 3326211))) (node (node (lf 3557138469) (lf 774704908015599644) (lf 3557138469) (lf 3557138469)) (node (lf 869299194305118384) (lf 900819989354315830) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 1130531063107223622) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 7674737337554715590692) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 8560172056890246201400) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 139648178307196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 130852286480392) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909359) (lf 936845484885409800) (lf 909359) (lf 909359))) (node (node (lf 13960085646) (lf 864785697394393132) (lf 13960085646) (lf 13960085646)) (node (lf 9002839869819446395028) (lf 7379562407478526738462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 1130533258909286422) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 8781532962685419290638) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165338640532) (lf 105561438314560) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056363) (lf 7379562416274619760686) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 96767425839152) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 1062940778772611104) (lf 3277079) (lf 3277079))) (node (node (lf 1035927981531652258) (lf 954849992622374942) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 8265060184905422045248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1130538760359821392) (lf 7852564517) (lf 7852564517)) (node (lf 3539277) (lf 9003056033251550101540) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355835527) (lf 105563317362752) (lf 8560181070686570725444) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 7084333436405832597532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436399631) (lf 1098963530625744908) (lf 5436399631) (lf 5436399631)) (node (lf 7449944113) (lf 107758045659144) (lf 7449944113) (lf 7449944113))) (node (node (lf 99516071190675) (lf 1008901984982138926) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 1008893186271871006) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 792723704772952100) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 9002758786880050085908) (lf 1040507) (lf 1040507))) (node (node (lf 103914386137229) (lf 1008918477656555596) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 954858786836348974) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 936849887965347896) (lf 8523604055) (lf 8523604055)) (node (lf 3391789) (lf 1098992666072973344) (lf 3391789) (lf 3391789))) (node (node (lf 7046832165) (lf 864786796167823406) (lf 7046832165) (lf 7046832165)) (node (lf 98531217821732469624815622) (lf 954873080487510088) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1108013062084804712) (lf 7047274567) (lf 7047274567)) (node (lf 3490135) (lf 8560118003799113007142) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9887797121271134789636) (lf 711654507528044572) (lf 8781695123058330501190) (lf 9887797121271134789636)) (node (lf 105564995961004) (lf 9371810766343270563868) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223433) (lf 1071941932995690510) (lf 6510223433) (lf 6510223433)) (node (lf 7852679251) (lf 134148203937800) (lf 7852679251) (lf 7852679251))) (node (node (lf 7822230220957885309074) (lf 98964368547892) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 7527136367765052981292) (lf 4362543157) (lf 4362543157)) (node (lf 1549291054346960968) (lf 792724797103849499) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 8523849793) (lf 6494001593950499291158) (lf 8523849793) (lf 8523849793))) (node (node (lf 999903581552459918) (lf 1008923970718318659) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 918833288352202804) (lf 12953575599) (lf 12953575599)) (node (lf 106389051217826615441096736) (lf 107762542116932) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3359031) (lf 792723700276658212) (lf 3359031) (lf 3359031))) (node (node (lf 15772016811) (lf 900819991233364022) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 1144030862041382996) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1098959680723648520) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 9076861025044543668262) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p30449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70a037cfad0d220ecc2f983bf1f6601bc7b681d51f161b3c7d48fb10cfa1b9c1f3802f094a13b4347871d8e3a1e92037c691077e3ecc2f983b31f5a065c0e181c1058a0e147d48ced1f16449c16e8ef9099a01bc1f34ced83ce3df48c986551f5d0efe2f983b30d9a3e2c0ea8f6d032e070c0afc6c107d5030e395806880df012c6768ceb075200bc034872b0e5220b441587a10e7a13b41df83c1021e3ec421c8499094e030c7498ed300720acc012810300de057c1a14817805e13b4355c6ab00d11a467d68f9f07561a442ec85f50bde17c47b68faf1f66063c0ea860f1f161b3c7d48fb109921bb433e881e8d23013c7d4919d1f161b3436791ad1f663ec47b685e9232a132433e86e70f561ec441687f9102e209434786910d5a126425284a905220b3c7cc8ed31df201048a9519d83aa079c7b68f7d032e46740e051ab809e0eac26591ab07bd46b602783ab032e17d489381c31df20b141718fb305e6134c8d5c7a90f5e20ac40487290e7e46a60348001021d465e8cb84fca34f184431751a585c6070a8d1c6110c95447609b911ca2d31bac37691031f5d454e09b91688d5f1d143a843e79f32104c1f346aba2a61e822c8c6af0b221aaa8d0c5f307661b0436483e91f62104c7cc919f805e13b28ced1930496466e7d784631d6146662fa9126a32f15ec7965195875617a426483dea32709348905191871e08862b9817c842f088410b8342a31f43ac3d5518d8a3a1142276c3a90b7a12941e044eb89d6146c27650fd80ca43f28c5c48f09d1460e25383c08c9f0ec4327410d87560f7c08691830f5d28762658a1c85e717a426983de85e30bc419782f2a31301440b6810ca30f0034004812aa30b002409643e387660f8a8c1c8090e7d460602f83e685871ae435d812e857f0b0c19382bea2ff15142b48582a1d30194874517d823615c4274517b81d6153425e481f8b261aa4401882d103d45e61a6834706922bda099c5170a220e2437a412f8266005409751238d76448a8bbc1950076069a8bac0c901f518d62a285828c6318d42cb86308ec720443b147678f3a1d9a8b9c1f1047d45c62ea81ae896712cc296417f86560c942b6817ea2df0e14175516d8f6e20cc3e1516b87020e828b4c0c90201459e3808a18a1870534861852c838b17fc0e25165876215142a383d88b171c1c50b45898b1614442c4478390521e0a8b1c2e90dad059e0a58166a2c315b42c1515f89221a228aec7ab105a205a8adc19903f200928acc37f0739455e00b85ae9037202440d5155832e17ec2d75153905a1caa8a8c8350fa320a43e846858b5e1b8c342852ca29f0ea41df514d90561ea28a5c5190a56114a8a4c17d071e0e2c3265147884a14cc21e51458ae60e3c37b4801870e20028a1c54b078a114a362c6e10ade1b1437a514182920ddc04e8174a27f0e0c37086b30de905f60a6817c888b15ac89e443f887e1414222513d8dc20e0c37b513b8e421d4a89cca3b0df628f21d3c3a7226f2f4c37d8bd0874f1c0c3848c06820b28ec3848a1481ff03fc0068104874b0e9c19283a48e2b01041e94713800e1c5438951358c2e10b2898c063226144ce37086b30dea146c34450cd84ee4332898c3b309c617f41f5512f871a1be2896c5c707a144ae2e4860aa253442c3975127832e0b840e15125861a1b62891c3890de544860cb85f50381447e2a584568fcf0ecc20a85f307d11c6638c87e709f5447606481308df31b8437c478990121e2288dc3b1032a010c0125119891e14b2640c49909f5207620991108e3b1c7440e4c7f990231fc29651178baa010c1ea5115898a13ea889c415222317cc884510f894e286a03bc15100ed443612482430685442e40487e687cb0ecc1f2510987660f9a3a7c1970e9d43f61d990fc8e9f070c2fa8601083903d607a874ea20f119c882c7230ea9440e3088646a2031f0441750ff8dc207142fd85ff0df143f630083e6a1f717fc0e150f9832e071287bc0c9025543d61b2816481eb20fc3fd40e581ea039401240ef81c203bc01241658a9a0592879c3b307d543c61d9860107d5438e0a590e2a1df065c30081c4a1db0d7c1d1473590421cd2870c14b21c11f0641f87c08efb1e8c39dc8090e751c9e393877ca1d720b43d050e98c02070a873c7fb0faf20fc3eb47c78e8a1ff2391c7230f8d1d7e419875e8fbf1ffc3ef47218e421f6a872c78310521f12871c54f21c30d7c0b350df86ba431a86ec4fb21b71e8441687e4812f153c04b50d98ef220a43a3474b8b261d2c3cf46f38dc21bca86bc6110c5943563bc88291069434e0fb8256a1a316542cb8646a19f1c9441c480f8e46203a866c35d0739432e17a833704bd43260cc819b0685431e0fb822ea16b0dac85a50c58f321d164198744a18703440be477790661dda860c48d09b142fe1d985f900c60f9a85ec285217707dc1b08342a173051c2a18158a16f0d8c074909ea16b0a0c16a50b381e2050a400c14d023205f2327c5d107ad1936326859f0c9d1dce39387728e231c444008592a16308fc422876f90221dba857c80b0ed320fc3b450ad81920092855c14d02fd20c64198830a1531e5c853c83f0e9d429642387578ffe1d5a41ec83f1079428e19382eca1430d84115474b9056200204bc14b012e0d940b347258e4a1d2a0b2c14b01d6059284fc14b02c9) (ReplayFast.packedGroup 6 0x1c7a398c7950e611c6e3fc871a8fd31fe43f447bb90221eea3bcc8290ef11e3e419878e8e2f20cc38b47b790661eda3f6c83f0fd91dfe41f877e8feb2024411475b90421d6a399c82d0e651c3e415870e8b27201c2c947f3900a164a287c7f70a1d1fc63f8850e8fdf1fcc28747ed8fda143a3c8c7f50a1d1e3e3f7850e86471e3c191478d8f220c8a38bc78d0645001e38b80068e1f1c3c003471b8e36001a38fc71f000d1cf60a5873ca25b17e41f151278a9245822f4c3fd0bd1445e1d99180a1f706548b850ef8dc6457a866c3b5226942f62b291408e2b0ec438a4fb386fe43327d7c3b122593eb603091269f5317d489540d3829e034a344c6e30d1108060cc82008de31b8437846f58dc21bd237bc6e10ded07060cb81c0837f065c0df442d876a10b20b0c14b02c1058e0a5816282d3052c0b441af832a06ba0d6c195035906a60ca81a8835706540d541bd832e06f21e9c3b107a50f661d883d88c371b9430d43e987660fa2147c19b051d125e1db8496834f06540d3417b829a05ea0c0c14d030105e60a6817887ab0ec41ea43d187620f42086c0610219138e2fe84e29f3f01848cc43eb80ba0faa362c3890d893e6637091449f1701948774f7d8762445a7b6c44b07a93be619b833105d93ac601285a303810aa6088802484670aa41a1422d845a0ca41194e1b89da436c27f47418a1e0c8c3a087f482bf0ecc0af4803806a460a3d4c5f922111e4e308862a87cf17341f3474b870a42f23a0c7ff0f251cfe2fd864685d30b3c17447138ade44ba174c10f0d5a200c3a0410d832e0ba487d406f8e261eaa000c06f1c3607b47c58001009e46847cf40019f323df40378e1b03b23db40cb800100ca18040e0824d1f5d00060378f9f1c3607647b6819703da3e2c7cc8f7d000246ac77c400180de3e7c2ef83ab1c360ffc08684c507be1ebc404873f0f5220ac39481d91eda3ea402e8eb100d200043a54fa980de3e7c2ef83ab1c360ffc08684c507be1ebc404873f03b23db40cb8f991efa3ea4000919a9f53386c0378f9f0bbe0eac1ff810d098a0f7c796c7a910561ca4034474ba3123cb2086c06f1c363e7c0ec8f6d032e07b47c58f991efa46ac0378e1b1f3e0ffc2ef83ab03b23db477c874b00ba3ac47d484cb07be1ea4796882b02da1ca47d6810c943b065c17185ff037d1d2e77c806f1c363e7c1ff81d91eda065c0f68f8b1f323df43018fab1f66134c7d4841f143a0c340de824904961d2a0e1c1970386070416e910ca337043c162919a9f57065c7d547cf90661f3a8c1c3a90b6a460a862d0c5073112d61d591a4896712d425951ad89560f061d483c0a3570b84030919ba33606f28d4c5f723453ebe32d8fae838b01840cb82e90389466e125824d23353ec60cb8fb0a34b132c1ef51a1809a46840cb8f6ca1d3065c17190e88fb7143c3ed88290fe14686026804b1eda3be47d8c2e121d13eae2ff91a49f3319d4037ce1b1f563ea47d885f300de0fb42028f990b8e182a271c3b300c6138c1f451978a9612f28c7c5ef0c153ec67cf806f1f520ff470d4e938b7a12ac34a4827803602ba3d6c56b0b0d1e2e41f878b064501be7d5806f008e1eb403280631eda3be470d8e930d9a1b3c7d48fb31f620b3c2f584cd0cfa1ab4411882710121e54397874123513eb600080689d2701947b68e1b03aa3e2a06cc0c5094e00d406c47ad9f5601bc3d68f9f1c361b347d48fb30bd213243d4882b0fc6465a676c4a909f51eb67c58e1b19da011c030805d1df23ac47cf8fa90996386c74980011e5a46242bd87410f5a13f2749c4cb00d21cc43ca87eb232d33b60ea8f6c99d7169c32547a187521e82037c06f1c352b3e0cb90e889871b0417844bf897e144c26147a1894e00d427d87e50fd220b43fc87a1104a0f042c786ac8f631c7434a47ad8f2a1faa3a5cf2d1df233ac758817902da2b3a39bc6c109d5027e8c784ec8007014c1d584cb02da0f7c08687ad0006208439b809e87af0ec41eb473d8a9a058a354c5970c951a46415873c87cf0ec401e83e6854f0ab415383428b23183c3a5458d818a043a1f5c24b22410f9e22783d480df3eac037858d0b1e16c43548fb30f623eb41f58f8b0d9e0f9c7d48fb11eda16f40268f990b2217cc2f78f9f1f5e465426486ed0d211646026860b082616447cf47b18b723ec43678f8b03aa33b47b646a98d923a4c7d885b91f591a463d886910d5146760908140a2d318448a9c647102f1acc2d745e9809e4652037cfab00de170c74983eb1f161b3c7d48fb107ce3db402688171f3217a47cf85f31da7104c30545e980de3a4c7d983eb1f160f9c7b685eb009a1b3c7d8867d1f52465426485e90f6217bc3fc8faf104a1bb435445e980de3a4c1f58f8b07ce3db47d985eb009a1b3c7d8867d1f5216468ca84c90f621fe441291690d510f9e3678fb11f523ecc0cb85f50386449c1628ef90b223e7c1d983e70096205a2c8c5e923550fae7498fb30b8607540f38f6d1efa065c2fa81c30382464c162824b1f5e182c7588049233a3e7c1d984131f3200bc03487310f2a209c3768591098a0faa749c5c30be21b347d48f8b03aa46747b68f9f032e070c17491a11df2182c3d0804b082620b47cc872b005e01a2401c795104d1e9641688030b251ac62f483ab05e6134c3d886b10d231fe441243bf832e)) (q (ReplayFast.packedGroup 6 0x75482d4f25805610148e74ef1807606aa16ece8b1de20b7484c81c303b23ffa763c5d523e90b760e18fff1d160b740e58fc485bb043c2f78e8b00563b1c02485c923e61b3c84a909d095201a4395872f21d6442c27684ff20e215dc754908c83873a2c7638049038640dc16e909923d2416c8e58f9f0d9e3c9484e91451de207747e28fa907da01a484a872b0e5e12a4875910b09f613b42659082a28b0b7484c91e920b6070c81b8e8b228a47e601f91aca3d33a2c0e181e7206d47962b890aaa28b07747e25083a0e2104c8414ded807e174c15b81ac89c31f6426a42df807a0f4a16ec1c323c9086e27090f2842b175402183d880e301c486641c383863b1a100c6190401070e087824d0bf61aa4087824d0bf607040308065001206fc7458ded1bd6070c84c81ed03ca416c7e282df05ba47a20e1d0831d1601240878ded1bd6070c8a2905b03c23f140d581ad043608541428343071219328a2cf2521063a2c8e5830d0616425427584cb142601a438691450e5d070e74583ed07e6070c30551f7856206b28fac04307ad47c62e384170ff1432e02090ca8ff300f43fc51ef88821eec3f751cb9d16009c016802b1f8a3bc48d6c5c923430abc0d6481d80ca2072886c0632221426e2f991ca9d53105c30547e7850a0bba2e0c6cf097d070e2e39070821f426c745910d004e070c84c91f5021e3aa401e803b007241c47e28ef1039607742e08fff206e0fac763804900d21cac87591cf2129043e0e19099004e002474591a1206e07440f381dd1ffe416c7e285f51f3e010c01f83bf1e4a41c477882c500960314034872b0e5243ac348810f098a46b484687e72106132c84a51ad88ba46b484151a18386426401380091d1646847ff81cb03aa3f1482d804320e246847ff8e8b009a474684a80690e5643ac27686cf2139472e20a9116a35b444c8468437100a42528d0c3eb1d8e118c8e890828387009c0048e8b03d6079481b8fc5008600fc8388ef10386420c22e8463211a02d476341c38b6a3a2c20381e51f8a07ac81b81ed20b607647ff8ded1bd647bc3008ec70386012410d82ab00d206a439585d321d646b484e510da1363a2c6f68deb221a3aa48d091cb1f8a47d484c81d903da07ac1ff8fff20b640dc8f89082a3eb472c7e285c923e742541f68e8b07fa420c8f5c5f30c15472e74583ed03ca072c84c8fff2396420c0329110a3973a2c1fe9094a3433a2c0148ded1bd647ac84191a11d8e0124034872b0e66472c84c81d903da07ac0f28fff20b640dc7e291f180ca18040e1821b0556069a8e5ce8b00d6472c7e281cb1ffe01948e8c46123a1472e2f98e8b005217240d5820300fa10bc8e59071086e423420a860aa397104c1ea51a19d1600a48f790992396479c81b908d07d63ffc0e5804d03aa3f14034905b0b921cbc0d6910b055e0ac4778909d212a15dc8d051ef80be3a2c0ec81eb1ffe40dc12591ed8c0207028f5ce8b1bda37ac22e908d08c63b1c8f3909903b207b40f581e51ffe416c81b8fc500ba092c0de81c105ba0b7c2ca91e9835a06ac15582150685479e8e580b5206d472e7458ded1bd607440ee8fff1f8a01748e5510d9d1644347e281cb1ffe077481b81e521320fac763909b016e1184846510d9d1647a482d910d1ffe07640e891e6a3d33a2c0f381ed23cf40dc84c821d23a9443684d8e8b1bda37ac886903703d642648e5806500ba420c2318ec6a21b089410e81ab22ee16542cb82a50386443400981bf04020b7c1a14225855608928f2c675206d478e25891e18fa21fc28efc285070a0bba8eec51109d1476e1b090c6a3b3024c22a51d7822a034a8eac5c90355474e28d8582a3a3444c84651cf894e0f028e6c6a1097d089611281a6a39717d42e483bf038206b43a581aaa39317540d651c7866208ba8e2c5d5035546ce10e81aa8e3312d4265806f8e321eba018c0c500d600c41d5806f0969001e01a83a9018a001c06c445b81d20d8c2a7909e88ab115428a845a900b00d48d9425384a6201225ac05709691fd633e84ed0d5a1fd43d151c386120e728e0c42f0c5546fe0ff85ae896f12dc1ec51bd8b3e18aa8ddc381074546e635084b8a36f17bc8d151b5894e13ea8d9c4a7077946c61c48342a35f442c3d75147a32a13248a351ab8652059a159c2b3097146962fc90f2a34312a427f519b871e46662b990aaa31316f41e051838ce600028c0cf7f099a3e1a8b8c35f213d457e1c08178a28f1ebc8a2d10b09f9450614380d2901320247c78f6b03a63dda89ac51d0b0543fe2b6817aa19712dc32741818ae6060285ac42900ed33a66738ce90a59428e1c290ca9edb43ac1de483f8b86182a419d0a3073d1a0636d86810db120b62e683d49057020401248298ada42aa411c54902c520862a385869023146c25e480990123e040e78f709013075c0f48f68900f0934402c5fb0381001e39d8006900728544e1818313610fa630083e88d63015c35847ff832e43fa3fcc3b11ed90bce1d582f28fef11d48a34159828e05620b8c14902e105d60a481748dd31b74374415b828e056a0aec14702b9055e0a38156877b0ea41de43c387520f0a3e4c2f9216905de0a4817682e705240b943df87560f7a377c6df0ddd1e7620188028eb31e743ac474d8f3a1d323c8c7ff0f211ef63ff87c88f2b1ffc3de471f8f2a) (ReplayFast.packedGroup 6 0x84a4ffcb4d06ee07c404e863f0aca27fa41dc35524061a343a6883b24714a1e86e9285a47a4a0605b8588a3f715248fd87aca14b042c37790a502ed48de3c5875d041948ae924823e94370c441d04239813a08e24f7c061037927864f0843124760d7c2a490dd213e01e406a89ee93ff4a0411f49ef93a2286c90e89ff04e228841ab922b13de0c441d083830df6288a915c28305f6067c14e922b0425286e3108a2093c326f4218928913c20e9418889ef13a209c450d92369dcb173c0d44a1b93520e9418883830ad61bd451091fd0d96286c07f868d01ae3b924f0d287062227bc942921d13fe09ec4e8834f13c14a264d48185143d4a1e94283a1070648da942c27b064a0d141ad89ef13c227fc4d48a21030a1bec50f8a230ad64a0e35d86f4a4a7067c1bb81f10c4208343ae8769013a18fc11f49e185f60a0c4e889e114421b740f8826303661e361b9814906461e343c1876f24a54a060bb92498eae1dc286ac35f2439433e1ad908ca107435414f4acda472433c0ae4a458a8a47424ded223157e26f45224ab184e2067c106831f053d2a761af80d502c129165698431153a18841ab9223157e497456a838321061c1c1d08ad106be0d6c2b58a4515621bd48fe819f0d762b3455b868d01ae0a0c92486e8a1070e0c2a190831489497637d8ad2a1c70244871524f83e206cc31e823a937b0c544de524583e2099c10852398c4a14fc374522b8ef21d82912c425088112c63e884b0a38706e48b744318862470c911c70915a5484630885cb0c55470e2188abf249e26f28adc37d23853a861ae827d242110ce13e83a2886348e4911922b141a48941b2809721ea2ec45d99281176e49145dc8b7324ba3d4c047851502c2039c06e87150d1a0d4c36e855b0a7205240a0915b176a13c424684b10f9a1f443f688350dd210c42198ea0a2b70d4c491891f020e047c090802522b62e4403b83730506026c0bb87510eee20c415186e9033a18741185281a4aa4892410c485104149be0459280a44b48945399285029215945dc8589090a2ec421285410dba0d6494186fb0dd22eec937882f0ad62ecc3f6848b091a2ed435c84e909ca047c88886d8a50b05243458bb90dba150c373858908e2121493786d517622ecc35286fb084a15945dd86b90d762ed45c8848d02161fb43c787b50fb210ec25284d8a507187430f8bb1090a151c0499240a503020c012527f8a3a115a93bc709150d48ae0c19277247248ac912527d88ae114c93dc5cd07ad49e63c88838a4ef495493ac18724e949ce08382f0a447488c0c3927324eb1c245f25273a446060c915c70924aa2a1a911d22b247228341898b7324d6488c5dc868d24e5488e5dc82f706262dcc935922324e749bc5d95271884a10ea937d1fd0ad649b637d8bbaa4470d4c141925d0a760a843bc8589106a488c374526b976e49a63838bb8a4cf03c425e5223890a488a922c361244a03a492252658ad61612931c61f0875497606a80d714e60d94922525b8f061d4a92cc5fb037d495e02e825aa4ab0d9492c522ba472495c915925506ca496a92bd23924ae4964914925d24a9034e24980d2a4c3072c7e7525f8372029c12a525da4b2496e0c1830d14dd49662a48f52a4af495c5068187143d48969128a73030e2a1292bd257061a2e7292bc18724ab0c345c85251811e4942929c2d102da08e2928c161045e08a40739250a473493c91c52338aca48ca928c5cf0359493e13e923ca49b0c541d052358e0248d2903c35d04ee481a925cb9d030a29ba924c8350ef20a8a923c1b305a549160478160a48710942355241a26a115a91fc2d102da090291ec315074948e613e9238a477287c3838a20a4730d74908923794461bec51052358df62f92919c09d02ed48c603190f6a45f4414235522d86fa0c2c1ce522b86ba0d94914c9a9141a060c4de52278ada2002912c18503062eda911c61f1761488614181b30f1a487e3b7823aa43b0df418583a0a3ff0e2c8ff521b8bfa0f8a268c09d0aca1b7c320846b0f861f2c391878f0eb221140bb84d10ddd48662b2810b07ba441c0bb51f3a3e611aa90bc337045548561ce9213866208aa908c3830745483e2b591fca41b0c441d2520b8fa212b221fc07b087d482613d920786fe0e8a902c56307ba1a9c279848d09a947462b48584887f0eec90191d1087d480e1a7853900f6480606b815ca3ff02a441451fd8a8a16128fdc3830a920d7c0b380b7074547d6868918ea3e744140bb51e98bea06fa8f3c7730f9547463dd8748a397174c0d451ad906e1eec2204f53811e059a773cf5302aa3b9a8c4c03f034d45162e481a8a1bb152487050ad8352069c2ca8009038142762a48166a133018c1f25095862a0502846c37d06120e821e0c4a7006a43741e04ed38b8e3b4a838c05b2159416e06680248197032c147482780b6209c09a5037847e1dbc3c64fff871e15cc37a4fc58ad61bd2745c05f0f510b76255918883871c8c3f7410f8386043c74582531ffe072c16e8fc484a7017412942dd83863a2c02681d503b2416c84c85c923e6425416e91e7035a423418983110aee162408242dd9d16472c02191d120e1070e74581c31ffe0b740e59037007e3f12841c35f074140de16e81c31ffe3a2c0e581d503b23f1482d91ad213133ae2d08cea85bb070c7ff8e8b05ba))) (q (q (ReplayFast.packedGroup 6 0xfb420184091a6634ec2e68af2a5a7076460f52d19f5613a487952cb83ca337a2dbc5b50b6e34cc0218cde963b068c1144af388920f521f0cc5102a2053c1f08b1d15e60092964c4a500dd2bce1d98d37183e013c1d88d331a7e0fbc0198af292e334fc1d98d37076234cc29085190a4e1b3c3668d530972355c27284a5099225c258ec045032a0cac19e82290b56231e2e1862c87c3011401383e11a66307c69f8405118e2c742fa85f30be2340469b8d57009a469e79685e8963b307c6998d3f080a170c30584151a6e013c579c069080a1cac39490eb229a467c2f48d530d92355a463c3e1008a170c8a587931a9e198469d43e1808a0cf4195804304520f842e183c7082e104c69d8d3708ba469c6a743e1983e0f84224863087c334fc69d840b029a08e46664045867a0cac11788c72596352462880451a66307c0208c8d1a7e010c66f82090296148429381e503c2072c1f08d431a5a34047d58f9f0bea355c2748caf077e133452b89d5163a035c1828af287c3307c0218cdf0082146429384bd03ca07846a186cf1a5901169658c511a92231c013852b0a32149c1dc85bb08721164022820919be00fc60f8c8d1a7e12ec2028f25094e28943d38bd70e6201a4027804d009634dc6808caf21e20f8409083be808b146429583b908b24b2c6288d490872231c195833d045e011401f8c8d0772146429392c91a7d011628c852b077211649658c511a92231c013832b067a08bc60f804525a2307c66f81e11a594b4621c85bb25a204dc69f8caf080a012c355914ea5a310e44e952cb8cde4b2c61d52cf829a4b3611c8cd8a59719bc195833d045e4b2c33a8dd2a597077467985c903a2079c0d48d1f1ad617d418383bea59312ec2538b12a58f0ce42938fab258d334e0aa8cd2a58f49f434452c5984e010c60c518785c2461a960cea901714aee025858ca5734ae46794eb1832e3ac2754c151029a02ba463c32b067a08bc295814f0a32054495d8d4918a24b0466f88c708ae11641d88025032e34042d2859d039a3aa46a148c799be08240a78151118e10e469983b1004a065c68092c38396307a960c32b067a08bc95fc14f02a206ac0ca859b0049231e0a78151118a231c01252bda57a071c0ee8c1aa57b33740e88c18a57719bc195833d045e4aec0a781511a3e4af40128195257d4af6195833d045e4aec68f92bd257f071c67952bd8b3606aa95dc14f02a2065c012859b0cde4ae40d58cf2a573077461d406f899201bc8ca527d856206a28e6c07b02b51e6e3c1879a81f303e48e64129824a04a401242b7856e49f295bc1fd04b54ad6210841b0be643ca94fc387023205e293ac571023605ea914c467143f1c8c3ee49bd8ae2046c0be4213870e049c0bc420f84260c641074431a002401c2028e38847326f494f8431047248a493a8a1f0a921c0c9328a22a54f15242c2529f847210c450651ad8a7e46b491c5275830e2832218c239137a10c493a926aa26b03a415f42658692099489a52999c423eec0ec8f72a4fb174c0d75235863e0a8a537c38d04bb1ae42b786f484b309741988258907b03ac39e483986c648d2218c239137a10c441c818315fa20f4297854717622ee42a28bb314de162289ac1f1042129be31286dd00f60d540a484710aca109422087b50f7e1eec3f6874d106e05742519238907b060c57e814914de150403d8565084a188c23b84410f6a499441e87c117761b7c1bd863b0fda1bbc23291d1099e2ed2537c18313fe2ec241cca6f047226f40a48431254e1524950929f15fa2dcc1a78bb925324ad45d9868d23a22ed42b0848d257220e45d8913524f920e65dc8b7317661a341a79239256e20e295cc6dd090a2ec491c9279884a49e295bcbb917661b740a48561091a10943c852b581d6050a94cc53b0a7e2ecc94c8bb0a56712343f652b18df62ee294fc239253e4a9a957c70917d14ab601285ab08594aae07584baa4fb1524048927d10454aa62a491d08937126c3f6527d81ce03ac93e52a7a4ee29ca952c56b25470e3437b4a6f862629ba950c549216d45e604e823f8c8208fa537c30d047226f42188a6f22f24a7e2a49265253b1c2494dc70317d14a6607592978122058a8bcca6f0a924a52537ca6f22f24a565dc926524d945e60c1927694df0bdc2a3854514de2bf45b98bb914e62ec441d8bb294df060c8bc8a6b150e2a0c3468a5114de2a040cf8283210648e2949c383250942c632090b10ddd4a462ff81bea51f1a34150528d86be4932852c56706f61a9c852528b8a924992942c35b061e0e82925c05d03792b9613381f10c4601ec1084a6183e2027411f44b1896220d24ffc4850b1127863bc829e8ebb15bc89e423993c226f421889ff062a05241d2826104f647cc1c183a1064e0d141af835b15ca29841bb81f1250a2f945bc86dd0c42067c91b820d05061d7492587690d760bb40d88238a50b06143838a8694c32d3c0c28a60a46b03a40b051f3a46a2f9e5f4870717cd42562e781aa95cb2c340c28a5093ff27844de8431250e0c5491e928504c209ec2c48471212a121405a81070c62050c06a89ff16162b94747c3770c7e1594212809d23e527fe4ff8e8f14c20ddc0f8863f0aca1094944c09d1d3f08fc8f3846a9d1f188c03d8e9f1d1e02745a84e9f86aa150c3108e9f1bf605743a4876303c2) (ReplayFast.packedGroup 6 0x467c3cf914d0bd237ac3d1910b094a47e46b581d509f6347c2658cbc9a93352461d4cbd821a32f26a4c6031a9236841d98de325e13526018860319b20f6c20e4c5b8ba647da018ccd900fe36dc20b8dd3187600c462d80b703d63522018c07f1b6e33642088da11876013c20b8dd30bbe37141f6814f0a4214642938151259a33cc88d80430baa4b3c64f92f103da01740308d6b18fa32f427391f7099600c46f384bd095225b2967d2cd19e61754021807f1b6e336461d84171ba607b40d682af1ad54b3603f8db719b230ec20b930099b3336496792cd18fa017c97d52cda59e33649668cbd00c64bea966cc3b25fa041c66c809b00ce4b346c392f11da717cc76952fda59e336403292fba5f63682966c14d259a30ec2028dc499b34bf46e9814d1876336411c840f1b894bf603f8db7222636840a68cd904724bee61d83fd1b894bde6f386c91bd54bd623880be9bc7053c0a8819700ca009203fc07f18fa4bec61d8de3257333cc0e581e503c2347c6e992d11ad501fe03f8c5b25ea378c95c52f5816235226f1cc3b1bc6347c03f8c5b08e24bd410e81d11a91378e6f1805d00ca4bec63e52f5807614ac0a5851902a202648e284509bc701fc62d803b032a053c0a88025076636846f1845f18f9378e03f8c5b02a200ec0a78195004a0ecc6d0825308ba378a03fc07925ea31f497b807f25fe347a03fcc3b009a06c401492f518fa07549788d6b00fe017c02d8da1197a01a4394914d05e61b346f5407fa5fa47e464f85c9187600a40a781512236361c21b8cd902aa01a439590eb0e660b7403f8de7040649f297ecc3b19e64bf4980c1e51ba54bfe02e804525db092c97652fda5ea31f403c92fd1a3e0fac02e8052a5fb33cc0e58c3aa5ef4bdc61d52d19f3e17d4290852700ca4b4297dc45f1b414be68fb81ad055e12f297bc40b1b894bd604d807925e711c405d52f19a3e07646e952ef801202ba976c151029a017405752eb9a9e074469152e99a860ffc69b52e7880e103c6bf52e580ca47b2971c5210a4e4b8603286011f624b4296fccf703ca375a96ed2dd1a0207ac68d52dd83a207646a14ba196a62eec1348d0103662e8296cc1e71a0d16360298009183e4b54606805d25b20cac19e858d045e475495e458d983e163496c805325aa303430885ef014e192a96dc017003217bc1f052d9983e19d461b52d798560fec61952d5813602e22f2c6110bf60ccc19c85c30bca455435a82eea58f1ae427249338bf61844290833312654b062fa883ea2a7362c6998d6f05ba49f46f74d3399ee35bc8fc8ca28bcb065c1f0c5c30672149c30885af0d9e1b343444053818234cc2f283e100a6198c6eb4ea983ce359a2f2c05307c2163405c832b067a454c1148053066617941f68fa904ae3aa22f2d09b02a2053c195833d22a608a488d92c100a60f841998ea904ae17d496385e5009e012c65a8fad1bef079c6ad45e580d21ca48a68df71b1635e46bf85e5232a12d46c8810d196537de0348729229a1cac87592d5233e37dc6d452d58e5643ac6e78c9923f2079c6b14df7a33e46546f78df70bca043425a8cc2a58f17d41df814f0a420ccc19c8527029a1b3c3648ded05de13940a1812ca58300a40178c52a57f129c037515380a601148a984830b860cf419992c104ae17d430551538c62011264cc2dd233e3262626c1dd03ce338a463c32b0672451495f803f057916363318c3e80a701143088053118e1632579c02d00523132499d2830c8d163602280531a660f842c68c36856f00fc15b458d8c2207440ee81e71a3633c46b381970bf6173c95f92c7060300442d740539a660f8419e814f06560544114911b25aa014c1808c571b0600a46e081d103ce24cc68d8d671bbe17ec12983bf1f5a31e41628cb900921334034872b0e5243ac34884ed0b1a376c6f68c9a926707440f38d1b1f56359a180c301008a18442908333125b1bd43c4c5ef0c8d0c062f780450c220cac19e82290b9e05440a7911b0a320ce4293814d0d9a1b2425c8301035a0af4579864702821ae435d8134860317bc0ca801122a5014e1f08d33008a1844195833d0452173c96a8151029e446c0ca8c27186e17bc8898c2b18660c0401285af007e303c25380531836016496b8c33185601bc6234053986630ac1df82530d6a3034623805300dd0c066199113185617bc0a8814f2236309c2e7832b0666146429380111266306c1df81ad04a60c1c1488c0d1846014c18086c9073e12e46218393094a24b2180cc23058a30cc6158c47232a1ebc13a8789060124ce0088c331856173c2908527035a4b5c62384e5099209d40e789330622308a96bc6cd039e308a96ac151029e446c1f687a925a630ac61383ef18654b4e96983f3080a365a969cd7907fa35fa8dacc2b07e2309a69fc239198d34ee6158c3f08ba30ba699c67507c12bce0a7814b007e03f22dbc61122a90f861f08d430b6e34b40f68c1e8b6f01141f08d431a7e16dc579814d199a08e40a781511a6600941f08d43032a065c66f81cd1a0134ce1d883b3083916de69f83e11a86148429392d31a023eac6ab8d3b195e13a42db83ed07f60fa469b45b7899a307c2db814f02a2079466f911b007e34cc6468f2521b646d269dc14f0a42149c0a682e185c204d47d884e48567053c0a585190a4e03f415980fa95e7)) (q (ReplayFast.packedGroup 6 0x3666118c33020e0cac19985190672149c607813f01b20bbc3648c43097a0af4254829913e503660838c330a42149c5678c2b09ce132c502400798660ccc28c83390a4e306c06c8c13000e303c0a28c2319ba0bac09f81c9058e01fc06d92c50976129c5014145982630cc60d852106660ce429386cd09d20bd462382cf099a04ec502400781b2304c60d8c330a420ccc19c852702de337436684e905ea311c2f582cf099a001c48692db187e1be431d8ba8800f1b346238c33004e010461380070325036660d80d9028a33740b7c03f00fd0516619814f029a1b348fc8137188e30642f58145058a05bc61382b3000e00dc004812d098a064e36787f5188505be0a7814b00820c1c07d41458a42149c0a690f7025e018c27240d998660cac29083330a320ce42938c0f01b2036c66e8c190d9a1b3c1608c43097a12a414d86f502132e0c37d8b8081b7010c03f40d9981e30cc613800701b21b3c66e807f00121b246118c1b029e0ccc19c814d05da311c09a82c90bd613143d040d9800e30cc60780350752306c0c785c3188616f4276879f0f46206c02886cd188e17ac33e8e930e220a6c3068ce318310146195833919ba0af410f9144800f30cc1f683ef187630aa001c031029e05343ce8003033a173c03f821f007e00ec93e8009004e010c0d48291000e01449628c371866303c62185b50806473c25387a30e76442c40d80d91d26304c33e8c4705ca445409a405180a2042464d8c571bb6360c25385bd1e4a1e8c39d8cd301b504260ec92e7189e322c6938d0d233e129c3d1873b01b6055466440519b82076468b40078062000c2e7821f03520a443ce927d00fe010c01f84bf004e002401d819d04c21484199852705c24bb47d588070df213a40288145000e31e463b8c63190631c49738109233d051665c8cb3190e32dc6628cc30b6a3c94253867d0f61001e02480071b8235fc6e792e70d563262003c007099a377c6c88ca90b6a3c94084c77d01b1001e0a2814b029a001c0c8819311922234456898506aa05bc36f9236800f0424654800718c1042602484bf029a12d464d8ca71922312c97385dd233e12943fa83a900d61e9c56c81090e3d12d60038c5718be314c973919f07b319f46d04007809201ac0038d831b1e4b9c676912900d10146290852709d2009c9628c33181e30246098c0d188e0ea406c84a7018a01ac02884cd0e7225b438740038f3a33cc1ec8c3725da30340018c3305c2304c7d58c47099a148429384e9032e053c0a8814d182e05b44e088b10276009418680410e9e2b3c8da823880071e7467983d9186e4bb46068c3305c2304c0328c2b25ae177c60b8003046a341a1ecc79d19e60b846b583d9096a01946ce805d1b0d12d63ce8cf305c235ac1ec8cf1005a370402585210a4e3eac6ef84e9096a1ca403483ed07fa0fa46ce44b5a29a17a48788d9c85c3053c2908527029a018408682e087b30794679879d07b2002440392df096a4b8c67344b588ba118c00080b518d10f6602581e519de33cc3ce880507b2322401583b1081e14ac29085190a4e378c67485df1e5a12d21ecc5cd076233bc20781970a56053c29085190a4e05440208de3004a33a403085df1956132c25a87af2216320493d83d90892107a402c1e519de103c67985210a4e4b840a6841d1a7d1e763ce8805197a359a402cc23198230da3cec19d0b9e01fc10f803f0076009c02181a90522336405a8805258a303c6048c3718661e7425387a30e76036c0aa8c16900b374c0248c8f1b82360c64d840500d21cc43d38805085e18c2647c04925ce07b46478d591ac61aac3ce4cd999b2002440392ed1a35336666c8c371836075c6114d1b9a3637ac6f38d5f03da36ca6f5cd6f03da375a6f3c4611ba731e40f68c6e9b8b087c3184cdd99ba306460d81c9184536de69181cb19ed346e6178c0d08c230fa679cd1b19e630da6d0c71d1d25361e6c392df08c631e40f28c689b0f17ec12691a29ad732e40f28caa9a93093468f4d079856118c61f85fb2345338e10f862c99b333646a44cdd99c607840ea8cdc99c7341c0e58ce29acf359c0f28ce2997b07b465e4d1b9ad6346c0e58cf09ad707640f28cdc9a93359c0ec8d069a3f118c61f4cf39836073460c4cd983da075468d4cc183c607b460c4cbd986e0784678490f8b9e089c0d5490d829e0544486890f0049327e6328cb508c63302317c5c30c5d30ee2e191ea849717dc325407f843e4252022c5270a3212ec290810709ce345c6888d0d1916132c2538a2e806330ec0188d8719b20fb4022872b21d61ca48a6807f1b423714125841c808b01fc6d0804f0062361c0228cf3006e336463ec3ed00d1092e8cf85e925ed01fe95c80458062361c66c83ed00fe36dc65e8009004e00ec01f80451876327c6a48da1082a37146e9879d0f4e1cc40ec80691a3e01248f6824b18f935266e28cbd1876013c0138cd907da01a465e8cd907b600c420e8d87007e327c2538c3b009e009c1f6872b21d60b746b58de6997b32f46f68cd907da35246e9807f1b6e371420a8da11876013c65e8c9f0062361c2538d6b8d9201bc0874cbd80fe36dc66c8d491ba630ec20a8da10062361c6e285c907da0cac19c8de7233e1e7c8a685e91bd632f40d686cd057932f666c807f1b6e371420a8da118760fb40188d871bce) (ReplayFast.packedGroup 6 0x135a0b7c041096d057e2fc864682131ae490d40d9889218aa061c05b015d027e049862a80d700648ab40538312061c4ce4051830a269a023c411006311247be40038062000c003805125ba027c013805300ca01160038051013e173c0138053001206ac1018045035a0abc96e805d008e03640f58c9b18ae31e4015806b1b3a173c231845f1bae36cc308862b085e112403e92d30e66030a06cc00700a24b7404f802700a601742e780090356080c02281ad055e011c9748d3718da3234628806b08c600ac6a780690c221cac39991c100f9027e04f92cb1a85027e0f581dd19e10146003858d183e30dc01381df1831011602281ed03d634b2022cea91a85001e2e18007032a009c0298019008a17c48b48007004e163404f80511a9e079c6b74051800e009c2c6809f00a60144032810900ba118c06c41099bee34da06ccc6f03ce31b204fc6cd008b0364003802700a600242e181ad0b1a01146ab81e703a235d469492db0bea0c1c04f40d9800e009c2c6805300c2018c02d805125b64bac06c84631a6e074468840d998da07446354057860e0c4c0974045800e009c2c68053008a32bc0f381d1196232b496d806500ba327a022c04506720ccc2fa82f50a4217bc37c80070b86009c0298009035a16342fa8051056247e42f792eb067a0ccc12b85f30a32149c3038311097a49ec96986ed17410116003802700a600248ea85c3035a00642c681950a420ccc28c83390a4e13a402b91f925b60ac437a84bd0d1216bc313883f042a0c1c189809f25d61bb406c805f008a07441678d3709a62ea206cc05300ce105405e409f867a0ccc02e825b037d015e2e18007004e014c00481ad003216340ca833d06660ce429382ef00a201740df825b0c2216bc34d868880a3014496c8d0080a307440ea8d2c804f00ec4874007800e17d40138c1f1832076c6118f9f03b6308c60986cf0d9a310c6238c33107e014433c8c2e80a30fb420a84171856309c02b82f3006e027a013c0070bea14ac29085190a4e009c66f8c4d1f3e32ac02586cf0d9a33bc67d8cfd107e0fb40288415082e33a49648ce480a319e4000402783c207746968051004e0cf41998a1d24ae3eaa013c3330a42014437b8d4f1f3e32bc0c685f5032e170c19c85271aae4b4436785e30dda34dc2778d530d120eac269867d0b7e009a028c5f5032e25c41f04027903e262430685ae800f4af468092c319bd000e0188003000e0364084816f19ba0ccc2908051004e18dc37c81930af6057a0c9c5190a42064c18a85852271064e28c85210b0a0e9a0b7cd17039633ba0afccc703963322084c5c3043e04240a2c59f0c59042610f807f01b600ec41f86310906452a028c0d90d9a3374364807f007e0142013c5210666009c308892c804f036400385c31a4636dc6e58df30396075403f821f01b635bc69980270352362c93e8291080a37bc1ec915281b3001c2958519258203640b78109028a0ecc20984151bc64b446b781e119ee00ec2298dc4821305bc06c80070d4a1b34364810900fe087c00488c6828b03640b78da52582088c6e5852b25da1464290852718fe0fb4003814515e6057a0b7c5f5100e093400c80610bca06fa0afc049234e37ca0a2d2c107da4bb429585210a32149c03f803f01b600248c98c7f1b9636946f98ca31b16012495f40d981b2170c2fa92c107da4bb4003814500fe087c01f803b01b6002401381a9077e3714183842f2296231c20a86c902be321463b8c7518e2318c2f184c90f41057e024846300d2365c6498d790e56129c7b641458bea4bb400381450d9a05bc032815f159d05be29585210a32149c0c94145a5824bb429585210a32149c0a28c6902de31a420a84610001051629085f525824bb40038527029a07840a283b300ca2b3c20a90f31bc613a4090918718de11846af4145800e078497682b31f3e0512159c5270a42139400381e1066618dc37c80d925da05141598d971b5a32d426686ed17520c3451c42b3800e4bb496083ed03c2051436780d908c632146328c830dda19f435842238296054411180b7083600f4227809881b317d49768007058a2b3c1df81bf0012093403f80d902120acc64284631b590ace00385f5058a06fc12683bf001201fc06c81090a42149c56792ed0a5614643668193828a0784634816f88c633a20a2cc6f08c6356a084ccf71be607843668d6e81b34bb429082c5159e17d40df824d077e002403f804725820fb400383330d4a1be406c8dcb19ee36942f4802d1e5903662fa82c5077e01840238acf0dda148429384e7028a0b2c06c8d5b0d9e18e4084414598ca118c65a41098bc603646cb8da919ce133433e818d0b7e261c40f40d989a630142318707228e31da003c00725da17d460680d902120b1456783bf18564b6c68f410981b21b3462380070d9e310c33e85211f3e304c29384e925820fb4976810900ca4b6c6158c3f0dda1ac206cc00725824bb460685210a4e03646098061021a464c61f810909ca10542308c2e821330342fa90f3232630fc2318c2a81b3001c2fa92ed181a0364162814481b3001c2fa92ed181a03640848145959e06fc6a48c2a821305bc60c8107184630cc0a7832b02960ccc19c82ef0d921aec62182bb052e05140818041184e12940844145800e4b0428c85270972104c20b89331a75)))) (q (q (q (ReplayFast.packedGroup 6 0x48026dbc1470292291a04ac54f01ce0252699cd33171505a60b48ded0451341e1ba8d06985f0bec6174db38c7a07c491042a1868e0a826d6c4cd02e5025604a81629b53390472183fb1c791a162fe86848e2f07c41a787169b4b0d7c8dd4da186a61ba214ac75f0e2e0a54106429383e20d5c36e875f0e2e0a4c61d4d9d95b22fcc3118b2a95b3187c56c4d9785f222c26c8c10b1de51e6e17c879a8baf1a742eb4d8f845218446c5c5cf0c5524360ce890c9b0f1ae48c54d8386ba48726bfc3511a8643646a9428d851a0bb214fc283053d35e625d84bd0d3a0f526bac5a50b56191a683c55f1a0d35be31d863f16d535ae14582ee93c30d741d1432393c20c8a6b3cf99049e466a656c5f30b5d20ce19382ee8b7f491461585be89270df435d8832892306c404d825484a3124c248828e80e709440394333a53e046465683329ac707dc863803b845600ec6afc5c903590c7634c90ee8483090c77c423d84820c7411e4d5b8d82048426192e509d535662e4822c9aaf1a2c36a45d78796175a3cdc79b0f91354e06b928e9a9f1a7434c87b08f371e6c1cc4d498d3a1b6a6a1c3510a7a035c0ac479d86e61e7237cd29124b21be269fc04323911d1e3a38779053934ee085856105aa496c0b94d379a6e2dbc17f8b949a6f0bec17e8b749a671bec5c64d318d3a16ba34bc51d08a51a4e1db83b10971163e34b858f0d2534b61a4820c8f63190c3d84d2987ba3d6a676c36319d9349e31d8f6699db03a4676883898cb319450a4d23988a1b9c61e4d1f849a448a043c1fd010e42d268dc5cb0c59345e03082589a23496c16841ab8572339c0d54d0d8b9e18b2683c6a70ddd204e3b388129a03049c091802499fb33ec030825499f7096c12a8cf78bf60efa679c54b223108067068e05039a380a039c073040133c60d98ed899df06c41754ced99ce3bc415c4c5f8d16317a674c3892505339e15c85d3057933960318130930b07c44c24ce38d8a300266ec53f0c3e1ba266cc2bb0b9e2bca669c563216108466158210998f173c86b4cc58e122da2661c55d0f821f5c660c46b0a16136265ec709165532e63848ade847f0de411f4cb7870242aa65ac54b08a1261631f898499672cac658c6fb1659082e615820a995f078c7e74c7f98fe2da2656cc8505dd32ae1bb837915c132a67138e1103c638c2653c5250a2e12ea651c7490ec6083a63bcc771c0e3ce40ec8f4e9937326c7c092611c85326e64d81d903ca3da264fc11d2385326e70981cd1c4932662fd86489927079c0f581d11fbd32461ac90b8991f39243738e44991b05f402d90aa9917322461281e9187132266108d3103da351a643c337045132162ff805d0381320e24b852c99031a9436a4c7f8df62daa63ccc7903c207547934c799c0a07247014c7798ee075c0ea8e0c98ef3cf40f68e0498eb1b9c72c4c71850a1aec1764c6fa4b24a443794c6da0524094329902698d71aec7ff4c69a5223e2c0de806109d51ad61428c3f0e961b8c35a4c6585fa281a60dc573071e306a62bcc5717551ad6142874b070a1b9435a4c638d4203c415f4c618c6e448a62fc19d0575306660c839898af06cc5b44c538d3e1b6a628c42507ba064a627c5130a461162626c19b1405312e08382ee988f144493f4c438dca07ec1a14c3f86c2069434f82ba8553045c1544c3b8c4207c410640d38222034a61bc10b0ac20e648548172815b053c14390ba815702b40554c339d72492c7e34c2f83663ce2615c7630e91309e04d8180984701840e048018ae6200260fc0e301e60092446c54b11190f6624683d88e9f1a2c3a74c1b8ffe01748cc4c198f2e305e85390bc982716543544c0f83663f1a606c1b305fa3f1a4b6c33706520cf44b64c09946a042c4e14ba9866e0ca415d40ab815600925d0c41f089210725c1c17d218604c259dc53b0dd12bce15d82bd007e06aa56cc621162d1a6e144869b22652a2e29f854315151c4e35c871294070a1c01249f38d3e1b4a4e0c3612176432414485ae930b42f41bb922a92e3095c487825a92db43248df8342926700ec8ea48c986da2322496c05d1f55243e02e83be921b07bc11848c986d62cea35fc6bf0581231e1a190c903f616ba458d0a9073122b600d8130911b0f1422848179ffe092c7cc42a5854a0d0a402c573071e1be23d8c6450b5d03962a680e48f5f1c245c547a1807646ca3cec10b0ac205ca3bec0f1097d1d3e1e284be8d6b16bc35a81bb05d91afe19b82308d6b1ad435f85ae8e771e543b2473986e64862399c405221d0ed61da92ac88670e0421943e18aaa0f82395c48f255500d601a91ce8e530d542df42f386b20bca38fc5d324f91c3e202919e85bb00d416e421b8bf2086a358c35724711aae1b28f52844b00ec1124689870220a233cc35f02c905be2e8816e8c1b010c8e243e980ca0fa22f2c04321f517761c089bc8b7f15048e6459f8a8243148e6458d8ada16121f3cf7d07ce08a2072d09f02ce01b4072452b8ad60e2437a44ef8d4212f225bc08f107112d6048883c889f1aec17743e189e243021ecc4250a72143a19cc5110a361a84933433382320e1c175431ba15608e217ac361242e0aea179c54302b50b8635c86d485b3153c0b342d78aca1bd437883690c6e48bc0ba42b38d6e205a0c0c38f0301088e16c831b05ad064e2ae848d2452) (ReplayFast.packedGroup 6 0x414e2a284b89c530504271810d1c2e07247144e579caa195472b4fb79cba38b41f783e91cd13dce0e48e2c9ceb38ec1f78e3c9c57392c1f78e4c9c5338ac1f78e289ce7035425f46499c3a39ec86c81c90caa38bc73e824d0c910a5e8d38297161e39cc1d2827b16a246b45bd8a211ee6188c5ed90e3231a32d45438be522d2051c36086b9173e0dd45f44e73a34e2c3c1388e7321b10a5e14b91a7074a39ce8d6827b0c96399c739863f20a6078473e4e7395da067c5994e679f6a19547db44f7800239d40f09048852f469c14b89d909ee399c51d918d192228ac518862307763e6a733c4f50e0228dc35c8a3e89ef067c8d689f8852f469c1d291ad1ee605042718f971c2e13dc57b8e6707de39cc14b8e4c9ccf399c14b8e4a89ef188c0cf8b7f231a32d45c584f71701385e70b83ef1c3146fe27181409f3b1b9c7338f9d03c2410a8dac27b07493e5e20283fd207207847cb51b1a36246cc0e48c74a3671b9c71151b18dce399c71b83ef07d239ca291c5230a2a12e282cc54523a612e27b9c141021a3b267648e211caa07247194ec99d9207840ea8f729d933e440e58fe09d53079c0f08f82963f171c2e185c90c121b3436491b5163e4162658c0d71d512c7e76491b50b8e170c2e486090d9a1b2431091b1231a0e9465a8707163e2c342798b250d7232c265ac54b0972148c65a80b708b13a3637386551cb2388c74681c9049a38da764d1b50b8e172430485970d9a1b242f891bf0c3e188476483a504fa274a8d3c27d23653b26310861f1d92188430f83a504fa367458584f5162a1ae437d8b1a9d9348f42c48c91234e09f413d80b50c962c4c5788ae70d1218fc3468a9f013a3b228dfd1b50b8e170c2e486090d9a1b2482cc03720b23e6c7e18707080a00bc70d505983c200b48209059080a1c1c70d40379d12398c7108e550e0e00dc0e48e331c360fbc73791bb87d21b045674e1b894a386a8dac5c30b921b3436491bb1cff46d473f51bb8b86172436686c91f7346e47dc81e11cfd3ee63738fb8a3731b9c82a51b59f6a078482851b386ba48528d8c09304fa08b28d6c35b222a0e8273fce7b0dce39fa8d3d115250932462a28c908f8f1f1c2bf518d890a16062a3918d0b01324625c851b0b091abe64886af02e5467e1c686f2a33317cc1f1519386a2056202ec05d224143c6878840707fe40428c3c1a7035200242ca83be98e30c1c6384f2d86e63cb28b5c35f22d5034e07080d2951714d454544338a8a163219ec35d0865086e031821a86570cf4001861d065608ba82dc371244113461bd84d095630d3c558469386ca494207cc6a10d2603e48dc905b097d0aee15d90cb05711cde0908736a2d345a45f184f117bd45a627a84f717ed318e1898c62a2b3004c0048098850f037c1434e3f9c7e072c7e5515781aa04e28a9c6010b5d452e5e384f1179944ce01e83d4a2530434272511b9c960fc472650f1a02a0fcc80e503fa07e0fcc82346bf8d7e0f4a72fd0651cbe43c473c4e319c6239e40e98e2ea233390c71d83f11c79445619783250575443e0748142a1f7071c0ee8e2c9917065487d42a599360a946a38c2103b23412644cc8b191143061ad91589917322c0f381eb1ad1324e64990c0a1df0d2c0ad5065a1de41941f99076a1f7066411550f7a1de397c878c3f11cd543be1ff840720b943668038e4103c23dfa143c495050d3fbe2e285c9057538c60e881eb1fdd1afe02186be8b3f0d54137859e9927324c71881d303d2389a718cc931c62073c72950c38626050a842c08d00490a1e14391d69f1f20141c784e302f9231e1b088c69ee32e5c3ce8bcc8d8741cc84283ff1ce9014e1348c9a80a3014c028805313750aae2e683d0851b0e24361828c81eb03d40b942a585560a9270fc6e1050a46c2157c13b055e0502654ce1f1f1e3dc40e681e519513e3e70f81ed03ae32a27b8ce1503b23daa70fce1f1ee207240f08ca89ee33f7c0e58e529c3f3e3c7b881d51c3d1afe1b0803d00821afa860d0c11f8e3f3c0f68e24a183430472181d71c7143060ec81d5201142e629a853317813f361b1814b14074324501834285b3024416c42d386d60b4a782cfcd058e3c12858c371248d42a629a85330a622fb27d5c55509a922b600988ac9edb18941ab91ac9ecf15343554f5b9a861abc3ce4f53802a0024081417186ee05240b84f2d8ac2042c0bb4d318d3234c2651c07b0c46328c3944f25864a1bd22dfc07b0c4616fa3c6c28303e234243c64eb984c63ae26d9c75f04190dd61ba8271069e1b7c6d94ef384fa43b2778c271249d3ae60f8823a9d53067c1388ed09d271da43bf923e9c2318347728e05a2ee1152701c0ef028508de18483a4842f085c6d24171a14e1dfc3c58171046e0b426ffc2830e2d37de0cf8b749be7067c77b4def823a06e41784deb9e123b9477b4de7a2ee46240b04de38b86172c3694c099812281a6efc5c321ad1cae2a6872a9bb70b9c1a14dd78e12262a343c38f18d6097409842e785ce1a1a3cdc36b0f35085e7ff835f22d60e3c2b9817d05ca32348cd8f9902961b84343834300e6085c0b0825d2239374e34680d71bfd27861c189e08d5317bc354430198b6174c1804dcf8e1224ea055c0ab04951a1e067828f8d0e0a3a6b3cd672479372e1418d3b86e634ea6e2c6670dce40ba6e0c3510a7a)) (q (ReplayFast.packedGroup 6 0x11c3fc8b1f045d200e4018403080e30d2401c803192306542e48c909b37103c6cd4e0b8c020194703c421221137e633b8d389b031b9437183b322a5358e37086469a1b19dc32e8d5081b31b9433b866b1862036461e44f78dca1b8427b4cad995a367a401c8031871192624c806e844f138c6a385f91bb2343462c82270c91343627185f91bb2351c19f832d00f208bc02386651b6932d632a8dd8995b0ff46e14c918dca1b8c1d98cac991f093c3264c75963e3102621c63b16a530fe3298d70975310e48a749858dca26125b9c6e50dc2057a5b8c3fb18692c7e3728653187a261610f8d0c900710146e1471d8e3a30d46cd83f31b011c7638e8c2907fa35ea38ec3ef080a30b2028c05110051b0632f8dba8ca31af427246498cb237522c0cd5d00b2342a27dcd1500b2364a27bc5f90ca1138e37286e3032a0ec42ea85ae89bf03f4942810288ff0d7c0b04431840207940ec8f2682e30dbc1a38283073205c43cb4297813a2612016c02d052d10061c186f4878715b41c0817c85eb0d8485d8c430c950bae26f921a852f17c43054209843a18320d0c02900d1042626584fa81571f6c26e4037805a171c2e185c90c121b3436480ab02123e740d08405006e46c48d986c103b6072464786e71d1a31a471b41a19f7239fa084c6c90d9a18242e485c30b8e02ac72c802d2086101463a8036815700b414b85c70b92182436680ab02120f0c2718141142d04260848261015600b414b85c70b86172430486cd0d9217c40d0820905d61aec5cb82fb16ee0afc06a86b9179a285c89a8a7d0d762e5c17d8b7718c62f1c246853d0d4a02d40a0919b020e04345648c790ac2061426c8bd10fb246343e78bc1077612ba175c5970c9207848688e668413285c7258e28834302ac01682970b8e170c2e486090d9a08240d084f6841311fc23e8bd1231a2f020d0c00103c2072472e8fb71c5a0fbc3608acf1cd10426055802d052e171c2e185c90c121b343648109086209c41358b0716920bd411681f71ac6024c1928bc108fa2ea41e180b321fa0952084c0ab005a0a5c2e385c30b92182436686c9021209c413581e703b62c1c5a482f51ac62ddc17d8b970d820bac70b8e1c821302ac01682970b8e170c2e486cd0d9243640848b0705ea2ddc17d8b970d822f3427984f5178e32445e841098b92171c01686cd21b204242e385c90d92384c20081a0821307842028f78815700b42e386cd04ea02ac084820908620bf457d86bb0e062cba104c10904ea00b42e386cd0862170c08486c90b921b3417a82ff05fa2dc435d87030e390426055802d0b8e170c2e486090d9a1b2410481090e1a2c7c1e18ba908fa16048ec8bf28b03160482c8bed04f22dcc9728ec8975313dc81d84051c9d2dce3368b7309ed2c7e17f82fd163e160482c8ba90e061c7435d86b917462e9c23e84f309ed2ea65c08c3f17492c7e5c58c3f1755042636486cd0c1217242e185c7005a02ac104870302120f0c17f82fd0e3a1aec5b88ba906c202dc11841098e0604242718141147d1c7617f82fd171e30fc5d7458f9e523ce40e58e0687870f0c2c7903d07e639422c7cf971c550f0e8229039080a3932104c3c304122c8465a8c9109110826104918d16320eec3818b2f0d761ae457d8b2724360bf41ee903887871c342c48b2a84131c3459540ab84ea00b414b85c70b86172436686c9040602ac10481a104fe1c74311858f0e1a0f0a38ecec9049a1c748288f111cad1c760f083951c1d163e8c68c9117d90f0e5fd8cb517e5068601685c70b8617242d886cd0d9206848058ea91c8906860d0819f0c4610c40f08e3b1c920f0c38e858e841309d41048b1f1ef210147094b1f84fe2c7c7cd84051c412c7e32a8b1f1f12101470a4b1f872a31e41268f3484133e341ca8f2e815700b42e385c90d9a1b240558e1b072a3cac7978405094a388a055c6c90d9a170c2e3802d04ea02ac0f083951c1608247a184a51e99100671d84a51c91082620080b71bf208247074401963e10042528f5e963f3d5c3368e5c815702ac74e8b1f16e619b42009040963f3a6c1048b1f1e2310148204e9da01a12948004e9b816e3a6c2028b1e96e7413c252903a8157414480382090cda3a7405b9048805b0a5c3048b73177218245b9802d0e062e7c35d8be8805b1b2436686090b92171c5b980ab0e1a4a6c5f282ff0d7249945f2854517be386c5f1856b005a041c0858ad3071e05f2055c5970b3a166c381870d17d21aec5cf8b7b05fa1ae415f911517ca2f8c2b586f719222f7c51080df01da386c016810b01562b4a70dcf951f1212947c6402d9e2a3c4458f81cb005a04347f28e1b1fb13c4678884a51e393c5678a810d1fba072c7284b73852e172430486cd0d9217c48d687090b2e2dcc35287070df62edc5dd86bb0d722e445da82fb050646fc8dcd1b91f3146fe11c8d3b157d46b62cb82bf01aa1c248d68b910e0e1bec5db8bbb0d722ed48e091bf14e64a8450651c1a22a1bec5dd8707176e15ac8dc86f6a37f08e455f83730216158435740ab8156466a8dcd1ff0c9546b635d926c987f0a1461f4f9d9f3a3e6c0f08e62a34f151c8e851698a8e4992821d0430dce410272cd1b920a10bae192832709c60fa41754e4ba37e3e5a58fce4b094a396214bc5f10d921b342cb86090b92170c2e38b1f052d) (ReplayFast.packedGroup 6 0x7446894209930a34e42e78209185a074468984831f51089e3c48da683a70654648815f1baa173c4c28d811a8e34740e88c3882bf1b94370815f03a626146c48de50bb6261461e802f000a1b94371819500ba07646908601159e3eb418082c505c632fc6f4810f1b9213343fa41d3832a074c6c085cf0d1d074e0e98d0503b2089a0e9c1d310050876372802709de08746b080351b26324421c8db4843b00d46c98c911b6a087468a80650ca636ec403865c843b00d46c984511b7a35f422b8c911b6a1b84329821c88af32446da85e1031e16d41d483b3000a1b9429486e30682147c28b81950d0a03e42d78dbf192e17e433e82dd0b2236ea228c0351b2632446da83b30dca1b8c0ca85d30b5e17e4228443983da30c210ed0d11b7500d601a802708ae087421c8db488a3194c6dd44398dca1b8421c8d3d0e6a36e43298dbb08a234540ec8c30887307ac618421d806a009c2e482090b92115c38e803507b6001437286e3032a36e421c85af0be217d46df8d1509f613b462a8933043a34f40e88c3089db16ec276879f229a46546d8443988ae00d46dc86471b761c742e480270dc21ccc3d08c55087218ec4b5473388ae00d46dc86471b76196469e46478dca17bc6b144578dca1b8439987890e6600d401383c108ae375432386711a8d191e3708c8f0f45115e399864708ae00d401383c10cd234840ec8c3c8c8f1ccc3d386e5067e0cd437086470c9a17ec12a47a784a61e9c682880383d630723d3c1d903a630823d1c45f18f51cce22e80350e3a009c1e08de50e6637643d186711aa11e8e2e483c11bca16ec00287a118ba00cc27687a70e62310402780688e67117401a8027078219a46f2471d806a009c37287331b0a172438e87331b0a00d46be86e50dc2195c3c48d8c8e6b1b942e7821f0c651cce01a8d7d08ba117c6c68c7304a6343c0ec8c288e3b18ac6c4465d8cd634f2277cd8b1b7113b60198ba887831b946c5410988ba379201ac3c1006a0f6c00286e3083a13b46c28c39009e04242e98ded194e32743518733094e0ac409f806f1ad237840ea810d1a39042601a84ed1b0a30e41e083db083a001428b852509723774252870f17be1e7c3d1914d221617a40848de11976043468e81d11a8e26143738dd489db13b461481d903d6343c69a8457130a36343298d8889db13b401a86e309de197438cc5d31bda0ac465386a28cbb00d41e083db083a001437185170a4a12e432e861d0b9e261438c8c45044e12940e9894d183a16dc32f8c408e331b840f58d55094a2f7c37d8be08cbb0f042928517097200d41ed841d000a197438c8c4503d6355238cc68f094a1b9c5ef468f987a07ac6a6465d8782149428b84b9006a0f6c20e80050dc2199c6f48c3d094a07645f08d2108ae18ec6f244ef991230944c281d900ba342c32984571ae113b62ef803507820f6c20e80050a52145c17b81ed03ae07a46448c29183a089c4c284ed0ba637b43d08ca71822116460584a708722f5a276cc2905ee31142528719182a043436b4463a1ce15fa1e0c0350782370a22bc6e50dc211461268c98878319d43338d41130a3722113cc3d130a308207cc03f234101766b681ed187900d637286e30a2e06542e4822700ba120c10486070b5e01ac00f80111abe03e401a86e10dca191c6e681950dc60f042d74035832a1b8c37285c90b5e007c03585170022357c07c86e10c8e00d42288457078318ec1e044579b1a3794252895b0c3e25e2228c4511bea1b246f8445188a21b2432a8de888a31954087403587b6147c37085250d4a132427280350c76262201ac0051b1a37346f28df5005e16ec2f487ab21d613b401a8df11bda32921e0c6e112d6266c4be861f1b12372425384a5194237b46f4405d8b92463c11383c1016a44ac2fa805d04af35440e88d2480bb0cfc1e080b50b92463c19a912b0bea095c11380050dc2017431f845080bb333c02e81d11995114611c80a918850f0628f85c9231e0cd4002831b19b6118c6334227844e261437286e10f121142113cc3d185216ec1138c451852172437286e30a2e14940ca83c1189217c42d784b9186a348c25289788783311461480050cfa0f0460891f919010f0662282dd09561e8c40d8d230d1d089e61480051bda304461a86c9189213241e042098dca18aa002c20908ae138c2f885f51a7e0fb476380050a3e0cd419d8525044e47e407882ed09ca13bc32e8c4907fa374232ec65d186a309460e84c90592281232ec3fd1aca075468c44ef985a344c0ea8d5c88af001438e44519882198c61040278a52145c229802708a1089e28b852509dd08261048005195a30e2104c00504122dc4616420987fe366a014c0471ef9001632e880319220fb40ca8b1f1b0a175469f8f7d1b02347403e80db008e375400285b90052377203ecc91044e1832023c5290a2e036c1048456800b2c7c64888031b0a138c2fc8dd90a3e0ecc0ca85170dca14a41a085d50d0a37846c08d1d0bb2183410183ed1d8e3df469f80470ff2375462c860f005200146ee4029856207546b440058052063c24c842f052219f434a881510321c4439a800500f92c7e401840f163e138c2fc865b1b992c7e5b98d8d0ca6197c6c489851a6919764018c2909c617e462083ed192230e432e8c3109c617e4620860d0baa324461c833f065a))) (q (q (ReplayFast.packedGroup 6 0x31c2158d19b1f3202a432542578e0e24ea0f5c58903d6168c2cd8256854b14842c24257890e182a113c27721bd0876845908108be3b120f5c1eb07660ec410e84870831087603789230e122552104c6a30db507ae0f583a5041216220f5c1eb0b110826037848704c202d413d827d0d12236c46188a704720a5a0f5c487062a01bc43141d3870247920e7c56d254d068680983f32035063e83283fd081e101482f415f87de0fec73040db81b604264c786fb1329036e3808707133501f64b1861f131d01762b7805c80df0ec41f685a30b3601bc03e83ef07f60ff43058e6081b3100c736407d876601f41d8806f07da166c2d18e5b0806182c736407d80de0ec41d983ed0b46166c20784050c16417a037c3b107660fb42d1859b00de182c832406f87660ec487b8e7907da168c2cd860a80d70e2c855405d87660edc963404786b60e8a01ac6110c2a096a018d0f1223100a60148ecb094a3b3a014c4a9094e3d62013c1df003e078c802401fa096076c8114005803e009c01880291ac2001424c8215008e34f401a81e91b6900d60188027003e001424c8215008e34f40148d6109c617d40e78d14800b00c40138db1003e138c00280351b6a32442f885f500b900d601880271b62007c2718005006a36ec2fc85fb0bee01766c984fb00de36fa01ac027006200a46b0803503d234f201ac0270062007c06d86531b7100a601380311b62007c69f829109c6175400285170a4a0ac407c8dbd097a325c10a84a9008e34f401a8db50b661b042fc85fb0bee364c27d80291b7d00d600f8d3f0562175407c85170a4a12f4763860709c500c601a801f1a7e00c422486a1042900d601a805d003e34fc018860d0baa0ec4372833f0dc60cb43508215089608bc0f681d7183a455463a403580ba007c69f80310562138c2ea8195006a01ac6488d811872075468e406b985a115c6cf403580ba00d400f84e3000a01ac7638215082e112c61c8c59009e01f468e85ff1bc217a43d98731034101f60ea8c3880d7007c69f86a10061017601a801f1a7e00c415884e3000a309402e8d69192217c42fa841708ae35dc2c086491d8d017600f8d3f00620ac402e8d5d08221a84763405d8062007c69f82b1184a00d42ea83b1000a1b94371804f00d635dc0378499042a07642248d0b00ba455461f406b8062007c69f82b109c617fc0ec8d0a806b007c69f80310d42007c69f8031056235947638417186a07b46e14031803e175428b8525006203e425e8ec709060852018c01f006200d47634031803e00c401ac4170db500c636d801f0062126427185d9000a32442f785f10bea00d46128d5d1ada35946b88d771a160eac30785e9031e1eac6b985b90cfa1e9201ac33b066a17c42fa82ed006a147c29284e5183a31246168c35059213245cd40358bea17c422b81d5009e34640378d2a805319f48ca915d0d29009e035801f004e03640148035192201f406d8dd4806b007c2718da31b3e036c2fa82e31a7100a600f802700d600a46d180db1bf100a60148471003e00d402381eb0429036600f802700d6138c61e8c2d01b632442fc8d0d187100a60148027003e138c06c807d1b3e34e42f786651b4d036601480271bf200d600f84e30bf23432014c02700d6007c06d8da3187a35b464881ed1ba9009e0358471003e138c1ed80270052036c08485ef083d009e372801f07621b8c2ea802722aa138c2fa8d0d0069009e00f84e30baa009c61080d90cca30e42f78c40804f009c33b866504ae007c27185ef03a5009e00f84e31a7e009c0af8d46804f17bc013406b80d6082400f806b09c632442f78c2d08ba3102035c01f09c619a403586710cae351c2f78d5080d711c400f84e30052011c10a81eb0cae087420f85f900d508762f785f51ae2075469241eb803e175402185170a4a4be20afc33f06820cd464481eb054901ae33486571bb100d622e8dd8804f11746a8401f803e11c401a8c911c1601ac01a8c91004e007c0af86691a8e074e0e88d1c82bf01ac01a8c91004e007c002819502be361468e802f0b7610d40c7914f0f3e07546b483011bba089c6ec821d0bce074a113c3b30dca1b8c37085f921a216ba10ecc7b08c237620e9cd850b760ea4238805f03a6376430787110cfa37842fe8e0683a7093c27b415f843a01ae0e98035806a007c16e866d1b45009e01a806b1922057c69c801f08e2009c33883c11b45057e03580351922007c23880270dca1b8439a8da30cae089a035c01f006a01ac6cf82dd0cd2368a035c06b02be30e216ec01f08e2009c1e0406b8766007c23880270dca1b8c28b8525032a01ac10e8d851bb210d42fc85af0ba637746e184b9094a370c238851f0a2e33542c1857917d50876334801e841319a461c406b8cae007e01a8439003e30e46488c2c803f10e410e8209006a001437286e30a2e14940ca84511af6367c1d485bb0b92007c8fc8301192a13046d582dd09561e7c03585af0dce25e2035c5d90bde17c42fa8da71b5e344c307867d031e1c4200fc03509da181c01a8d5d032a1b8c37285c90b5e00448ea8023003e01ac01a81e703aa34e468982791d6113b689584579aba17d40ea8d1288a308741048c9108722dcc65a4439843a199c10443018dc61c62104c03503a6368c61682091b3e261469c86e50dc2197c6d3873f05c7) (ReplayFast.packedGroup 6 0x21da424ce3903963f1a080c98b0c42233207dc1dd038e38da014c029103216742d680fb0d46003c010810110aa21a443b868d032e0654431854722e221246e980d71dae072c76f486390ee16ac2ce8197032a18ac432861f1ffa3f0c0e58e8881f7005c40c8a450b4a47f4879856d0b1215149328875005216ac2ce800f004219944318485047203ec3058d7507aa18ac86e818f016e00c433786631d0d21d62d2859d032e0654332860b0401218e332859d001e15148fe85890a3612141ea84ba905718ac118409f9916027c114481980522174384802910ed205628e888c8f8f16ac2d286f50f8e1bc23d2c7a50f571c243d544318a8e4902100c43104023cf40e58f30902313cc0c94803912a188444040298cca00a440a8811062a23b42d2859d001e005c2d6860b123e181440c856b24ca4a2c8fe91651006220c88486a31252063c6e948198b5616744a28819090a35d4492862b0c76187c84b4819923e25146ba863b08f24222408c5a50b3a065c0ca88109007003c0108802902b16942ce8197032a24f418a88118b12121c404c60b195100a62ce8197001e00842d6870911fa00a491391ff122e239440491650a8a152435189750206225406b81b31dba3b7c2528eda805323f42ce800f004216b445a880922ca15142a486a312ea040c44a80d7030600a2404d2650f55200e2a2854902051fd631f86b48fcf0a0c6bf47c7871a192a3d8c70911291eae38189968f4f241438489168f4b24f437d89448f4705242b287a28987048426147a3884a47ba3d0c56f1b0d11862308f3a8f3f0be46e5478988ee490a2c8c34704ea0bfc1cc425b84b6164412a477d82be396a39fc4391efa318a360c01300121b0239ac6dd0a761e3a399c56d10411c761c588288e330f742364711982e1d0a372c38b015205e2371c6b70c8a467a360c56d055202940bd46b5813a3b12347c0a100211a161af8549213a1a1484f40e5a15632340724685878600e43444295852a368233bc3dd09ad19c62b584008cd30eec21d4665890e1622164c56b0c990b1e16582c71fad01b678782c91dfd00e60368039002119768558657864a059a295c6bb0a55194e2f7883e8ca3017c1f2464988aa179400046478d764492317c48d0aaa135a307c569091e19422f8c81123f917a6089811d09bd03d62ad80f50afd004600890708bcf004446345e1802231322edc0111c0517660088a028b7f00447e645bb8022307a2dcc0111a6116de0088d008553004415445b380221ec22d7c0111a9d16a600889c08b4700444b6459b80221ad2072c01101c90ace00882b28b2300442db4129802204a2077c01101dd163e008926e8b0700448aa4581802216ba012c011004915e62b786b90de114a629486210c3e2bc2294cb7f0c462bda28fc04f07fa451a1d8c3b113ad145e31f8c4289f70d6403d8acc89ef010c30691db239113be2f880370c15138e0cf820e89bf00440429084876f0044044882a876700348c2428d80220a343d843b1936e06144cf439d860a477a1c9c0a9253d0c0e3e887b885c707dc13c825a83d715ac37840db86fa036a0f3c08f0451036e18187e680fb01f47c18f9103ce388203ec07d1caa0774805407d9d52076c722406b901201ac0ed81df038e3f7a035c06b039232ba008c1eb00fa00440f580da85630e0c3794257800243ec71f41d187263d420d6cf6b1eee074470a406b9f8e0734804405d815201aa011c3550b7d00661af839c80230044383887a80230ac4008805d0b52168c0118019062a0e9413d81410c96138a008c011056213ba037c7c71a85004612b806f00221c344a0401189320b8c01180110706137c1db406f84ae166c00883b112f210e40d6870d12820c5412b806f12aa0ecc00c83b1247a107413d912106010b8e276870d05c513be38388b9030e2502276c3832519138e891813489530f7423244a18c6e1192013c38f04b9007e013801e88c3072c000441987120c2c35d883324590b961c4857302fa3ffc17283a4821342f4212809d08ea48ba03ec0190b46106449d810911260d7c9048875211a43e448a923d083224ec13d88e30212224c1af85a90b46166c325863f05b218ac03e845d83663fea21cc6a10ef90ac62d485a305610cee21c903f1ca507060d98f3e835f11dc912402980523b32084c1530676168c01180190022042422e88e3035e118418a830b01f6070448a826b19e111860d7839b04c21174471810911f60d440a98147067616a42d1859b08c106be0d7898e88c3008c008864b0c7e09f40d688d1033e07c467c8ed520b603ec8468914835f0e9413e845d021216a42d1859b0032004446881af038218b43108ec888bf02a48cd445d84f60e9418a8874821321d4942838302110cd61ad833486770cec43a42bd86b60af222bc38f137911462a79296889f0a141c4844e8873446c1ff8407207110d67c28f7503a2388a0d5c35b061e4a141d2832f04fa06aa20cc709131d105e250843a878303541dbc31502850cee19d898e86830e04942433b81aa050c18a8dce857b0a1418182bc866b0e0450d42e39282095e0f5870904ae0b8c148859b00220c5419a81ad0e0e07ac2d483b307620e9420d841d04fa120c31788d115b2067c799433583d601bc3838950860331e42c742e38e1207ac383893b11f64a4c06d42dd8712)) (q (ReplayFast.packedGroup 6 0x1da160c0dd03350ae622482aa856707f403b42ad855a39440e58f8c855b07240ea8e1c85533dbc0f08fdc854b00fc6af428d871a09e4869423f8fd220920a7c5cb0c260092007c00f029d088600782208073003c01c41e7801e1b020e7c00f0bd1039600780e4835b003c342419b801e0eda0ccc00f09bd065e007828c8023003c0084195801e176a095c00f0b7504a600785b88203003c2db40fb801e0aa207bc00f0b6503be00785ae813f003c2cd406d801e0aca02bc00f0251015600780ee8053003c2c74025801e1602010c00f004900760b08163064a005e288817c801f040404f8863001e015401085a50b3a16b40cd80290f4a1b841c68271054a179c45f400f80aa218c014832d0f56003c0cc8017003a1b841c685be80ab00840808199032a01541378269117a23940f3870b10e90156010826b11ad00863d287b101f6218c014831310da00842d688630052015403680fb06260c1c02b885d065a03dc24b854902960ab42d2801721e604042d5859d001e06640ca801d05b2079c1da863310ca04042d285ad1a9a3c2480f852d09a615ac363810e81f7169400b90f300da03ec09588630202065c00b8021032a1e9429581350f4e3c1417e892f09963bdc0e48efe825704040d6406d80da218a07dc101032e06547bd8fc90392400a036c055001e00842b6806d23fa073c07e406d8ada040401481950b5616740cc823f254216142a380fb0c56428202ac86300aa005c010802900da0c4c183812b0d0e1e9207dc1010b561674007801d0c66026444188bf0f8e3a62036c0290202065c0cd819500d60ae415f83250d923f143d2405580aa06540cb8101193501560808197032a01547688ed903923b8436786cd10910156080819501f63bdc0368055018b1b3c7c24055818a1b340ca8101032e3da402a91811f0e17ac33e82e880db06540808f7700da0afc7c28299100503ee07d806d032a0afc160829b100700a4415406d8202065c36482f100da1e9a160c101032e3f540e4900c81f704040cb819505821b3c07d42c18d160a6c0cd8195100621a443b88550e160b041b1832d10e121a6189823f1055200e401885c9093066c0ca88630f4a00a42b58f25058120ae47688fd0e1623da163c4830181027e04f82c690134a644048ff503963a02404c1e5039a38ca401c31311d91f1e49e8625124918b61b182d8847f00a4950832c838f07c411f4101820216942ce8197032a1e944248665038e2022290c347105504062d585a50f8e09ec13e864b088a44f47cc852110d20e6c2ce85ab0c5a065c0ca810106011f1e2d585a50b3a005c43188fb0ad61f1c35c90f3104247f43158589090e4a2c1968803127a24bc494891f0c3e0f7427990788b3f0bfc2cf48499092264437d898a90c723ec6eb893690072494196895e82033b24080880311a6226c466861f030a22fc46290e31101200e08088630c4222d44808185127a438c40149019316061c45a4883917e220c03d8924919b226c0c388cc91f71c34383893c90931c1c3808996838f0c4401441ad832e06540d681c7109123a6306803f097d1bc656791288bc3496494886f08347068c2f048e38826432a46fc48d0385236e01b8d4891ab14fc212850e8caf05ec0bc85110cad234600680090261053e0a7858f0655231e3a680d502b9007e00f80008d2712dc34941c784c2071a317c4f10c5d13ee2a084fa82bf0ff40af429784ce0a5a449c2671125130e18684c2889f0c1c227433f86620cfa002c00519c1230e1bb8e92917332345c1429384ce0a4a0b4c36502d113460a484d08d7f0aac35f48b186e23bc2453c66f1b891e6e1a3879a912b0d646a9489386ae30ea2cdc3070b3522361bc8cd28b4715cc7c744938616124a19fc33f0b451a3e1c1825c84430884347919a90f7318c306843885170a2c089916e90eb0cb446f48698332066c37083830685027e1ae809e909b0e341a141e786ca079a04fc5ab0b3a06640ca809e838f065c0ca81ad038e0774713482b86de365c3ce47b18ade1ec2150c2f905060a8240cc30d1ab50cb619685690f561ec635c87c6854b1464152432d8e121eac3d885ab0b4a0cb40c191b911690cb61c8881913021eac3d88197109a0d8419688b510d220ac3a190a70f3a0b7448b482b92ca15041a585ab0b3a06640ca815b00f220aa434c7ab109a0d8419688b506de26043d8834b0332065404982310452187413080031c3e245c3ce82fd1161214e31f8e9e909b1eac4698273130215ac3d8800f003a14ac48b882112ca0264394807b0e86429c3ce88b523363a4405a8588865b05341964435820e135a196c6e1071e4322163d20d065901b621a82c700da3c02163c2cf058e3f1a21ad00f058e3c3a196c32d070210d491e884c886b0cb41bf837d070610d448088d5123623a40cb819504c606cc0cf8f68886b0cb421a923d06fe214a42cc26320b510d643486df08692146320809d214910d6196837d06d210d491e814910b237fc4284869865a0df41b480290ed61c044668ef1122110d691e8854865b10d419683a290cb218c469861f118918d6243863490c718843118964886b10d41d183a506b6218c91e8029032e065407d86cf0402326c718857b10e1218e91e86e710ed10d600190c9247a218a07dc43501f63f540e58e4890c70d6c01488710e0e) (ReplayFast.packedGroup 6 0x111431b8147076e0ed41d783ab075a1cd43e18464865b036c1968435089221f423380db065a10d4224856109c2042c48e837d020e0ed429e814706124234193899909a60bba270c3b50a7a051c2d686dd133111262b083b50a7a051c23383a9075e0eac33886a509aa13843ec86dd0f9e21e4257929301ae23fa21ac16b08ce0ed433284f312ae08e443092930a5623c47ad8908865b119c332832d114a1a242c487a710c10cb61da80db076e119c279832d076e119c1da83ab075a1a242a983c2865b22ec15ec4450e7219c206dc467076a0ea41d786df0b5e157c21a81470a7a11243e680db065a13cc36084e1095e12b408386a701aa035c34583c311420af444f432d8abe1b7c19687d908ce199445283c3020e1694484922710c1036e2d7855f0dbe0ed421a853d028e0cb43a884490e86119c332816b01b608e4430879d1a86242486788f081b710d42d7855f0dbe0ed429e814708921f340a9846707520ebc27986c109c212bc083810b0d4a035406d8315027110d64ff85b30b5e157c1db8467076a19942dc8435129222242798549035a161c43344358b6616bc2af8467076a19941d483af0b02052438e87b50f721f5c3e884350a9206b48b888a501aa13cc257443588ce0ed433283af0756221c43f84f3086a0f0a38ec3b707520eb493145818b5e157c36f83b70b0116e623383a9075a259c44b90dd035a01e445b843d029211243da45b38b5e16e42af83b707560eb42d987dd0e461eaa2dcc3b50a76199427989528b670ed429d85af0abe119c1d783ab09aa1a9c44b90d5123116be36f8467076a137c2d7888f0b7216cc29d89828b67137c23381ad115e052486e8079076e0ea41d783ad0fde1eec21e809112b916be36f83b7076a0eac1d681470a7a158c19687c30f55161e23383b507520ebc1d5917106be035484684af0f9a1f5c22484d502921a9c45040db88ce0ed4425885b01ae036c42b44d38dba1a942704467876a137c2d78665075e0eac1d68921126213cc42f84d3128e1b7c2af87a5114615b491389070d4e13543ec846708e2449c2c388850a5e16ca233c5af09a6251c26f893110be1e944519227120e0ed4332892109e60ebc1d5855f0d4e135439088431a0e1f7439183ad08ce190404d871d11b11e962d7885f0292137c49884d3128e0ed4332892109e60ea41d787c70d8211243d247c7876a16bc29d893e8f4b041c08587cd120e12bc18691568e7318dc35287b089a716bc269893e8aa7041c04d819289a716bc1da84df1262199449084f30756134c0a488a30b463652269c3b50a761b742d784df1262199449084f309a6228c8c881070e71134e1da853b0dba137c2d789310cca248427985610b5a042c2694449875e0eb436f855f0fd90ed622485af076a251c907892a89a714ac4834449876a134c3d2920f113221f40a3854523fa48f42c68553133222ec36e8543065a112413d88ea8f630ebc1d583ad0aba119450f84d489c30ebc1d584e08f4b0ed44bd89770dba134c445856b028e137c4b7858908e216142a389590aba160239cc55d0b59134e1da84d3251625ea269c679251621f21dac739076a134c2b681ad23fa222a269c3b509a622ac43f8679109d134e33287a50b1211c43d8854906be19e4946921d09a6252a3d8c3b50d091eae31d84648f4b1bec43c45b989be157c2b3888f035a22ba269c37f0b710ed63d587390f4a162491e83b50df622da1dac1530df611c426f8983090a09ec4b384d3076a239a3d5c7390d121e942c487a7816a48f23d2c86b23fa154c2c48471028e1b7c24288670b0221e239cc5af0df624fa360c6df0abe16b2181c539087a0c0c257417586ee05d22cec4270049137e2b492a70ad2469c26f85af0cca0ea41d783ad0b3a1b044428921124e251c0a3847d127e1b7430f843b0f6a1fb4013856511451b062b491a70b3a137c3478969113226640a3866512ae11f41d483af075a1b7430f835908761ed43dd8a450fda20dc4bd856519ba22ec3468335120516762b484df0b3a051c342c6fb112d167631d85630dbe0eac1d6832d0f861672269c4d3112e15044b345ad875e0eac2d645a3a3363a2c2d145b7943e11ba1e6c05500420f3425d45af8b6e1a142b588210b5d1a1634285888d7b042c3ce913b09ad1a162db84850e0625a2319c7c108c9184e1f183e50b2a00241ea45e990d613cc43745e7a2fa139c35e911689c30cb427045dba32222e445690cc8b7f1f043e645bba3c212ba2dbc7030e12266494585b68b730eb448588dd013a1ce48e8896e8b6f16e421785b68b7316e438488b68b7319941d583ad0e1216e423b919b2322026c083895310f2115c2198983102225da2dcc7030e1226622dbc70912ce1c0c4cc836f0cca15ac44b818312a611f4295891907560eb42b2817511ce0e34951825d0c6e260c23291050f3905d604e81748b67051c3c745af8e12259a2d6c32d0fb2135a2d5c7cf095d05d61d583ad0aca441c0ba45a5875e0eac35384dc8a1f05241d783ad0a1e1d640b9459d876e11922cdc6dd07520ebc1d6853f0fda1ed430f84428b1f1cd43e1458187520ebc1d6853f0fda1ed493144df8a5e1612269c5430a7e222224bd20b0fe111262b2809d07560eb43e18467076f11c42c443b5884a1342196c3ad075e1e3a183ca7d0df629fa174c19b2356))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe34083836f002e060c06d825d12fe042c489844f0b2223e21d4c0170a861b740a380db075e0eb4347897f075222cc2b087910ee2036c439923d04c209ec13e88e1119e0ed631f837714c10ea606d868f12fe3e647ff86370d4a02ae00b85430dba051c1d783ab075a15743f780ab0e46041c613846e8157005c2a186dd028e0ebc1d583ad0155005e06d8017076a0ea44c943b581b6005c4c68873112213b41db43a981b6005c28042bd8ba210720c9c10102f1005e0c98701057a1c1c00b899912ee13c41d442bd8e0e21e433c82bc87531c3424a4125878a120c291845281a7059441e8327064a022404080d281cb1144048854f012a03741da401d81d20a1c41c819b023e04ea00bc0170e02125a00bc0db086a125c00b897f01b6263425689390a0e233c00e88b30ae2074c1c0809b02fa049406d80e512e60e0464683ab075a01740cd88e108fe158c32080d508de16fc270401d8dbe036c1d483af075a05242b390e312c2112431287ed0f6a110c03c90e108fe153406a801c8a0f036c25689390dbe025c19e88b30292159c7b3808f153a0072256c0db0959007606d83a9075e0eb44b9801d0b75140637d898c89c30ea41d7853b095d12b637f898c844318dc1104497802e036c1818469092a1c1c4bf868f127112564c1868f127d11a638480db0e1a2632181c3031331038e24a812501c64502181c0db060510d606d8891086a005c44786850d1e2262110c3ab075a11ec2324017802e036c44881938e0e225a00bc22109c2036c00b867901d643d40b2883d064e0c94044808101a6064c22489670a662632224c0db0a6a14fc4b0419380f2036c1d483af075a064c4c689611166233c36e81490ac218943f687b50885064e03c83af075a15540c9814908921b7438587ed0f6a161a224c555127e061c2d28919061a0a8609c81ab822604740cd41938b0222da069c0d309be03ec0bc401789c208840d58016803b036c2d689730a72258200bc0db002e14bc2808507215242dc2dc898c802f036c1d483af0756005c06a80e701ba007445b898d12ee137c2f484af233624643e689990fae1a9c7d5401d802e037407380d507520ebc1d6801d095e1f343e987d50fae1eec39382a100f2023c0c988a9089222720c9c08f010201e406d84df01f6457c2c0858703262582150c0e901ba039c06a80db08d222cc47c85e904ca1a344898137054245ac49c446981ba039c1d5862f020e099438586fd114613b445d426589be195a00ec0db12e622ac26f919b08d1005e06d801d12e625dc455801708fe1c2c49540178112020400b8580803b036c00e898d12c222cc13280890102064c00b893884cb036c1d483af1072058447c83650d1a233c25691510d61064e06d83a9075a01e40448081011e03ec46786e50c4a2384221873b04c9007624b859b116e259c49f801d011202042d7401d87560eb40b18161003a144419281072156026c23a81928b3715541d783ab0b0220e42cd87d909ae041c00e85aa8b370ea41d787cf095a1a3438588ee8b03022404085ab01f6464437e870b128d125e1d483af07560eb48b8847f0a2201e40448081011e005c45b889d1152189422187b50fae3eac37e86a5080222ea00bc0fb002d06ae270822107520ebc1d581490ac206ac24b859b0b66259c2c0847f00f21af426b87d90f6e1fda35ec1070216246418481388b0303542c086df09da26622d9c22109c206ac4bb459b8442138424b859b0b5b14c429989588b3713841108497035615842cd87fb12ce24fc0c384750afd166e24b81ab0ac205241d783ad0fda16cc49f44978356036c4c641ab8ac2052406d83a9075e0eb436e8497216e03a441c84b70a5e01e404487ed0f6a06ac2c3870b119e11244b0458787520eb44608449124d125e36e856102920ea41d783ad0b7242a42c387ed0b5a0d7c3e6810b0d7a12bc24b80d511e6058403c859a8d7b0d7c846890a8b73036c4b9849711f1088627080db0a9e12d48718091216e059c2288095064a03741da8221116626342ae897311f2052424b42218b7216ac11043b582ce0c9426f81790cba045c1da80fa89bf029426f45e9a53e084c26fc0a10041088645b893f0442137a2dcc55501aa05242c38977127e16042d9c18719a1161e0a4870b0b0d16be07d919109bd16ae38588a28b4b0ebc1d586bc8b0f24ac47784978dba0ea41d783ad0a761a3424b458187520ebc1d685310b75154e07d919089c321e406d870710e5084e052821289bf1c2c382899889a702c4916446992ee1bf44bd44678e0e22da224c625088510d63868884876f1c2449c43b58a3a0ba2072c35f0702039200bc381002e45c2196c335042d0c0e3838992857b1c3449f42238366088a06dc43508920cb406d83b708ce0ed415e88990a9243748b8835f00f2035418182d912d10c0e1d483af075a0c0a15ec449076e0af42334449865a036c1da8665086a13cc4ab928b110d10d619680db09be261c945888e865b036c23383b50932137c332832d129e261c2b58383130610d42f48585252649342a388f506ba257441d88ca886b0cb406d84df130e11241da853d07520ebc2d584348893119c1da84df01ae21bc94988f4886b10d419684df08ce036c4c384450c6e0edc3e183ab075a11a42b2809b233622ba21ac32d09be119c06d89871306) (ReplayFast.packedGroup 6 0xbec4e647399392268439c89dc90b719c41d28f490cea1b347b1485986fe09ec1d28f490cea3d8c3668fc504e2276a42bc79b1d42215c37d8a2c90af3a8419e92070f361bec4f583af138d1e6e3cd8a3f1456215c31889d90d7e09c47a4827b0c9a349a42bca2b067a481c42b89c48f3728ac8fd89b30a823a844ec86bf0bb71ca403d87490f7606ba098c84d020a04c4384852b141e14fc36e856b0f3626ec1c780270bb647fc50989a713be20a48fe814701362844212855d10ab237c24b479b8e12283c30f879b0c6221540b5852b13fa29bc42d8a128f371c24507885524aa269c1ac81490a5627f430f853f0dba29bc509842508ee15943ce87510f6e20c43c7927119ba122c24683b90d16414c5084131820a21345158a170a5621644e285db136604c44ec802323fe27a2098c52b1ffe1adc3528f99004e0e3c0a68a090ad61b848ff89e902fa3234136810702621e6c06782f513f1216642681051456216431886bf0a5605ac50483af13d229bc51b885b825e042c77a4859942e213408282751456215c0b5852b141209e45378a37025e364242bc3af13d1176e7cc80270a92176a0a5c14b06ca166a42ac3af13bd213e35c81ea909b213450c8709147d213637d884b8e06285a2edc573071e1b842ed43638e1a0d8a412c8250afd2126546862114a5211e3838bee906711ec07a482b8e0e29f2412ccc30ff5207e3a187d707c1206e1af920890231c1c5e64803a2460b742fd844e8fef0d6c90e47f387061aec90e830b10651fa60d98f268fb31d5c4238d068fab026c11e44e38e0e2c1a137c34704de067c696831f053911fe13884e280330e0404786ab04fa11fc2888019191a44740be47d38e0e2e9a3e8c0a919fa1b923e3c19f04e218847c147b98e1a459a3d8c027074d1eae138819f1f0505ee0bd8a6f0a011e9e1b2808f04f2431c315836503ee023c11447a58146029c0104791877649c239dc70115311ce60cf8ca282f705ec39bc68f0a011c9e1b881b31d711c7613381f106ee109431f92888e3706144d9470b933a27144dc883b137d1c16380870716d9156e3838bf488bb18fc22e42118e5201ec10841098ab6042237fc1f110b11bf605b8f5c8bf717ec61146c1a2b202e235fc61f0c46276233cc61f0c462a922f8c61f0c462bea2b8c67909c9110e3c4863b0c7e27aa092c54b02490eb636e88d4838f099c0e343a78b7e0e9a16bc35b088505c617c817084cb15142f8417b88f61c344ef870d02f609944dd8a0f05ae0eb450c42d78ade26ec35c82d6890319f424045598e0e2d221b1c707178109962c5818702f61c244e2417b8b161c143858027147d03ce3838ac881c744043c440578ae2038c07980890102137c02b817a81e715c407180f304ca015c26f855881e70d8c07981608d7b187c5974559a1560cc42ac865c8d63206463446958ade1b142f0468598ee44ac18043e79efa0f9c115446188c23822340c5c31ab116968d185a50c9519e60e284e68caf08bc114862a8c5f18bc274403b807608ba303c001055b0ab472781cb1fb50ab60f08f728553181c15682a88c831b9c5d141c9800219040f181c91fd5190682581cd1fb518be88684e48c5316548de46278b42182a312cc4f09c9082634082088c0f0ab471745e98a26160491884e4845308bc2e782288bcf420c6d042d7884a027416b45bf8e1a1c043838bd48b07160c77c45bb87a2174435f45b9891e1394031918a8a6314dc2988a768b6f13a4272811f0f5116ce763822c8b5f046c2b885e68b5b0f2420e45ab808204ea2d2c1fb045d166e37081f71099155e7be85c7195110b62ab878880eb185c03a842c8b27165c37a858784961bda261c73721fa130a2c0c51323b900963148627004915de30386090049156628a80768a6b43f474590d28a1f047c287449b884a126c21d450f822a0082283c7010e0e2b8a280c7010e0e28fa270c06d233d137635980f6895b18fc8b944978c7e1e2223ac8db00d909de0d9823c844f1b5427786da81f309dc0fb835d044e08a42e780f91a7e12fa21ec3bb08790f1e1e38454802f11d400b44959e7247a47a744818d2a206c2404017802e164a240c0170fe511d600b871a88d3005c40f44678a761a346d044638a8e12043d6445385be1c5441144498e0e1c345e644438706286a21ac7010e0e30121dbd24b037a01848af43af8aca18fc04e90bd220a1e221d6c55908ea109485e809d0c8248ba181c1a7239623a2110c7630ef248d4106417584ee0c4486040db8bfa036a055c1070f41005e05580170e020c0a00bc017015605d40c284670156005c0ba8189030a0edc2be857b1ffe3e6411086370d4a1ec44c142218e0e02aa0bac0ab0e020c0c055870708d2125423480ab0e0e24fc1d682210aee22dc43c817511ce0eae13d923c844302ac23d893f086a005c0558537075615fc35287fb05621f0411043ad892a15cc1c790ab02fa026c08383ac8757005c0558537075e0eac2318faa886b155c05543b78d1e009c45140dba1e644c402f81808157036c0558501132502ae06d80ab13190eb62ae83af07560eb47ff8f990d4a18dc2db84dc8753060c85e40ab81b60ea41c785730dea1bdc35286b90c6e02ac4bf43a981b622cc06d83a912720dbc00b81830a861b740a383af075a15943f6878f0a1e1e5c3a890bd11c2)) (q (ReplayFast.packedGroup 6 0xc4c859447383060eba21dc56505f3027424b426f891a14e417c82830c460d240cf826f0ec21d943bc8795053e10ec14e426f833e14e431182730692083419087f10fde1de43dd826f156210ee255843a8887041c0a0443f8bc2303a06fc0df01da00821d1d1230d760c3407786d48497176c65e41c1850234ea0b8c0f7254504c61a582f907321e5c3cc90a70e8a350c5fd87a1020e05cc284817081ff2c1403d8a7a819f13cc62840998382026406787e7026203fc19e81ad148a0cd4332824a8263070407f81c10dd61f9c04c8569019e04c421f835d04fa19948fe9207074608e437d863b0c9a0cc44f48a3104d60f9c1dd9018887f15a4221837f04f619948fe8047103608e437d843e88871bec23941c18132033c3f381c1093a0cf48ff86890c621afc34789db13d6193423b863f04ce422c05a90328383070492a8ea1136a28b44e3842508ee159451f849f0f86481c2b289eb013a110a24fc3590c3e1b742a081470f6e20c43c7843b19ba127c5228a328383070424ec68f145907062b481c106fe09ec8fe868f008e206c3cd41c18d1e0702239c9d9138a1f644f441c1938e276c3ec89ea8133033c04c81c1067a360c90386fb146e27144f488511411070604c80cf0fce04c433281c1035a15b419a91fd01fe092e37d849c8383199411c80ff0cca11f40e0827b04b20e94185812f08e6092c37d89d888e71bec4e2424b8df628dc50483dd04e2042c78141c18df627644e289e90ace1c7207fc6fb1455026606787e7026202641ae8ea104fa28e43328d83241a0cf490383a3047204bc50589c713d60cc4085860504d606cc7838eff258200ea04cc0cf0fce04c40e081ad0ada1a241e191ff0142199419a8099145a274c4d589e3145627c4674814706b218fc0f882670dba11ca04cd1fd01fe4264318879b088a19c467485f7049623442cb809907a6069c30585e90d7e1a1c03d858f13a11a1e7528dfb03ca3a522f4c99f135a188c4d483bb0c0a41aa24ec43f1441070606787e70262199411c81c1144e28b44e983dd0ad619c494582d70c6228ac8fe921b135627c407f8621144a035c77541c18cca08e40e089c71472276c51f847d0c3e15741ee871d04e227ac318827b04b2407a0e0c665047211142b5867125160b5c318863723fa486c07f81c1029210fc36e853f0b1211c435f849d0b1e1c2c34385e913a91c2e51781af22da12a2343c53f0dba20ec4fa85e9891a1e8a2c7c07b02aa27541ee8eea893b26bc4d6855d09521234212858e887f26cc4ec8a3113f211dc35f843e88e7416c50042f5891a1cd20e0c70b136d033e0678a0f0e1228aa067c0cf0fce04c4239849d0382286437d8a16838349544d38541028e47fc4ef856d2336009c04d91fd1426285c508855d084a1b7442a40cf88e61f9c098849d109a1f9c8ff814d0dc2466c8c8838f0a56009c0528f991ffe1a1c35b80cf05ea070438489e883833ffc3529191020e466c04d85e90e721f243c287090e46070451b47398e1227e22f4c709141116ee2ae92b2893b213439c925510a6269c1ac89bb0292283c30f853f0dba15ac29591fd1422109423b85650b12121c11c83bb24e21ed43df87bb0fda1d3441b848d19ba284c251868d093a1ae48e8815d13da17a42dd8ee690a71c2439cca1724aa27140c189b288e71f9c23991ff10a6216450789cf13be215c39c86fb14311ce68ff89df03e2466c1c7809b084a11dc31f8fc50d761ae44fe8a1306e21ce242cc7e708e61c24429ca2b142e47fc4ec89e904e60db40f888530e0628fa429d1ff13d2009c8cd8a371097026c2ae842508ee214a239c47310961c24507484b8fce11cc29f86dd0d7e212c4e789bb06ae052442c89a700f6109423b8565035e47bc7b687bf0d161d340ae80d50946099450848598a924994426484b8e1211ce09887e71096216221ec539084a11cc21e4859942e271451f8183251626ca42bc26d04ce273a254c55d084a11cc25447e7820a1f9c13e8a3b0df6278451e47e7a272041451489d70c4628ec29f87e7136201ec0d787bf0ece0b5c23f89f68fcf1f9c40d81048fcf275c4f38a290c461f9c4d8854106aa01ec92287650f2a06ba3f3ca29020a44e43f3832d13851f9e4f389d70fb311dc2b2871c8f37276c51f89fb136a20ec519477d8fb21e72134c36d04d20bf41cc425984b20f8a39cc55d1d3d1ca66a182ff21891c463888d42841701ec10587288bb7150431185da8ca315048774231843e0c0210ac2150461096632882588dfb397c0c7877c8843390c80a840520490eb60188e5f031e19d40af8e6c84b317e487e8258873f10842f9841a8383157424b41318dfa28ec514853f0c3e04c437d8a3d07060e7c31889d70bb626c41af881b243a279c63781c1140d0e7e3478a3507060d7413e833d1b063bcc023839f1386281c6db89f705ee15843ce82830eaa1d6469d842508ee0eb439186a5099e128415846fd82621e6c37e86fb145a14ac500928b135615ac16b91fd13e2289417d87e68dfb04c442b86310f361b7430f86fb10b21ce44ed89eb0046199413389b514463d2486e847d0df91ce6222856b0ce24a2c31b885b04c2217450e8f3f0e7233a442f80230366269242fc1b313991ce616b873890bb0e0c66b83a11ea20d141ad873919d2217401181f11346416c4d2485d9396) (ReplayFast.packedGroup 6 0x3e642d3c0731bb5163e0df84f78ae6017413f449f84fa007a0e5c1cb039a079471b41cb9ff2072c74241bf803e09f424f91450b1e18c46ce827b1d9217d40df8c230fe5075e27b85a703ae07b471945a79fea0754740459f8b3e169c0f081e31d01169e72a81e520ad127e2c7801f04fa3674318827b093e167c0d481a7231216542cb800d0012192c158875d0d7604d409c80988b3f3e447dd81ed1c41163e00f83150131127e0c6849f033e12245958b1715d6105c00b449f96fa127c5594509850648da27bd0571caa07647f044ab9cee1b0c1fd8e68894701041ea44959cf6423c0ec8ff08913067c55144738d721b62237cceb18261a8a235c00b25dd10de37b86f30a36144436584bc882f2a8c04e8aea872f02ec6428ca8872709d41358b46842b0aac10a438b80c205021c3c27d22b500ce0c1803286db1794702433381464ada18cc3dd20050bd61bc9178854b09bc5db860525e619ea151c30d2339064e1aa8ae4824f0e1c0c94123824e048c0cc42a1a01245147bb428da43e2112144c42711710a162f28ee508b109be24180ba84d311e438c425b87ba3e8a11dc09d0c7e3cb49249172840f11f433441f58b5e49d20f9c3370512096a0dbd20301ae1d1a0dac1830b3d06ae21286df0a82051c06b848d0b761e3c3a187cd10821f0c6e086ef08d611bc21b84c9095d04c61c38332803f007c5df870917e5048613c81f70d25007e00f86eb074d03fe13c81f70715031e0738162813f020c287814080fb0c340d5814080670d2c394401f813204c45e980ff17a214fc30f800300662d1c0fb827908be0e343498ac714f636dc1ac809f172a007c17b831316ea01f4063892d04a6467a063ccfb0172018403c81af0276231c3df407d85060dcc2b2838d04f207dc14682550c6e026c3c487c30f961ddc3ac889502ee3cb45e281070f422f2a00fcbd10c3e000c0198b4708be07dc13c86931b6e29ec1ac853f084a11dc04f801f00fa031c0908079035e1efc3a6826882432b3c06080b909ee122448785f50839031e1c682790dc20a3464986450c8617242d48035854a050a00fcb9508be2b1c2b280350b9e170c2e68c93003e2b3c20e8488813f117c563856504f2187c29f86bb061a027c6f78b75024209bc5e288370f7606bc03c80b901460652019c9350c7e081c1358017158e115c4008bcb172a15740d9823a802f09ac31f8477084a187c29f86dd029215941bb87891d3e1f0c3e5831903e607d43db88310f1e1d643b981af24e233740bb823d006616f433f80c7036a06dc00b403588be2b1c1c68bd10c56190c01a87130136029c0518bcb032a3cb45e282f50ea109be1a98d5719b909a60ae80d50285083e31f81b304d619ec4058769047a081e04d809d23362b1a0a5d1051e5903fe5e98b050c462f4436e853f06ae052c22f8ac7041e081c53d80ff084a11dc3d181af1eda1efc3a6876702ba128c23f8bc5093a2dd2103cb9508be2b1c5e8820716ea092e189910e840f159423b842506e6052429f86dd0c460a0c10387a31eda122c345868d22f62f12103c3570a7e1b743118079107a2f143468cdd105e20d441b87ed0f161de43dd8207082e0a8a107c45f158e05245828bd106ae14fc311842508ee15941868271049629ec07f81af1eda1efc345874d0ece0574107847f01aa067415f8b7484970c345828357050a2dd40908bc5044b20f407582a082431aec212853f0dba1a3466e882f0fda16ec2458bcb0ade0484274414b960a2d1c0f8826702962e541b88225158e115c8cd884b1795089658287d9168d052e5828b4710021f6456341318132089412581310c3e301a098c61f026209e422f838d15be11dc134814b17562a5433786550cce29bc0c18f4b1e8e30047a286430a4212245c5869b0aed09a622f8adf04f207dc370869304ea2a540c18ccd08e504c630f861d16d209b432a86670726315c0988adf08ae466c600809b0aba08ee11e91e7092d04c662b85e917562da41b6823b152a0d2c0c18269092a1e5c18990a717161e740988c0084770db41b284b7011e09bc5c581610f021e141a3828301aa1ddc3b7829d121a08ea1c9c801072e2b7a125c24b074d0e2e1c9838b0fa1092e370824b03ee09e422f80030d261c245378adf152a09d4600836f0696060c23985e9186e2eaa239c74b061a2e2c18fc2ff1e81092e13a824b0e122da456f836d08ae466c8c888010b1e300404d81070bd22eac62b831f0aba125c87282d084971c245b4824b16d20e5c62b8bab0bd20dbc13787850e4610ea1cbc6bb02661aac125426f8d5612dc5c5828321620b44352810702161604600414b86ca12dc3d3814b011e169c0658160849711cc54a4225844a0e9a0e8c687072e0742112c4ab08be32e404c84ab0496142465e81490c6236741c6825d04e61c245d58a950bd2300423b8565044a2e2c1898839201602dc826422588ee10941398d9d0c62067c2f0826f17f6059441e82251f0602dc0004509997a092c04c87090a111a1e7a48395201517a617e8baa850b0a146764509861a367431885e10a11092e0c1824a8bc30a440cf82ff1f22159e8c48142895733142b380990e1209b44648b2b03e212ac56f858f88ae466c4258c008acf02644008cc519721c242554509952a2e2c41c81ab089d12ae3ec8b2a893f2bd43ec8b30893b))) (q (q (ReplayFast.packedGroup 6 0x32e65585430df62cb4570809d01550146012827b04fa09840288af516622acc1bb809d0aca0f3c3478771170a1d5c11d817716de041c3f94051803e0094871827b04fa09840288483016e032c31f807306a211c41c18db7043e2a8c20b8565161a0ddc30281c10d1e0ec4592831504d20e843e583270eb21dcc0bb8f2d047a041c6778af8843f18fc0cf821f15be2b4431088930c0a204c33d421f83e218fc1bb809d0aca0a5c1e78e9f04721dc4282850d0f7a02ac82d826919c62eaa065c47116d22bac5568b4f06a618840cf85650c0a1a3c5b183dd019618dc107867b101620343e0883108ca127c2118b5d0a96279c1428459062a167c7698fa481970ac489e82eb09de144428e82851f450146012801f21c609f4130805100e60d440658b2b15be07c40cf8377079e1dac3af820d0c3a19b41b680008197014431f8261004a09f400f90e300e6150c36e835104f636dc0658aa3091218840f8889320b61d943b180bb15721c9441b807922ee448c18586e902ba083c14c8f90819718fc2a1802504f609f400f826106ee027405589d7062a032c107836d043e19b437386671d863b0436485c508de17bc20088150c15087e75d8eb303c237f2107d1a30b2a435a065d1231d7a0bec57c40ab8c4207c48b98087852a1daa039ca9514b2291c1a9925280a3009413d801f21c609f45b48aeb14ca0d4c3108543017601e423f87650e4a279c1e0815c804b021c00f805100e6025c53d8279168e024c5ba8bd1074e3ffc8c885a918d61a9435b86b3020e2e5469b8223004a0a0c3c083cb0eee22545e2407380a2007c0a683a70f623e647ff86e1071e15cc8c88c6b0d6e0b9c8cd80a900e60d0c1b3854f0c9603941444051810e2b1c5e8801f04c20e9c0658279168e025c0558471090602d45db863f013a18140e08051043e2f2c2b788190d2a1ae42bc85b7172a123c0d9820f08de1b9c75b421f813a18fc2b28377046209a435d830d0f961d643b982ee83833ab475580af8d52463a055c0870196007c04b8a7b158e09e45a3837701260e9c5ba8bd104c202bc02881c10136087c69b8b9504620a0c0d98bcb0af218dc461823d0eea1db444a8783178a02ac168421fa24633a41868253188e087c8db8ca884630ddc5ba8d37172a0a0c0d9810b1a223cb20e0c247003d02be0438bd10196007c13c8093074e091c082809714f62d1c3708ac716ea08c469b8b952496070414181b3179635fc664856f0d722f142dc8cf3085202ba118d12319d20c341298231188d091e04980ba848b0e2435d830d022635aa0e0c37716ea34dc5ca8197850606cc3ce810b1a21032e1d3808716ea2f4400f8b050c4209fc5378bcb0196024422880d52312065c2418bb703822f1425a810483830d4c346853b093e123427984b0832f021c5ba8b05033e0e9c05d8001049e19cc330919f22463ef469b86cd1f25032e00f808704fe2c141d38ac706ce29ec0e08051019602d405b824522461aec674830d049a091c099851d032e378c1454245810e2f44310800316ea067c1d38a6f17960e34370814906a61b7400f82611a6e2e541b98283021648dc0f78343048a0a7c44a829d0d162f1406a8251232d09163ba877b0efe203c16a82a50d4a18dc8cf40cb810e2b1c00f827f0382014453d836717a22c143108003074e0e34370859d0176093c122919f22460d0c35980cb05ce04ea2cec54316ea2c140cf862106a601e48bb847f00021d943b184790e4a20dc11c815d1b821ba406a874f178907060438bd114f6150c1b38b050c42000c5ba83a706a6167403c81c1020a0e9c00f826f0b5e448c186824d0c8a1a122d7c087074e29bc5e58b75003e098469b8b9505061e7469d87550d4a203c8cf8637054907065378bcb071a1b841278245233e448c1a186a51a6e07045ca459d88fe30ac0ad429586a61b744188294868f0f141a39142879f02742564347884e115468d812485df18fc04e823d02ee06c4939425b861a0bbc19382d8810f1ebc1d38261010e096c8c88f991ffe31ac08386370d4a1c245958bab04f21f245b48c570f0a1dbc3ea919a84b7021c17f8347003e09843848b2b15be09e41b78b691832060c04b8a94810f0e9c101827f08be0e9c101827f003e096c384808719d2448c288851d049a091c127828b1475021e3848adf06de0e9c101827f14de30041c6819f05fe0d1c00f826117560a0c290810b020a060c54a8091096a025422882d917f6069c06a80dd06520a743ba90a70efe3cb4168809b0362097c043826f0c8a00845f283e300ce13cc09b82a885171aec186828b1bde065c0cc8459216a0f3c010425b874e080c13f819f1dca1c2456f825b0d76448c86b8de3061a28ea12dc36f074e29bc600838d05fe0d1c00f826117560a0c290810b03062a54048845105b20354194829d0eea429c3bf8f2d05a2026c0d8825f04de377c3228be507c6181412d449f8d1a2cea1f5c3dd1f4d0f2e22a911f079616720e5c1cb1c463efc0ec8f74803f007c1d3827d04f618c46ce864d1ade0fac7e08d33033e32ca1f5d145215a425c74381d91ff506fe00680090269007e24f81bf2322007c13e845f0c6236748cd85af228a0fac76445af83ae167c61185950351163e764866d0c0d127e24f81bf0736163a2d4c0b523350e6e8c8838f029a1b841cd919b1ffe) (ReplayFast.packedGroup 6 0x95a102c48d09e211ec31890b906c615543838b07040a188c18686bb0daa050c6f68416840b10940a48b07172e0d3c31183730506371c81387a3040a1d021e4c4f106c6109431890b9233e448c3528707091a05242aa84c5160e0ad431183e11b8e1f6a08bc11710790f0640d85be8153206c054845f0f710e7e0498124829f082431386a2824b120c1e28125031e11541cf8699029d065602a8195079217042d640c381260b1a052c0fb0185010e8cd91910b460294050811101f600a406c8043045909a635c85b70af1046613e90ed06621a4a08ac14b041500ce370856f091e1e8408a811f023200ca103c539040d085616f82148417157413441b586de06d200dc3550415004e009801a820b0e24082438781160f02174c35d070d0076148801c8037006c17440ff81fe0662214ccf5246d108e35d91230fe60bb408e8806882f1c1c7da819f16ed0a6e1a7819f053510065678c9a87d703ac395873d007a0204287813a867f18845fa4225861a089214fc19f15690a6e17d829e82a30a5c5a4411982a204620c9d2031856064a0cdceed0536421a08cc54b0a5a10a4019411781d615348bd84bb0d3a44ca080d275014a028402a8100818f0c3408c40a980ba1b9405485110a3a045c088819b05d2031c010411982320502195c33f0c350ad65e6810b172d08ce1b58aba845f1af458d41fd9a3e0b720afcacf02be0efa02dc05b1a2d07ce15a8232814f1b841c680ad06c209e404980a70656166a053c36103ee09e40498085078208bc11480a70041028e008825e810b07f40518429010a01da0c7c4832285029e05381f282bf17fc27540d99cbe1bf40c7815f01b10f3e1fc9076879b3fbc57943cb98da0f2c32c865f211d0f2e849866b21210f1e05f844d01710f0613c81f706c22c72127c063049d0886110850087631c1c4e2439b8b321654363421186aa08421cbc707178d0e26386858a86db1c3407943418706011a196c707152103a63838a36803b007407487070e020b5c60240e9803a06641a080e907110c3e06a84fa81d310bc0bd830f01d20cb40c2868f02b10d0600e834106da0e240c29285070605cc22d815887130db41a0801d03a61c049428383061e0e9413e8707052e2cba0b9c7010ab50566383873a82731ff43a287fb214e0d540b9815881d303a441c80810112143c09c436d8e6e00721a3c7070e022ffa1a0c01d03320cb6347850684ef3e2c2b8401d83a6066438688110e1a09dc0bd80f306c600741d742778e0e1c342df86b90d8a09742bc80f3172e0c9431b862d14fa061450b83130db217bc85e809d052e1d54583876f012616941308276803b0074158c18510550ab604e80168513024c11641d383a60a24382417381aa05ca144c2d70e0e1c345a44173861e05cc0838138848f1c1c4f441d38e0e2cca0ccc70d0aea074c123828908ae466c050819904a201d68c881110ae60e3c646919b0dc20534196913f062a44f40ca80750aa2320a152c26709590a662d48e108333091c2b9838f051232348c881110332466c0e98299062a100489e833d247a083c2d4817706da13bc1cb429983a60a56386825085170f8450f842c8513074c142c70713f109463838b76848f074c111c7010e0e2e3a0e9c1d3048e088a127c0db234a2012123d19b01420e3c2b98c8d0463037c861422383a6088638682d70b15074e0e983410b7d087e1dd843d02aa12ba0e9c3350f7102361b3808c82ef120c05284df03320f1a091c2fd1e71040608d813a8197378c86b40ab98d60e9a046c14d0dc20e3c7cc8fff2336169c8c8407386ee48ca028c143056e1b6a019c54b079900961af8de6803f0dbc019400b80a234cc012827b00a2007c871827d04c231fc659800b013602d40588073152a301c1bc80aa80e7009413e8051003e09ec659800b016202d41a78c7f0df618840cf889301961d8c23c883723e6127c1a38bfc80170094005838121561474288915f03a609f400f827b00a235bc3268073090602dc8f99099050a040437d808d18010406601808d833e0faa039c0250016457c13d8051003e438c63f8073152a301c0a383750176048c5d54073804a09ec0288261003e438c0058c7f03e20d3c8af8d6f0dba1bec54b81470176416c046808502022eb2028c01f001616a4012827d04f63e64107839b06da466c129858e8017009413d801f21c609f41308051013602d4058800b1a6631fc6558073015732cc1a881f1095a1dac3af819f019619b4106400b80a202c405a809b004a09ec00f90e304fa09840558af516622acc31f83770aca0f3c4fb87710d1e0c543de8b85001609a45bc40ab80a202c405a809b003e00948718db704f609f4130817700e602ac55185650c7e1a3c59289d7062a002c586847904d2032c15687cb03621dcc11e400b868e050c0a080c90186002c08140ab86a207c40558adf033e0ddc1e780cb0ed619b46d940ab86a2150c36e81f1033e032c33080ab20b60ddc55c912319d2083c6234177816202d4012827b003e438c13e826116d22bac5328353033e18840658479169e0d1c5ae868d093e035c41a8221106d032e0008ee50c910146012827b003e438c13e826100a234cc6b7864d1b6e31fc039835118fe32ac0658b2b15be301c1ba81f1033e027436f888d175640dc75a86a506fa0c2c14090ad05d9)) (q (ReplayFast.packedGroup 6 0x8e011806f04f648f40128500812b0dfc13d9209074a0ca418587d080df16fc012c02500460e3413d8047247a01bc142402587120094386806f00460254128402587120094037802308be1c342988707071a1554262836d04a2452c0c3869b062611ec2bf87fb214e3dc489186bb073a190c07b810713e615dc0794095871a10e4631869b067217540b8406f804a008c04a806f0232117c13d8291098a036c185912319d21aec6c1922d0832146c2888327076645d407a80ef063a1b4c26085c701ed03d614881a70e0e28c465889d881b7008c08c845f004a0254037870701b609ec37180f90762049450483510a6e0dcc085879d0ea211ec3a280f502b613d403c8165144104965048f5b146103e638380db06a214dc3718291071a28241d88a2b1eb61e742ed8a310ea227643a281f71f66056c4b8807901de03e208cc38900df008c1d587070e1a008c22f80950a6e1554262836d030a11ec08c83a3178e452c03741198e1a008c23d809508be0db40c2870706a214dc2aa84c504ae3dc415a8f5b06e61d443aa875301ea0e5c3a287230f0613d40ad926900f204941b1842502321a94264813082330a0c08c41318942467a04ac0250e0e26cc01183ab004a06da011c02302621402011c023012a04c463580251b061c1c06d83b113b20a5c4f44023804604c4110828481ff1c1c55a40238262091c0118131004a03fc3838a0881ff1c1c06d81790761036e38d89c4804702541c186e10262088401284c5067a15cc7ff8f991836466c8c888170d4a18dc04d810711a2185c0d388b9048e1c1c504870701fe056406d8a3113b2152c0118a2a82b305cc3f440ff850615542bd857d01fd04e613181888263025401287070e0208dc09c82e9211a0c2419381310e0a2b8c597825b052d04e611b809504de074c0cc923d04fa1c0438380250aaa05645718b8f175e2cbc12d853706ee21ec3ce83470eaa04e4278876f0afe1984393426f812a08dc3808707004a09bc3828ae3175e096c0bc426f862a1c0438383b70c9a1c145d7863f03660bec7f14237812a09bc11b908d064e0a2e1848383084509be04a8383250a1c1c012923d04fa09bc0e98199156a29b457b8185052d09be04a923d04fa0e0c18a8c6f250a1c1c012828b0562299c59e8aaf15da06147ad82fb033e09bc5af42b187060c541d08345247a09f413092850e0e009414f82b115f60a5c55d42b1862a30ba14fc7070562051c0c28abb154a06cc17d828306e20a7c0f88d09246e195482d42b1949229c452d81b305f61e32145c095247a09f41c1831518de4a147ff8f990b52205c8d485970352163a137c3031e51096e0ac81850a0d06260cf81f10dba0dc414182fb246e1b9c19140ff85f6096c85840db903e350a055cc4b00e502561c4870d0e0e15d41d380db224618dc055836d01fe025401281b70a6e15542628b49217a027423d83af0eaa429c1b187230ff6082c2bf9269073e452a06dc70d0e0e062427a80ff01b60db404a84c522962d24934839f075e0d8a0c4c0db06da095c0858025036e14dc1b980ff106505e617d817881b703fc2ba83a7098a15cc7ff919b23220e3c64680db0142041c0888021031213d43868707229606549344189813615d41d38f990c6e3ffc3528025036e14dc23d826e81ff025401281b70aea0e9c2aa857b0afa06140c4836d100203fc7ff8f992336464435286370136041c12d8707172e2d24141837102330bec16a4095804a15d41d3809506da061c383870d0231095e3868256836f1c344154187830e0ac20cbc28305f606da0bcc377032d017e1f2909900be05e2137c5551049096e3c287870e461f7c660421781b63ffa04ac095033105ce52d819f14d905461f2814b80be02e204ac2910119009604a802521c60e2208cc151160d009604a8501012a0e241af82210706085c77980250e0e18c41c489f9145613141d889d90d7e48740cf812f1412042c77e4095812a052c2df870521c60d7c946908d02320c5491e8173065e0da41c0863119da0984283802502921c1c3808b8f175e2cbc1a7819f050607c4311842882971c340a582d9064a438c072836d012e0254271870716920ddc04e8267054a08ec3b88b970eae1aec039810704b5052e276824b06c602540a590f50c6209fc181870d0337094427186230f55052e386836304a20e5c137836d029212342788533012a1554212819b0d56023c1b2851102c233a406a828b16922e5c04e814b05f10a2e36e868d23c509be8c88fff1f32466c08386a50c6e026c14542578e0e2e5a0cdc70716921f64583418f943e11b204ac70d103602541c44165831e0f1421381290a4503ce079847b0e0e15542628bb907ba0594282850309ae1f743f087230eb211946308f7082cb155407a857f06e61fec5cb87c10fae448c26b86370153142c232409582420f0440d86e3098a02a404884b5012a116c228839704a2037427887a504de069c1f18707160e2ee40cf83dd1f4102a609083c110361b8c05480f3071a11ec0b2824b04a2095c1cb80eb107a0c0c0a1813b016e000421b8fad08c203bc2bd819a84af18c41b184f107921c1c1268b070c46105c8a28494840b10942dd87b50f2105961e0881b08f6048437180a901e60e341258251040a0e5c0b2822501d620f4194814302760c0c67e8fad0166) (ReplayFast.packedGroup 6 0x2ddc5ea90d10c0a035c31d8eee82b7006c0db8bd10ad216142898a1703ea2b242c4815b016a02dc5dc88211782074c5e383bb038629f41348bd50c76066c13c8b07021218c403d8ea283372d24326809d1d7d056e50b801b17a215a44108bc10b1210942c2851308e206dc5dc81d3178e0eec0e18a7d03ea2b242b282051692087c108807902b610f43da87bf0f821d342328dc107b62ddc2738287023e00a40848631033608861fe8e628423006c5e88589036e2ee42b488211782074c5e385850a2607d456482051692087c2b284710776070c53e854104421f0c3db9271042202e2110d2d50f11087e00d8bd10c6e18ec9528bd48423006c5e88569177218740848171045a14d47be84e509de0362102c56505f21f0c3e587b70eb210f40398079020e139c27485fd222e02e20e9c01b148a2f420e1c01b25522f420dbc01b0cca2f420dac147084a1edc3e7878f043e33420cdc1090c62419a0ccc6fb1799065e0d98fd0831306140c3c38d1f89061626e92a482e30c948e341558aba12342798676818714e4046c48d010f10940e18788802f006c074803f158e2dd453d8b47011a005c00d8b0503e20ddc5e88543028e02741338621010e0a9200bc01b168e2f2c56385610016027400b8b951e5a1d54391863f05f2082c5df80c3176d005e00d800b00362d1c31f830d0d7602741bb8561002e2efc04982c7176e082c3e587590ee60e4c177401780362d1c04e8bd1126a005a0a6c01b172a2d1c69b8393087d023600d80e9226d00fe01f845f074d00fe00d80e9168e05345ca8a7b00160e9c1c79191233615cc60d8c8d0222137c04680291f32205c308822d007e0e4c0d98f371d2e055476c414d90020e9a074c01b003e03a40a687091716300454a8adf030605c40c38baa82e3006c0c1836f0ac22e2c005830d0d760bfc13a8591201e1e5c8538dad200d03fe08590a70efe03fa0a6c01b01d21b8400f800b029a117c400838f2322466c2b98c8d020e044404d8709171630045b48bab0c7e15747ff8f99102e1a9417386190f920d0c3c283670e4600a424b820b01822fcc2418be481d3007c1d340438d9a3e1a00fc1710dc2499429585190a8e15142c48487030a007c07491ff071e46447ff8f990b52205c08886b7051e468c30c834306ce13bc02181258e122f6a074c0e90e122fbc56b8b7f1746060c7ad40e98e122fb200fc18502e2162424392650a8a151c28c856b0a561b8400f81e723fe0e3c8c8919b1ffe3e642d487ff102e044426f80b30d6e0a3c8d1861906860d9c11684ef007e010c074870916a22dec5cf826d0366035c76c40e98e122f7a00fc589090e03a400f81250e122b4c56e8ab507760f7427980d720ba1c5477441258e122b6a00fc189024a1c245c38275003d04960c18709024a2dec7ad8b9e8313060c0c481970e122fda0cbc709030e2e920c4c709170106160b892650a8e06143848a8c830b05c493285470a8a162424385190a561b840c2818923fe0e3c8c88fff1f3216a440b81110d6e0a3c8d1861906860d9c277804324ed06263848a48830b03a40c2817302d61c245388a8702160eec1ee84f31e3e41740df83d2830b1c245474171818e05c438181850e122e3c57191ff0e662db45fa819308662ffa0c2c0c702e21c0c3848b8f13fe1c240da8bf4818f031c3818709180905ee5a983af17b903a684c83e51ea604ea063c703018e1c2459740c782e21c0c07480c703ce47fc399864d037a1c245b68baf17ea09d40d9863f08ee3f4c7f680b5090e43fc84c8be907ba3fa2074c0e902f61c245718183030a2ebc0c3c2750a41061613c830d05fe09d47a0417b8e122b8c5b68183075e27fc5fa4179828e150410241738e122a420b8c7090e062a620b2c7751129058e30f820482b7112c16f4159803637dc582413180362dd45e88b9506a60a0c2f3412589e634a208ccbb909e62f1a084cb070c462f0207fcf2d09220b4207ccdef07c903d64228d0681e7188430f8afe81d31c245c740db86de08ca03ac64301de11d436a406f8db21b6c2e9806c806706fc0d34023a2ee46240b1401d8dc60cac270401b806601d41d2803300de006c011827b003a088a03ac03300de006c188822280df006c2808033003601bc148807521c6036c91e831504fa09ec2b386b10601036e12d85dd0a0101d6037803302f648f418a827d04f6159c3588301006601bc0bd83150af60aa2037c023086a006e00d80330d1e008c074401b803600cc1c1868f004648f418a928504f60e8406d8327068a0a2c637806f0fa630bc3838b8680df00cc13d838318de008c13e826121c615f403a85a90532181a00dc0330d1e008c074803307061a3c011857509da48f418a928504c209f413d83a1064e0d141458c6f065a01bc03a80db108e03cc0f88211003614a2079c707164d006e0f8819f0035036e3838b6480eb0cb40c280ff053e2aaa037c68f2336028403a4033804615d41d3844914de00cc00e829480671c341c4806f0aea0e9c011844914de156412e83250f620db4019839705b206dc0c3871080df15d41d38023089229bc2ac87b105220db42bc863706c601bc0c3810880df008c22483890aea0e9c12e832514de01bc1f5825d064a15e453786b90d56023c2c08161026e11bc170406f86c618c413f8de7033500961a7819f032d)))) (q (q (q (ReplayFast.packedGroup 6 0x1bec3908bed02aa2f6a0c9c0e3038e1db437d8721151e055454340b186f218f42af8631013602c40c9861f0a5206ac5904193a1021bec1ee8b0e8163188c058418f8c62015c31f9081031e099c81980b503263a1c84580b107f22f720c9c3dd1511063e1ee8b108163099c03d903301623a9a0bec17d0df62a4c5f88b8917f220ec594417d97ee2a445f78b2703262e1a067c0cf0e6602620b3c56d0c6903d60aa8a1f0415033e067866503ea144c2c640cf819e47fc07a816703ce1ccc0be866516a505f65ad84770a722d9c1f684f307ba0f945b68d951b32058a07ac73301ea47fc0be8b570bba1c0c5a0417d8c7647fc9138b3902ce341c4218721240a19945a640f5a44e47fc07a86fb167903d68ff863b0ac61c0c0be86890bba026c3c486fb0e4603d45b2417d8df602a20b3c433019e47fc5b086fb16bd033e06791ff0cca16245a885a9247a1c2459f40cf88ae033c0b3916923fe0f745ab4167819e4644083919b0136115c8ff856d0e6647f47cc8b5716aa18dc23c855d031e0552067d1ff019e059c9078b5e82cf033c8ff856d23fa16242d4923d0e122d0a067c47d085e0fb48c8919b020e026c22b824f23fe12641dd80cf0c3e3e6440b85970c220f44830822120cd033e0678b6482c3027408a40e3835a05f40b38a41043e0584344809b14b6111431b802705ae10cc2318a571496295452983530d1a33742ae80e282fb059c520821f02c20e3c0be82f707420d6c525852b05f629320beca51043e058452d816714820e3c4cf89bd252610cc52b8a4b14aa1a3427984332526111418a8d6708de41520b0c161149d059e52d81670e12293a0b3c99f0292087c0be8a53035a15ac33892930d4a296c52586dd0a7e187c0b3854514aa16243478ce908ce11c452b8a4d105e20dc2b0810b091a1f5c3dd849b09b106b652e86fb14b505f64ff821e82cf499410f41618e12296a0a2c38b077d049e13d812682570b5c0054127824e0c24005835b07420e0c37d815a824f0c4400540fb8c6e3e6400d40898b2a0512040c6210c3e2b9a02bc22f0c460cfa00cc679153e188456b4011802206b402b800b1b4900461af8011024e04ac0b38511196e02d49164011802205848af401180220204044801921c606b407d8161196e466c2889171019233940be80b71b4905f605f827b0c9a006c1a386310439058600880b11b4900461c0835f02c2059c2888cb702fa028400880e711a104ae0d6835f0426049c0b081670a2232dc050812b00160302093c35f011202042698126832f070c0cb82d086d70bfc1a5836b072630dc0db434381d20c5a0d1c361068617640d1808b06d90e763848290872f06d4384926a872706dc137818305fd0e26314883e86f7070c0d982d086db0c9c643401b803635ba1b4c01b0725002e00d800a8133006c04c43678036147a1b1c01b18110d4600d8d36869f006c6db4347803636721a2c01b18c90ce600d8caa865b006c62b432b8036275a191c01b15d50c7600d89e68613006c5b4430380362fca17fc01b15290bc600d84f885df006c27e42e9803613fa173c01b17390b4600d8b94856b006c5d542b180362eb214fc01b17890a6600d8bfa852b006c5e54291803630020c5c01b03150a3e00d8ad08517006c563428780362852142c01b126909be00d8bd084c7006c5df425b803627da12bc01b16e9094600d8b8a848f006c5c64237803628f2119c01b1475089600d8b2a8447006c582421f80362962108c01b14f5081e00d8a96840b006c54241d3803629920e1c01b168d06de00d8ade836b006c5f2419b80362f4a0b6c01b180d056e00d8b6a827b006c596411980362f6208bc01b16f1042600d8b4e81f3006c58640d783ee363c86340a9803606dc5dc847902122b2406b8bcd0aba0f745e880a90232285c2a2926517aa18ec1bd80f9020e133415a86ef044a0c34420884514fa04f43a2872301aa03c4232820b16ee14140b6919281f3006c0848ac917a2035c5e681b7015204642a2926517aa0dec31d814901f2146c4ff801b17a204642a28bb9142e49945ea86df0aba2f0408b8425095229f43e187230a8221143c784c70ddd02a60548a1681f3006c06b8bcd036e2ee45e88821178212a43e2872102aa47f45e340a98036042456480d7179a15740db8bb907ba2f440548bd50ad620845e0815b033612a43e2872101f2136a0cdc01b17a218dc31f92a51691056e00d8bd101522f542b586a502b618dc31f912f1691056e00d8bd101522f5406b8bcd02b612349078bc682b7006c06b8bcd17a202a45ea856b10422f040db8bb909521f143908109159215741ee84d701f314ac15a40a9803606dc5dc847902122b2406b8bcd07ba2f4431d837b01521a943538b97061a056c0cd84a904162f0404e8485169203e4839419b861a18ec375855d0f8a1c8426b810705e21b648fa83e920f5056e06b8bcd036e2ee41ee84790c760424564837b01521a9c5cb830d0d4a1bac285850309a22d246f783e520f647d436c40a98aba1bbc42188450e421c8c05484d48213006c5e8856d10422f040ad8bc70a72035c5e6848d036e046421291ff169215745dc863f09521f0c3db81b5040e29f492a810882b7006c2198bd081af006c5e88569036e2ee441081c314fa074c5e385850a26285c0ad83d11f5e1c540a1831304d2) (ReplayFast.packedGroup 6 0x2c1d241ad83560fdc73c41ab82c2068420483f51cd90686206840b079d058625586c3081e0ff483a40af82c202bc13e810482cf0a1413781c302ce0a2a0cdcc130cca463a0c7c05d047105fe05a8487063505f60be8e1903da3e8a0bec1e303c239b20b0c0af018f27fc04c40af818e199405740c7801609f406381258626050c01f83a6818f09e413e80c70386048e3848308818f09f4063811585161c240db40c784fa002c13080c704de027431f8313022a1d543b7823d0df606c40d9819b05ba0b4208ac44300e5031e04e863f001612dc13c827d04c21c2417f83a9074e1d54401876f065a08f2057c27904fa0984057800b096e031c04383a70e120c4c4018393065a0ad40b08c690245031e057800b096e021c063827904fa0984142826f03860a2c156826301260e9c1898803028605040b080ed023e1ae42bc84730ade0b8432787a90ca61892057c12524aa021c063827904fa063c0578479022a2aa45618a43158214f41dd863f035a20343db81ab24e1045613c8087024a031c0c780af022a1c0c3848ae282f315a40b9c4e50a264742081d111221a0054004814102760c4c08141158ad606f49328c1302fe0684289918f01b209a40be40af84f2031c043818f024a4954130811502f211f40e0870902e6060c1d7870316da18140de80af038d05ce1b7814914ce2a3c2b2842505f2027429c8e9f0f861c0c190878f1532122c246856b04d205ca0e3cf651c1a3d84609840507a23d520e0c63f0c6e045413c81c10c761c245b641c184f2031c043818f024a06f62b581eb109e05fc277921b034203620bcc11504f2031c043818f02f218fc3848b58832318ec31f8b5a82f3045413c80c7010e063c09292550e1216245468b59016a18140c1809d0381045613c80c7010e063c092827d02f22d0431f809d01521bec5e1856b24ca14ac2898b9304d204545de4179824a09f413c80c724aa064452f8b4302f202a20c8c12508f206420d6c60504fa098433d81ab8c3e02a20c8c37704fa098431f8565084a027474f8191055a02a20bcc4790dba187c0bc86fb168a2d2c2b491d10a2609a2092c087018e09e413e82390356063c0928b3f075e2ec2092c1ad0249063e24280930862063c05d846b24f506b638483af16a106ae9118abe834308541e883250b25059e156826282c3021c1cb80f103860a54168828b0c7e0582078c39d0e120ad417e836a818f059c078800b0a8a09e413e9265034212142438087018e02a437d8bc31596250c1568b4a818f080c0b380f101d6002c2a29265148a031a0d0c16701e21624005416782ce02dc2c481aa82cf068413c81ab02ce121c0a1813b22fe02ec18688268357127400541a1835a068400680090356050c09d8087061a291409a41ad8a8a06aa0d0c1a10357430c00541a18b0a146c25e84bb0ba227fc1ea418f8a8e1a5c410407783f2020c03b842b0cad05562468565084a1f6c0aa417f8ad60cc40fb81fb0b0e3f120bec3e3243617e40f54163a54218b404c40cf819e088c13683228237021c08281630ae60e3c37b8fff0bee009c1f1808700ba117c19e82d7001613bc08d80f882c7021c09cc2330df608da08dc31d04ce0caa044c089107d045e137826d0611034e09e86fb0449033e13382730385021e00f805d010e168c06780b1871e02c2067c45f007e050c18983691ffe002c36680f8807f466c050855308ae03b4073803e810f007c043838101634a14005923c810f0e9c00fc05f010e079c05880cf01a620a40bf83310b1202dc84e801f0626050c06f80770a2a1632069c1e7014202d48938231003d033e93a81f5016a144c8b040b180be021c39980d3019e09b40f3805d016244447d78101820239d47204101834210141fe901081a7034c080873f003d02c602e8087019e09b4058818f0e66079c91391ff084206f47be8052816345a405840f99b5203e480d840f203903e61fe83ff2049021e0439169010e0174058d1ff0b460e3c2b691fd0dee205c2cb83d1231e0362043c08700be033c8ff856d0e6602c408d91490c7e09fc054863104d603cc81940b18e66021c0f3805f019e47fc02e863f0c9a0f94054863101e6420484983fd1d0d021e39981e723fe15b402e8433010e0e3c8c885a3022200a42c486f71ffe205c2d485f70b2e03d430583ac810f017402f8479086649542c680a9060e144c29786dd0df6051c0fa8bc3179e058c5e4405d80ba15b4067805f022e466c04d80f90c7e04e422b8bb51772157436e80b124aa29cc0a3854322d22ec4043848d23fa2eca058c05d022e017c07c813908ae2ed42ae80cf244e2e441b8863f2336026c57e80b122e61dc43de87890e662ec209cc05d00be283407cc11700ba03e48b48098822f05f402e40f980ba03e422b817c81f3017402f817d03ce4a2c8cd801f014208c202ec1b523e61c242b9926b0022017419e833518d6081408480f9022e0b9c0a383550271064e0f3856d0a920b0407384df0cb9063e302817d80be4a749588bba816309b41338afc80bf017c8d380b081eb0aac2d940b180be177404c405fa3fe15b402f84450ce2205c39985f70b2e199419a91fd08de182c04c83150db5017e33291ff0c9a1a2404d83c3020e00441c080cf00be0cd42198733067a05f40c7863d032602c40d58b0b01ea2c4a0d5c1c70eda)) (q (ReplayFast.packedGroup 6 0xb411c81090b1248f41c0856d02fd00b618a80510daa00b436d4051a47a02bc02880ad062a472c2e2860b0bea0c02028d23d04f60c5436c923d015e050402881c5040102b618a82270fee01c4942837f25260cd408c80ad02ae145c3be925c82af1bec5f14119a50a1fdc1bf81090b120c542b491d10a2609dc08c817309d21b6408f911282331b2463b4109836a48f400586fb05ae2f9a008c10921c60042084c0db02ae49aa008c1570232036c9358011051e08e40b583af021105ae06d881b24d5055e945805d0472495406d80ad0df62ee45698b0f06be482414b8b5081b7036c02e8157031e1c245a88ad3075e2f6a06dc0db090a151c3d6929c82af4a7406d928b01b6055c24280770e1205ac0c785db17b505ae94e816b244605d43848b0e82eb1c2406d838d0ad61bd4352818f00062dec537852b17c61e7c038416ba3fe036a0abc58901b71c240da40d7833a1754739829c817f2ec41ec8bb4815b02b49578bba815b2f9c02e823915aa16245f38111090a05ea055c51d0b09029e30c858280ef2a1c4d486fb1512081403b9169150101de54380770e1229ca03bc56b23fa2a0c03b88350ef214ac038929307064934535835d0d1a0a6c07140778e12187c5398467252629aa038c07100ee2e42038c0a717320b9c0888b3700ba08e403840a793fe0b9a03bc709173d01c61d78ab680b3018467b810d233e27ba022d1ff004d003e1bc828d0ddd001e04e82f5111a1dc435287570155000e1b086e1015e0e1c1c680a703ee02b43d282e304aa01dc3218645001e1e9c02c8161008a000c04c80af06c201dc007806100ca02fc2438007150d000e053838d070e1b8405687a505c6190c3d3816102220114001870914e9000e36e80a7071a0e1c37080ad0f4a0b8c32187a703ee02bc12a836100ee003c0b08111008a15ac030818101ae01e4038853f0e12290c30f847700061e8c245852d0a8a29dc2468a6f14f101160b083870dc20e3405687a503ee02bc053836105c6035c03c804501b610940ab81750a860bcc3a487bb25ea11020abc161070e1b841c680ad0f4a07dc0578255014e0d8403b800f00c2060403282e3017e0264243823907ce0abc06c86530455036e022816102220e1c370838d015a1e940fb80af04aa029c1b08077001e0184032805905c6191438480bf0132121c5d8800787ce0d841578145027603641158007054d0116022816102220e1c370838d015a1e940fb80af04aa029c1b08077001e01840c0805905c6035c03c80a901b60d2c0c1816b174609d417e83990f321d140ab809901aa04ea0b5c04502c204440548183071a02bc1c386e1015a1e94053836105c6035c03c85410ca21d243dd8161071a07dc05783870dc202b43d280a706c20b8c06b807902ea06ba022c16102220e1c370838d015a1e940fb80af04aa029c1b08077001e01840c0806500b20b8c06b8079036205ac0548abb15ae0bf42a081870d4a06140d2822b0c3a01140d7859b0f6a0a043bf82d282d7058408883870dc20e3405687a503ee02bc12a80a706c201dc0078061030205ac3848ac082eb187411581a5031105ae0b08111014e0d84057838d070e1b8405687a505c6035c03c81f704aa01dc0078061030218dc2a1861f035e1c243da81870f821ae456284a90cca2afa0b0c3870dc20e3405687a503ee02bc12a80a706c201dc00780610302016417180d700f2190c3d381b10c6e05d40b581610e120a2a0b5c26f04ea29bc0784161869e2a2c0b0870904c5058636e85650c3e11dc2128003035e47bc384859b0f6a29bc16882810f821dfc14a837308ca042c26782da801f003c0d1415b869a0d5c111413d90621d7c1ab86e918be0832092c3470c62074208dc161035606840d68e6a822309ec91e80c681f7198c79140e587aa0f4c2e882648187188c42440b1844a18c41a387aa814b0c2c8da40a18c42094204ac1cf017101a603480951f0607a47dd409583c6076c8154069a016415c0ef8f9080b30e1492f4047815e09fa01fc6df0dba05b2013c027007e04940508027050d00fe01387b1012a011c013803f0e120a1c0728016807f029431883470016009c04a80cf02d6026404380171e920fb4722815303161d6c39683a7071e15cc400803f2322093c64687ff1dc6407c7e8802b00b201a2052c027074e02840588f99014a18a404a91a2816331ac013809503860b4460d81b3004e011c05282630c3e025405783691fa1029604980af058e046a050c709008f011c04ac45f004e0e9a023c02704de011c381816c808f08cc2b9838f004e011c08b811b2156028404d8c8d1f3245243d882910aba205c3088c6b1836085c184863f022202940bb8195065a0c0c14c8cff1a06030a023c027008e05b405784f6808f009c381826e804f009c19a800a804f02c41c08027008e09440de82b500220bfc0a3816d067a089404a8375061102c60de80b1004e004404a86fb01f6081a058c0270df60cf409e402785ae002c19e82e501620cac22f8011004e0c2407d81d2804f0b5c013801105fe466c04d82b506e20a943b5814704ce117c60d800b04a20a0c38b81b31a05009e22f802681f70d640a386dd0df603ec19a802702b6091c37f82b0804f0cd4005923d0c42080c8c881c1004e3e64468820f034e1eaa0e0c2d70162096a0dec7f70616) (ReplayFast.packedGroup 6 0xbdc1d388a7205e3c3409881cd00b207947124053898a00d4001800f062e002c00e82f7074e009c02986d10d4a1acc02d80a90516095c453837302160d4c14182d50f021e1c3bb87b70eae3cb404d806b096a005c07b80d7078e175a035c00f0152002c131853f035e01a603c80b880b7000c007831700160d0c38484b521ea153412880230161014e01a8003001e0c5c00583a7004e03bc92c8017096a43d40b3871f00a6048a01ac00f000600c61868104805b003c1d382610cde09d41b482710dc6190c111816103ee095c016829f025200c435d86d08063003c1d383690dc609d4130866f04e2088c0fb816104ae00b414f812901520d4c5378295071a009c145867500060bdc00e837302160a0c36880ff0d4a01b43ba82d501ae1e1c3ab8f2d013633f477d81dd1c0100b600783a714de0a541c68027051602a400182f708ce0a1c417830d003a0dcc14180fe8053003c38486210c3e088c131809302e1007600782d10e120ad200dc0310021000e001800f0e12006c1118621004e0a2c0a483a704e2007401486bb019600b40e1827f10060ddc1da900b04ae0a4c3b5402d801e007400d83a700521aec06580030e121b1414a8ce9044609c4310802d006a07f40054035821e0a54784821b203e1324813402d8d76043c08384cd089e002c8134029803a003c00187090036088c1388621005209fc1bd92591fa2377c663806a8053007400780030e12006c11182710c420e9c1c686e314de190c14a8029005a00d402d806f00d1016e12681d6806b180c2bb869b001605641a882a0805b0044896860507ba407c83e824d22563b22014c00f074e0074321801b1bbe346c36d401d8006003c384801b04461884013828b074e15e4891829505a2042c014827f0dc600741a2812f1e363c6432d86610c623c5c7898483107d007600783a7003600a413f92a30a3a002c1c6869b00061c248cf86e3004e0a2c2bc829522460b44085802d003a00dc629402d90f618c401681410c6202140df810d2262425401a8ba10aee1b2430a80a3057d00d6008883f08f20722016c4830572004490d84ef067618141ee817d1e4206fc03f4029801e009c001870905160e9c2bc829522460b4408583730036088c138862102b6052436e8029005a08ec0e1402da2460b44111838d0dc625c4199919f03de0cdc19481ff00da00b412b81590a1100b6673869f01be336402d8f088053003c01380030e120a2c1d38579052a448c168810b068a00b200dc0030e12003c1d380af0036070c1c686e303ee00a489189708053000c384800f050e003c1d380030e12006c0e181610052190c01a806e8053000c384800f0036070c0908211074e190c537829502c2095c0fb838d015e009c145807300ea0a7c04a85770c121acc36a868300520bb4168835106e60a0c07f8164805301d409086e3015e094c05281b9048a00a405e822d09061e4a052c3bf00b23d4c09f409580d6191c10486db159e0af2039c0030e12003c00d81c3074e29bc14a86e3015e004412c860507ba00fc7d1904703b6407201fc60b006e171436a402d8af204bc78086631e35006e00780030e12009c00d828b046a00b41b2808f015e0e9c01f91230d7604cc67585a5182617bc05381690da500fe11a836906a20dec04e8c32805b12dc143401b801e000c3848287046a02bc0018709001e0e9c0168369003500b600b86c50ade053200dc0030e12003c31f80af004e0a2c04e8235074e200c1bd82d1186608f43b8875700e63cb416582950d721ac47eb4003801e0e9c01380a9007e024400d80af000612dc1848117100603c401682b4803702541128027036e003c00d80a50725025600783a7015208941398091007e009c05282ff0726176c18180d3056a448c16e844f03fa094c04a40d3801e009c1d380a914de0b1407840a58122092c01f4091801e041201fc00f020a003c1d38027014a0e4c01f8a6f0af20b841f5846e807f00fc005800f015202941ca8d2f004e0e4c1ce808d024a0244163801102a20c62046c027036e15840a4812121ea1aac04b8309053214bc181809d0c7e0232052c03f04a2002c007831f015100fe00783a70152045c1398a6f044a0484074400f807e003c005923d0465003e01f800f07064a14119403f801e00fc05240bf87ba0042052c383004e0d04347923d04b6034c0528363025e31bc903832b230e09c46f940a5814a02fa069d23d004e096c347849306c604bc4f0832b04e218840cf8dea817f448c24985fb083100fe095800e80370a5c184400f801e48f409c400f84c202bc005812704f6034c1ad831103e204e48469285065e33b400d800f02da0ac410386210e4e150c09e876a801f009c1a7801b03e20ce401f86fb056a0cb40db82ff116215941aa809d0ee2003c81b8757059a01ca03bc60d057501c620f811b0021017606c801080a30eec008402d8d623032008c02d01b600445da926b00a22eec2b586b90af201742db851324c9017606d802d1419004606d802d00a22eec935852b031e01c401680db00ba2afc3ce8751106204245dc801100ee0d64217837319ba1a2c30f856102161abc06a87b70eb213142a186dd028e11dc93880bf077212fc5d9410981b600b45d8926b0a8e4a52028c02d01b64ac2016c05113fe00b404c40ad8c5e1b62028d23b005b))) (q (q (ReplayFast.packedGroup 6 0x2c35f407b95f61f645d140778006111413d852b0ad60e0c37c82d7241e01b4057819b182611bc0d48631101217c432081ca80e702bc31880030cca009413d805700ee1934039908b016a1ad203bc63f004901b601380030cca009413d80af058a01b42b48023148a16246348821016a18c4326807700f6015c3fa407b8c7a01fc0d98ff71fe638d47d780111fcd01de318801908b901b6012802700061994057826100da01ec2ae80bf13fe0064039863f00fe01dc33d8a9f10161094319407b80da009c0018665004a02bc1308add1542188403bc07f0c7e01cc39390af0cf501b60018665004a098431f8073013a01fc0d9823d0ee21da43ab87bd10163cb421d867b00da18844ff8bee80db02bc00189ff16290096036800304f602bc03d807722d214ac90782d715da299c5ac8b3d16be0094599407780f601b413d807716d901ee001835f2502427203bc07b00da09ec03b8a6680f701b413d80af15d901de036827b000601dc2c4848516b101de001842f0c4601ec94080af0c6209ec31d864d1d4d01b6001827b015e01dc2b480232552162441080b70c62020432680890c7601dc011827b000615a44108589015e4aa405b8631010219340448191148a19945b08aef14d201fc41d807b166a01b475240899d4e1bec5778a6900f62d6a03bc27b00ee2794057827b00ee2ba400186650b120c5405b8485044e43740a18b570d160c3c53140778006199413d80af00ee162418a8485044e050c0a08631010205bc84c80bf20f239bc008906080ef000c13d809922d21bec4f5406d84f6000c3fb91e906b602bc33283110742022419783cd00ee3fbc35086c90c1646342f9801d02f237b40538b6516be01b415440a781023b22052c0a50e060662052cc050e122f3a051c5451af102862c48002813f1454055409b8f4a0aca04bd01300be404204ac3ed05dd024e1f683bc811f0fb48a7408d87da0ba2042c3ed07bd0046202801080ff18140084079880e004203ac403002101ce23c801080df102c008406d89e60042035c3ff002101a61fe801080bf0fec008405b87e6004202cc3f10021014e1f780108077103c008403585be03d2019c39101d1009e02f80268063022c04f402d8b8e128a014c01102023ebc07c40238006213c35c91d102f2199485f8580803f0c341df401d8286026200bc0cd01a2003e09d80988017050408381430192002c071819301d64a1c945854915362c2458081490dbe27fc57f85390b1247442438b0302aa0042005c9ff0016054c0a38141020e050c064800f0ad614ac332926523fa0044289852f04d204d47a9929301522a6c57f8b0116061b740aa400f80160504083858908e2003c08880170df62a9458c8e8f15d9005e5538aef1d1e2c6a007c0a90df62c22005c665003d000e0078003006a003c00580a90066088c310815b0dba0e9c0149123003a00b41b981490006005c011838d0dc60c4c4b8825702b207bc1388508801700b400783a70052448c00e857900a6042c019800305ee009c384822504e60dac0828313001601a401d803080a70e7414a403b80b206fc0d38c9a8047000c0078029074e005c8cf86cd224615e4013812f06c600c200bc00f020a00cc00780cf074e00a42bc80030626005c01183251bce0b641a386311f06056438480b104a1008e1898579002e448c37b86f318de14443668023193500ce00783a7005215e400180af007600cc048403b815e003c1d3802922460e3437181f712e100ce18980170d561a4c28883310ded00c6018867501f500c6785865b1e0d00b60078027022900a6001800f074e00b40188a6f04ba0c941988029020a02bc18991b7007500a600783a700621b1400e8a6f06d21a5401686370006009c6ef827f005202a40db832d061208940a481051a063f440f883490626416c0504029801e0e9c0188a6f04fe00b46ef83690d2a097436287090052065a018c003001e00c40198053005a17bc0078003004e007418b805b06861c241ce8275036e042c034808f06ca04842d2406984a2451411280b1033e114409b8ef680b7007401980530006003c01686cd0d9e0e9c01380a904ae016c6ef91450f8e088a02dc257050602a41a9828b06e60a5418b82f700b60e3409081f701fe1bd410887430eea146c2888543112a0a7c25e84b901aa0384020815d0f4a01a202dc017012e059a019c00f0066000a029c003001e00d6019800a805b003c001802d00670c4c082402d806a00b40078003074e002c18b803300b61c2414a8a6f0d721ac41bd805280b700cc01a8003001e0c5c005802d074e0a4453786b90d620cb4029c6d11f9e1814339866700223f2c7e88483242100ce01a8003001e0c5c005801d005a009c262805300b60d0c38481b7021600cc3338d451e0e023409b8451068d00ce01a801d004e00b4029805b0e1206dc08582510006003c18b84c50686002c0358225033e00cc228813723123bda019c2510c6202c40198f0880d7002c04686930242352c10c92591935016e262800f003a009c054828b04ae0a7c36e81490ac2042c1a9853b0d1a123402d826324f2337202dc00f015214ec12b868d00b60074141800b0006009c035861d0cce18847838223037e316c144406b84ae1a3429d82f708ce04c441a81590ef2025c44a821080b7003c05480030016) (ReplayFast.packedGroup 6 0x28c0014081830e000a03ec453000501ee2c6800280eb10cc0014073948a000a037d1fd000501b62b4800280d7151400140658ad6000a02fc485000501762c2800280b31524001403b8076404c03c8e40807700ec03a8e3a809f107402e404d8bf200ae884800502950086010804d00564042026c0210056004471e404797821c0c5fa40438bde182c8fa8037000d00fe01f804300da017c830403fa0ce423c02c907880670c94909402fa1264204029906e805b405c80f8053204d008e810901900a640a2010c02f2035004e2b492a70d81001e0f581871825001600189ff000e000c04c80050046004c01080a1090e02d402382a3006600b4026804121fa00fa020c05d105a012201fd21b225a4264851402d80120f9402e8041061a0072010c0030b12000c0038487016a13bc02383850a560c348fa824104be06ec01f40138006001c2a4807d213a208c037832701ce0c340238c9f0f4a008404f80128047026400283050282007408e811301da037c0508007000602dc023809f0135007e834906300d23992002c003013200140508487016e02d40018823213a0ca419280af0c6220f438a8549000e011c945801f23a24664040401f8006152402e90fd04be4744896400580061994002801f00060264522802309de040c0bc40238006291401180af0c6200b403d8076805b02bc318860d0e2a0f4c1e8813b001216547d69109009200b41004049810a012402f806b1cf50126737803b20f100b603280af009d001600f8099000a000c0248613015e18c4032800706260d0c026802d011a01cc0b78088811b04ec0df80e48113483c36882650736128a016c6cf005a09947d74049815e000c3188007008e0c4c1a1804d00ee13bc8cc8187021e01240528e6f099239ea042ce81211e01a483e408180e601ee026870300ad01de03b8e7b1cc601d4740407780ee419c01d906a80ef01e4008908e80e71c54030c0491cde39ec0298e6280930124833806920c10126008805b20f1007e001809900c219940018569000e011c0a0801d023e01240a28249159e007c12186f10b42165430785f50dae149429381f30d450126001801d015e47441138049056e1b24654406180064a04030406f81ba208a030c003013201940a081bf000e011c00e80c90f4a02ec243813500c2089c037816301d64274945814f064a0ca4868825e80df02bc001801d044e0adc0a08065019204d40308007008e01cc34f818900de1c0c31880571d9101be057863100dd01ce057801d056e050403280c9026a0184318803300df0134764406d808641aa027c04d003300640c1804e80cb02840018485090e021c04c404f8186038a026c007015e012e07980a88093144428980ac808701d4029907c8073031c048402f9c82016c809402b80d2014c71d4027812e016403a901a803f04340af400b84ca000a000ce1300023ddc00581ed1f01002e70980271dee012c7bf800b1f0e46041b38f7b003e025420987eb1ef21cc40178c7c803f3dfc709800b1f0e0d9c7bd80111da63de2005c0011eee384c7bf81d51ed2001403491bb1ef5001633280028003384c7bf800100763e040088f7900563b4c7bd40019c2600ac7bd8f7f007200ac7bd80271dee000402791808003384c0008ed100563dec0138ef71efe02543f18691000a4aea000c02b1ef6384c0138ef71efe00047c0803b001610447bc802f0b6a07647b480650c02010c8c080950fca43ac047842f003e0262021c0011f023dfc709802b1ef600ec00584111ef201b403d400b8002460c7c04005858a1002000c02b1ef63dfc70980271dee001466f804300de004400580011ef2171c4718041088e3e1440e83d71ed2126425982eb1f0e460433e85eb059e0bc411f86ac808700ac7bd8e131efe00e62098f7900da0312015ce13004e3bdc0258f7f00d2132c1b380951f0e1f8c8a680850bbe0202013ce1300723dec0158f7f004e3de4008841b0906026201ccf7f1c26009c7bc801100e63e0420a80c11efe384c0138f79002201cc7c0802f008601dc04687e521d6024c2178e13005e3dfc0088c7d009201347578f6900723e7c00e40779c2600bc7bf8011094e3b4401c8eaf009231f2021cf7f1c26009c7bc801100e63e0420a80630e5e442c04a84c52569009e0398f811c263dfc0138069221a3dea013c0731f02384c2098f7b004e3da40ea8f770086384c1b38f7e804f01cc7c084131ef6384c7bf810d004d01ce7098f7f0c06326c0f6810d1eee3e1c7d883671ef5013e8748c9a80573dfc0348f7f00e600ac2658ef7021a3da464d81d50d9a3dda015c073009e02240868f6903aa17b47bb808500ee1ecc7688731005631f2044c141027601de039804f1efe04dc77b84cb00ee02063668f8080f71b2c7c240778bbe02548d7808480e7009c7bf406d894a1c3c86d808c804f0d9c7c34025890e000a005c03b00223e040168f78800f001c0368027004a000c13d80af01421214318801900160b24326819b18260e0c29582d70df206a4404400b804e1994222863f1d0e002c185809909860504849909900d24202005cabd0df62aea003c00313fe01b401280af04c201dc03986fb00f60df4185921d064e002c58c81f1000d002e057802500da01dc03980a10c7a000c13d864d016a1bec03d830b0c620e4404e87d91d8a)) (q (ReplayFast.packedGroup 5 0x2c0088005213602e2005c0050016004c00d801f003300a400c902a8037004c012805f00020f44002803f003500a600c8663212d004e012805f00020f4400286290026005400d401380be18a400a8001004e002c012805f07a2198c83f802920d9002e012805f00020f4400280130c3a002c013c05f0f25004e01280050026007c0134013800a001e00c80050cea196c8194001800a001c868801300320094000800b8cea196c81982b9203201e47234001800a001c86880130032002c2ca80250002425c15c906d002a41fc014c053212100062ca85b10cc640c481585e30dda173c2e58001205e063433e863908d2131405f83e32039006632a866f0cce40b2009c0070022017c00286810026015c00c8703009500660028018802700140098019a47a00e2009c5c30016043c2e28025000a004434085c90b8e001c86885b100be00cc009805120de198c80b4013802609c43d58001206640d40c685e30c721202009cb010e062c8a005c025006e001c868805f000a002c00c82b9009d002e2ca8014800f002c0038011000a019437b8331064a08a40098025006e017c31880188027165402f8025000a445c90d80132211006600c80288017007c0058c13010200dc027400b9826011402f80251f5e1c541e980090f52001c00582c3001d007e0088025009900560088025005500460128005005a0054032806d0022466401080310cde198c0309103003d00c60128015005a01b40089199000a00842f7803480230054036802d00be00940028011009e0f8c314866f00ed005602e801500d6016402f80250062040c04c4031806200b40128041800a00843378060807b008401ac663003d00c600a802500be0e2200ac06b00b200b402f8025009e00d4314863107c64424045801500c6003c07e8f53062600c201ac025005a01dc002866f0021007e01a801f00a600f2013c675004d00b6012805f23e200b401dc00b007100b601682de8017017c012800a802300ec80a90250022390a01ec05b1cf900d683d801f002239c2019c0470e121bec5e1402d80e6184a00bc1bf026a0f4c00b8084803301241e5866b0cb241fc0348e828017013c005801d0282128c86585950aae458c0a2400b80160064002804f006a01d40398041001a00242d5830d02690066002804f001600d403780650a363df4038861d045a00cc05987f9007a020c2e890d1010a00b4171813700ce2874368400b800a48f431880490016012c002808704ea01fc00c8f46801701c4027807d107a03ac3fc85d1001500b602a80848047008c32a802c807f19bc01f40038086000a009c0130005001e0038002810b) (q (ReplayFast.packedGroup 2 0x1cc00e800f0016021c18680168017017c01284a300020f54004800d00e6003c035807b0259000e012801f000600ea000c00b003e0094000802700be0f44020400b80be002c3148015004a00041e880050042017c0058629002a009400083d10069002e0058005004a017c00083d1004619bc331802e8017) (ReplayFast.packedGroup 1 0x508025000a000c003803d00020044012800500e60542003c003000a00242e385cd000e0062004c02500be0f5400484a30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30449 : (runProg 6 (evenMask 217) (s30449,get4 s30449 0) p30449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h39 h56 h64 h68 h72 h80 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30449 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,Z7633,(R u1 Z5 1)⟩,⟨Z1091,(R Z4993 u12 12),Z1091,Z1091⟩,⟨Z1829,(R Z5855 u126 126),Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R Z6773 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4130,Z7787,(R u72 Z275 72)⟩,⟨Z1254,Z5148,Z1254,Z1254⟩,⟨Z2067,Z6156,Z2067,Z2067⟩,⟨(R u113 Z2921 113),(R Z6869 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z509,Z4466,Z509,Z509⟩,⟨(R (R Z1436 u12 12) u60 60),Z5457,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u45 Z2297 45),Z6402,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7332,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z776,(R Z4686 u126 126),Z776,Z776⟩,⟨(R u93 Z1582 93),(R Z5636 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6544 u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3574,Z7506,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7656,(R u65 Z31 65)⟩,⟨Z1135,(R (R Z5019 u12 12) u126 126),Z1135,Z1135⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5984 u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 Z2749 56),(R Z6801 u68 68),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z328 72),Z4207,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1330,Z5216,Z1330,Z1330⟩,⟨Z2145,Z6216,Z2145,Z2145⟩,⟨(R u124 Z2988 124),(R Z6994 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z548,Z4515,Z548,Z548⟩,⟨(R u29 Z1481 29),(R Z5492 u126 126),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2321 109),Z6432,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,Z7364,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z895 20),(R Z4907 u12 12),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5671,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),Z6582,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,(R Z7532 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z7692,(R u65 Z70 65)⟩,⟨Z1173,Z5058,Z1173,Z1173⟩,⟨Z1948,(R Z6016 u68 68),Z1948,Z1948⟩,⟨(R u39 Z2807 39),(R (R Z6822 u68 68) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z4327,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1358,Z5259,Z1358,Z1358⟩,⟨Z2187,Z6278,Z2187,Z2187⟩,⟨(R u124 Z3035 124),Z7146,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4548 u126 126),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1498 93),Z5533,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),(R Z6468 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3430,(R Z7423 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z985 u84 84),(R Z4931 u12 12),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1736,(R Z5723 u126 126),Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z6630 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3680,Z7557,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4083 u12 12),Z7736,(R u65 Z128 65)⟩,⟨Z1201,Z5105,Z1201,Z1201⟩,⟨(R u39 Z1987 39),Z6094,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6842 u68 68),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z489,Z4403,Z489,Z489⟩,⟨Z1394,Z5306,Z1394,Z1394⟩,⟨Z2233,Z6356,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7227,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4603,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),Z5571,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z6504,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3530,(R (R Z7468 u80 80) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4969 u12 12),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1799,Z5773,Z1799,Z1799⟩,⟨(R u49 Z2579 49),Z6668,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3724,Z7583,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7637,(R u65 Z19 65)⟩,⟨Z1114,(R (R Z5000 u12 12) u126 126),Z1114,Z1114⟩,⟨Z1835,(R Z5954 u68 68),Z1835,Z1835⟩,⟨(R u124 Z2668 124),(R (R Z6785 u68 68) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z284 72),Z4155,Z7804,(R u72 Z284 72)⟩,⟨(R u93 Z1287 93),Z5156,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6178,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2942,(R Z6875 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z524,Z4475,Z524,Z524⟩,⟨Z1445,Z5463,Z1445,Z1445⟩,⟨(R u45 Z2304 45),Z6407,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z7338,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨Z793,Z4692,Z793,Z793⟩,⟨(R u93 Z1592 93),Z5642,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6552,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3585,Z7512,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7669 u108 108),(R u1 Z36 1)⟩,⟨Z1142,(R Z5024 u12 12),Z1142,Z1142⟩,⟨(R u109 Z1906 109),(R Z5992 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R Z6808 u68 68),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z334 72),Z4219,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1343,Z5224,Z1343,Z1343⟩,⟨Z2152,Z6226,Z2152,Z2152⟩,⟨(R Z3020 u60 60),Z7029,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z556,Z4526,Z556,Z556⟩,⟨(R u93 Z1486 93),Z5498,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6442,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R Z7400 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z931 u84 84),(R Z4911 u12 12),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5697,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6590,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R Z7539 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4050 u12 12),(R Z7705 u108 108),(R u1 Z89 1)⟩,⟨Z1179,(R Z5071 u126 126),Z1179,Z1179⟩,⟨Z1962,(R Z6024 u68 68),Z1962,Z1962⟩,⟨(R Z2835 u120 120),(R Z6826 u68 68),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4345,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5266 u126 126),Z1369,Z1369⟩,⟨Z2197,(R Z6298 u80 80),Z2197,Z2197⟩,⟨(R u124 Z3080 124),Z7167,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4555,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5540 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6474,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R Z7429 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u20 Z991 20),(R Z4952 u12 12),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1753,Z5737,Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R Z6636 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3686,Z7569,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4094 u12 12),(R Z7750 u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨(R u20 Z1206 20),Z5114,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z2000 39),Z6114,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u56 Z2852 56),(R Z6848 u68 68),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z497,Z4418,Z497,Z497⟩,⟨Z1406,Z5425,Z1406,Z1406⟩,⟨(R Z2238 u108 108),Z6368,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3183,(R Z7258 u108 108),Z3183,Z3183⟩⟩,⟨⟨Z722,Z4619,Z722,Z722⟩,⟨Z1553,(R Z5579 u126 126),Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z6512,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,Z7489,Z3536,Z3536⟩⟩,⟨⟨(R u20 Z1007 20),(R (R Z4977 u12 12) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1815,(R Z5788 u126 126),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z6680,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3730,Z7601,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7643,(R u65 Z23 65)⟩,⟨Z1119,(R Z5005 u12 12),Z1119,Z1119⟩,⟨Z1845,(R Z5964 u68 68),Z1845,Z1845⟩,⟨(R u113 Z2708 113),(R Z6793 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4171,(R Z7819 u108 108),(R u72 Z288 72)⟩,⟨Z1307,(R Z5181 u126 126),Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6194,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2968 u60 60),(R Z6934 u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z539,Z4494,Z539,Z539⟩,⟨(R u124 Z1452 124),Z5472,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z6414,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,Z7343,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4706,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5653,Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z6562,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3594,Z7517,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,Z7676,(R u1 Z40 1)⟩,⟨Z1146,(R (R Z5040 u12 12) u126 126),Z1146,Z1146⟩,⟨Z1930,(R Z6000 u68 68),Z1930,Z1930⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6812 u68 68),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z382 72),Z4232,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1348,Z5237,Z1348,Z1348⟩,⟨Z2159,Z6250,Z2159,Z2159⟩,⟨Z3025,Z7087,Z3025,Z3025⟩⟩,⟨⟨Z562,Z4531,Z562,Z562⟩,⟨(R u93 Z1490 93),Z5516,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6452,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R Z7405 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z936,(R Z4916 u12 12),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5708,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z6604 u108 108),Z2522,Z2522⟩,⟨Z3649,Z7543,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4062 u12 12),(R Z7713 u108 108),(R u1 Z99 1)⟩,⟨Z1190,Z5092,Z1190,Z1190⟩,⟨Z1971,Z6054,Z1971,Z1971⟩,⟨(R Z2839 u103 103),(R (R Z6832 u68 68) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4352,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5272,Z1381,Z1381⟩,⟨Z2205,(R (R Z6323 u80 80) u108 108),Z2205,Z2205⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7203,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4572,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5549 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2381 u126 126),Z6480,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3462,(R Z7439 u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u20 Z995 20),(R Z4956 u12 12),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1759,(R Z5745 u126 126),Z1759,Z1759⟩,⟨(R u113 Z2556 113),(R Z6648 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3710,Z7573,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4102 u12 12),Z7761,(R u65 Z227 65)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5136 u126 126),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2030,Z6130,Z2030,Z2030⟩,⟨(R u56 Z2856 56),(R Z6852 u68 68),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z501,Z4431,Z501,Z501⟩,⟨Z1410,Z5434,Z1410,Z1410⟩,⟨Z2243,Z6378,Z2243,Z2243⟩,⟨(R Z3258 u128 128),Z7285,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z745,Z4652,Z745,Z745⟩,⟨(R u29 Z1564 29),(R Z5596 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6520,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3542,Z7495,Z3542,Z3542⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4982 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5806,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6692,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3737,(R Z7613 u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3845,Z7648,(R u65 Z27 65)⟩,⟨Z1128,(R Z5011 u12 12),Z1128,Z1128⟩,⟨(R Z1865 u108 108),(R Z5974 u68 68),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),(R Z6797 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z298,Z4187,Z7835,Z298⟩,⟨Z1323,(R Z5192 u126 126),Z1323,Z1323⟩,⟨Z2136,(R Z6206 u108 108),Z2136,Z2136⟩,⟨(R u124 Z2975 124),Z6977,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z544,(R Z4507 u126 126),Z544,Z544⟩,⟨(R u29 Z1470 29),(R Z5479 u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R Z6424 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3324,Z7348,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4731 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1627,Z5663,Z1627,Z1627⟩,⟨(R u113 Z2508 113),(R Z6575 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,Z7523,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,Z7688,(R u65 Z66 65)⟩,⟨Z1169,(R Z5046 u12 12),Z1169,Z1169⟩,⟨Z1943,(R Z6008 u68 68),Z1943,Z1943⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6818 u68 68),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),(R Z4248 u126 126),(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1354,Z5253,Z1354,Z1354⟩,⟨(R Z2183 u108 108),Z6270,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3031 124),Z7107,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4535,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1494 93),Z5523,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6460,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3412,(R Z7412 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z979,(R Z4924 u12 12),Z979,Z979⟩,⟨Z1712,(R Z5715 u126 126),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6612,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3674,(R Z7549 u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4074 u12 12),Z7724,(R u1 Z104 1)⟩,⟨Z1197,Z5097,Z1197,Z1197⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨(R u56 Z2844 56),(R Z6836 u68 68),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z483 u12 12),Z4379,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1385,Z5292,Z1385,Z1385⟩,⟨Z2212,(R Z6330 u80 80),Z2212,Z2212⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7215,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z694,Z4595,Z694,Z694⟩,⟨(R u29 Z1510 29),(R Z5557 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),Z6494,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3467,(R Z7450 u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4964 u12 12) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1763,Z5756,Z1763,Z1763⟩,⟨Z2575,Z6660,Z2575,Z2575⟩,⟨Z3718,Z7578,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4115 u12 12) u126 126),(R Z7777 u108 108),Z247⟩,⟨(R u72 Z1230 72),Z5142,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6146,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (R Z6863 u68 68) u108 108),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z505,Z4451,Z505,Z505⟩,⟨Z1414,Z5449,Z1414,Z1414⟩,⟨(R (R Z2265 u12 12) u60 60),Z6387,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3263,Z7312,Z3263,Z3263⟩⟩,⟨⟨(R Z771 u80 80),(R Z4668 u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),Z5612,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2453,Z6534,Z2453,Z2453⟩,⟨Z3566,Z7502,Z3566,Z3566⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4989 u12 12) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5842,Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R (R Z6716 u68 68) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3756,Z7620,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3767,Z7634,(R u1 Z12 1)⟩,⟨Z1095,(R Z4995 u12 12),Z1095,Z1095⟩,⟨Z1832,Z5856,Z1832,Z1832⟩,⟨Z2628,(R (R Z6779 u68 68) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z276 72),Z4146,Z7789,(R u72 Z276 72)⟩,⟨(R u29 Z1255 29),Z5150,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2069 72),Z6158,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2928 113),(R Z6870 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z510,Z4467,Z510,Z510⟩,⟨Z1440,Z5458,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6403,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z7334,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z780,(R Z4687 u126 126),Z780,Z780⟩,⟨(R u93 Z1583 93),Z5637,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6546,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3575,Z7507,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3855,Z7661,(R u65 Z32 65)⟩,⟨Z1137,(R Z5020 u12 12),Z1137,Z1137⟩,⟨Z1871,(R Z5986 u68 68),Z1871,Z1871⟩,⟨(R u56 Z2750 56),(R Z6803 u68 68),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4211,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1332,Z5217,Z1332,Z1332⟩,⟨Z2146,Z6218,Z2146,Z2146⟩,⟨(R Z2997 u126 126),Z6996,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z550,Z4516,Z550,Z550⟩,⟨(R u29 Z1483 29),Z5493,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z6434,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,Z7384,Z3335,Z3335⟩⟩,⟨⟨Z926,(R Z4908 u12 12),Z926,Z926⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5678 u126 126),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),Z6584,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3637,Z7533,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,Z7694,(R u65 Z71 65)⟩,⟨Z1175,Z5062,Z1175,Z1175⟩,⟨Z1949,(R Z6018 u68 68),Z1949,Z1949⟩,⟨Z2828,(R Z6823 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z406,Z4332,Z406,Z406⟩,⟨Z1359,Z5261,Z1359,Z1359⟩,⟨(R Z2188 u108 108),Z6282,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3038,Z7149,Z3038,Z3038⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4549,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1499 93),Z5535,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z6470,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3451,(R Z7424 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z986 u84 84),(R Z4932 u12 12),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1737,Z5724,Z1737,Z1737⟩,⟨(R u113 Z2549 113),(R Z6632 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3682,Z7558,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4084 u12 12),Z7737,(R u65 Z129 65)⟩,⟨(R u20 Z1202 20),Z5109,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z1996 39),Z6102,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6843 u68 68),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z491,Z4404,Z491,Z491⟩,⟨Z1395,(R Z5312 u126 126),Z1395,Z1395⟩,⟨Z2235,Z6358,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7233,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4604,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),Z5572,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6506 u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3531,(R Z7474 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4970 u12 12),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1812 u103 103),(R Z5777 u126 126),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),Z6674,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3725,Z7584,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,Z7638,(R u65 Z20 65)⟩,⟨Z1116,(R Z5001 u12 12),Z1116,Z1116⟩,⟨Z1836,(R Z5956 u68 68),Z1836,Z1836⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z6786 u68 68) u80 80) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4163,Z7808,(R u72 Z285 72)⟩,⟨(R u93 Z1292 93),Z5160,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨Z2946,(R Z6876 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z531,Z4487,Z531,Z531⟩,⟨(R u124 Z1446 124),Z5464,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2306 45),Z6408,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3280 64),Z7339,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R (R Z799 u8 8) u12 12),(R Z4702 u126 126),(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨(R u93 Z1593 93),(R Z5645 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6554,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3589,Z7514,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z7673,(R u1 Z37 1)⟩,⟨Z1143,(R (R Z5027 u12 12) u126 126),Z1143,Z1143⟩,⟨(R u109 Z1917 109),(R Z5994 u68 68),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6809 u68 68),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z340,Z4227,Z340,Z340⟩,⟨Z1344,Z5229,Z1344,Z1344⟩,⟨Z2156,Z6238,Z2156,Z2156⟩,⟨(R Z3022 u60 60),(R Z7076 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z559,Z4527,Z559,Z559⟩,⟨(R u93 Z1487 93),(R Z5501 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6444,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,(R Z7401 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z932 u84 84),(R Z4912 u12 12),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5700 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6592,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,Z7540,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4051 u12 12),Z7706,(R u1 Z90 1)⟩,⟨Z1180,Z5089,Z1180,Z1180⟩,⟨Z1963,Z6034,Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6829 u68 68),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4347,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,Z5267,Z1370,Z1370⟩,⟨Z2198,(R Z6300 u80 80),Z2198,Z2198⟩,⟨(R u124 Z3082 124),(R Z7192 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4563,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5541,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6475,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,(R Z7430 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u20 Z992 20),(R Z4953 u12 12),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1755,Z5738,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z6638 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3688,Z7570,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4095 u12 12),Z7754,(R u1 Z195 1)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5117,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u39 Z2001 39),Z6118,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2853 56),(R (R Z6849 u68 68) u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z498,Z4419,Z498,Z498⟩,⟨Z1407,Z5426,Z1407,Z1407⟩,⟨(R Z2239 u108 108),Z6370,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3211,Z7260,Z3211,Z3211⟩⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨(R u29 Z1554 29),Z5580,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z6514,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3538,Z7490,Z3538,Z3538⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4978 u12 12),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1817 u103 103),Z5797,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z6682,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3732,Z7606,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R Z7645 u108 108),(R u65 Z24 65)⟩,⟨Z1121,(R Z5006 u12 12),Z1121,Z1121⟩,⟨Z1847,(R Z5966 u68 68),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z6794 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4172,(R Z7823 u108 108),(R u72 Z289 72)⟩,⟨Z1309,Z5182,Z1309,Z1309⟩,⟨(R u109 Z2116 109),Z6198,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2969 u60 60),Z6951,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z541,Z4495,Z541,Z541⟩,⟨(R u124 Z1455 124),Z5474,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6416,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,Z7345,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4707,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1624 64),Z5654,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2505 49),Z6572,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3595,Z7518,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7678,(R u1 Z42 1)⟩,⟨Z1147,(R Z5041 u12 12),Z1147,Z1147⟩,⟨Z1934,(R (R Z6002 u68 68) u108 108),Z1934,Z1934⟩,⟨(R Z2785 u126 126),(R Z6813 u68 68),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z383 72),Z4235,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1349,Z5242,Z1349,Z1349⟩,⟨Z2171,Z6254,Z2171,Z2171⟩,⟨(R u124 Z3026 124),Z7090,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z563,Z4532,Z563,Z563⟩,⟨(R u93 Z1491 93),(R Z5519 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6454,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3373,(R Z7406 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4919 u12 12) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5710,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6606,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3651,Z7544,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4066 u12 12),(R Z7714 u108 108),(R u1 Z101 1)⟩,⟨Z1193,Z5093,Z1193,Z1193⟩,⟨Z1972,Z6062,Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R Z6833 u68 68),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z455,(R Z4362 u126 126),Z455,Z455⟩,⟨Z1382,(R Z5275 u126 126),Z1382,Z1382⟩,⟨Z2209,(R Z6326 u80 80),Z2209,Z2209⟩,⟨(R (R u124 Z3100 124) u128 128),Z7207,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z671,(R Z4583 u126 126),Z671,Z671⟩,⟨(R u29 Z1507 29),Z5550,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z6482,Z2382,Z2382⟩,⟨Z3463,(R (R Z7446 u80 80) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u20 Z996 20),(R Z4957 u12 12),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1760,Z5746,Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6654,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3712,Z7574,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4103 u12 12),(R Z7769 u108 108),(R u65 Z232 65)⟩,⟨(R u56 Z1216 56),Z5138,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z2031 39),Z6132,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6853 u68 68),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z502,Z4435,Z502,Z502⟩,⟨Z1411,Z5437,Z1411,Z1411⟩,⟨Z2244,Z6382,Z2244,Z2244⟩,⟨(R Z3259 u128 128),(R Z7295 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z747,Z4655,Z747,Z747⟩,⟨(R u29 Z1565 29),Z5598,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z6524,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3543,Z7496,Z3543,Z3543⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4984 u12 12),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1822,(R Z5809 u126 126),Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6694,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3738,(R Z7614 u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R Z7653 u108 108),(R u65 Z28 65)⟩,⟨Z1132,(R Z5014 u12 12),Z1132,Z1132⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5978 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2731,(R Z6798 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z300,Z4194,Z7844,Z300⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨Z2138,Z6210,Z2138,Z2138⟩,⟨(R u124 Z2976 124),Z6982,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z545,Z4510,Z545,Z545⟩,⟨(R u29 Z1473 29),Z5480,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6426,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,Z7349,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4732 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1643,Z5666,Z1643,Z1643⟩,⟨(R u113 Z2509 113),(R Z6576 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3616,Z7526,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,Z7689,(R u65 Z67 65)⟩,⟨Z1170,(R (R Z5049 u12 12) u126 126),Z1170,Z1170⟩,⟨Z1945,(R Z6010 u68 68),Z1945,Z1945⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6819 u68 68),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4251,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1355,(R Z5256 u126 126),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z6272,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3032 124),Z7123,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4536,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5527,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6462,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3417,(R Z7415 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z980,(R Z4926 u12 12),Z980,Z980⟩,⟨Z1723,Z5716,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6616,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,Z7552,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4075 u12 12),Z7725,(R u65 Z125 65)⟩,⟨Z1198,(R Z5100 u126 126),Z1198,Z1198⟩,⟨Z1976,Z6082,Z1976,Z1976⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6839 u68 68),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z485 u12 12),Z4384,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1386,(R Z5296 u126 126),Z1386,Z1386⟩,⟨Z2214,(R Z6336 u80 80),Z2214,Z2214⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7217,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨Z695,Z4596,Z695,Z695⟩,⟨(R u93 Z1527 93),Z5558,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6498,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3471,(R (R Z7454 u80 80) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4965 u12 12),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1765,(R Z5759 u126 126),Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6662,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3719,Z7580,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4116 u12 12) u126 126),(R Z7778 u108 108),Z267⟩,⟨(R u72 Z1235 72),Z5143,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6148,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2863 56),(R (R Z6864 u68 68) u108 108),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z506,Z4452,Z506,Z506⟩,⟨(R u20 Z1415 20),(R Z5452 u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6390,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7314,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4671,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5615 u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2454 64),Z6536,(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3568,Z7503,Z3568,Z3568⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4990 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,(R Z5845 u126 126),Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R Z6726 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3758,Z7623,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3771,Z7635,(R u1 Z14 1)⟩,⟨Z1098,(R Z4996 u12 12),Z1098,Z1098⟩,⟨Z1833,(R Z5862 u126 126),Z1833,Z1833⟩,⟨(R u56 (R u20 Z2647 20) 56),(R (R Z6780 u68 68) u80 80),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4147,(R Z7797 u108 108),(R u72 Z277 72)⟩,⟨(R u93 Z1281 93),Z5152,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2071 72),Z6162,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2933 113),(R Z6871 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z511,Z4470,Z511,Z511⟩,⟨Z1442,Z5459,Z1442,Z1442⟩,⟨(R u45 Z2299 45),Z6404,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3274 64),(R Z7336 u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z781,Z4689,Z781,Z781⟩,⟨(R u93 Z1590 93),Z5638,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6548,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3577,Z7509,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3856,(R Z7667 u108 108),(R u65 Z34 65)⟩,⟨Z1138,(R Z5022 u12 12),Z1138,Z1138⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5988 u68 68),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2754,(R Z6806 u68 68),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z331 72),Z4215,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1335,(R Z5220 u126 126),Z1335,Z1335⟩,⟨Z2150,Z6220,Z2150,Z2150⟩,⟨Z2999,Z7022,Z2999,Z2999⟩⟩,⟨⟨Z551,Z4518,Z551,Z551⟩,⟨(R u93 Z1484 93),Z5494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6436,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,Z7390,Z3337,Z3337⟩⟩,⟨⟨Z927,(R Z4909 u12 12),Z927,Z927⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5691 u126 126),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),Z6586,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,Z7534,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3884,(R Z7698 u108 108),(R Z87 u68 68)⟩,⟨Z1177,Z5063,Z1177,Z1177⟩,⟨Z1950,(R Z6020 u68 68),Z1950,Z1950⟩,⟨Z2831,(R Z6824 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z408 1),Z4334,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,Z5262,Z1360,Z1360⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,⟨Z3044,Z7163,Z3044,Z3044⟩⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨Z1500,Z5536,Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z6471,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3452,(R Z7426 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z988,(R (R Z4935 u12 12) u126 126),Z988,Z988⟩,⟨Z1749,Z5733,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z6634 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3683,Z7559,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4086 u12 12),(R Z7748 u108 108),(R u65 Z130 65)⟩,⟨Z1203,Z5110,Z1203,Z1203⟩,⟨(R u39 Z1998 39),Z6106,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2850 56),(R Z6844 u68 68),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z492,(R Z4414 u126 126),Z492,Z492⟩,⟨Z1396,Z5421,Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z6362,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7235,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4614 u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5575 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6508 u108 108),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3533,(R Z7475 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4973 u12 12),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1813 u103 103),(R Z5781 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),Z6676,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3726,Z7585,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,Z7640,(R u65 Z21 65)⟩,⟨Z1117,(R Z5002 u12 12),Z1117,Z1117⟩,⟨Z1837,(R Z5958 u68 68),Z1837,Z1837⟩,⟨Z2681,(R (R Z6787 u68 68) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z286 72),Z4165,Z7810,(R u72 Z286 72)⟩,⟨(R u93 Z1293 93),(R Z5163 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6186,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,(R Z6878 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z534 u12 12),Z4490,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u124 Z1449 124),Z5468,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2309 45),Z6410,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7340,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4703 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z5646,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z6556,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,(R Z7515 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z7674,(R u1 Z38 1)⟩,⟨Z1144,(R Z5028 u12 12),Z1144,Z1144⟩,⟨(R Z1920 u103 103),(R Z5996 u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6810 u68 68),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z343,Z4229,Z343,Z343⟩,⟨Z1345,Z5230,Z1345,Z1345⟩,⟨Z2157,Z6242,Z2157,Z2157⟩,⟨(R Z3023 u60 60),(R Z7078 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z560,Z4528,Z560,Z560⟩,⟨(R u93 Z1488 93),Z5502,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6450,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,(R Z7403 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z933 u84 84),(R Z4914 u12 12),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5701,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6594,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3645,Z7541,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4054 u12 12),Z7707,(R u1 Z91 1)⟩,⟨Z1181,Z5090,Z1181,Z1181⟩,⟨Z1966,Z6046,Z1966,Z1966⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6830 u68 68),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z5270,Z1376,Z1376⟩,⟨Z2199,(R Z6302 u80 80),Z2199,Z2199⟩,⟨(R u124 Z3087 124),(R (R Z7195 u80 80) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4564,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),Z5542,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z6476,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,(R Z7431 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z993 20),(R Z4954 u12 12),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1756,(R Z5741 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z6640 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3707,(R Z7571 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4098 u12 12),Z7755,(R u65 Z221 65)⟩,⟨(R u56 Z1210 56),(R Z5125 u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z2002 39),Z6122,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6850 u68 68),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z499,Z4426,Z499,Z499⟩,⟨Z1408,(R Z5429 u126 126),Z1408,Z1408⟩,⟨(R Z2240 u108 108),Z6372,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3216 64),(R Z7265 u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z729,Z4649,Z729,Z729⟩,⟨(R u29 Z1555 29),(R Z5586 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z6516,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3539,Z7493,Z3539,Z3539⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4980 u12 12),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1818,(R Z5800 u126 126),Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6684,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3733,Z7608,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,Z7646,(R u65 Z25 65)⟩,⟨Z1122,(R Z5007 u12 12),Z1122,Z1122⟩,⟨Z1850,(R Z5968 u68 68),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z6795 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z291,(R Z4182 u126 126),(R Z7825 u108 108),Z291⟩,⟨Z1316,(R Z5185 u126 126),Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6200,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u60 60),Z6954,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z542,Z4496,Z542,Z542⟩,⟨(R u124 Z1458 124),Z5475,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z6420,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R Z7346 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4708,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1625 64),Z5658,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2506 113),(R Z6573 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,Z7519,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,Z7679,(R u1 Z44 1)⟩,⟨Z1148,(R Z5042 u12 12),Z1148,Z1148⟩,⟨Z1936,(R (R Z6004 u68 68) u108 108),Z1936,Z1936⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6814 u68 68),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4246 u126 126),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1352,(R Z5245 u126 126),Z1352,Z1352⟩,⟨Z2180,Z6258,Z2180,Z2180⟩,⟨(R u124 Z3029 124),Z7091,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z564,Z4533,Z564,Z564⟩,⟨(R u93 Z1492 93),Z5520,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z6456,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3375,(R Z7407 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u20 Z942 20),(R Z4920 u12 12),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5711,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6608,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3671,(R Z7547 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4070 u12 12),(R Z7715 u108 108),(R u1 Z102 1)⟩,⟨Z1195,Z5095,Z1195,Z1195⟩,⟨Z1973,Z6072,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6834 u68 68),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z459,Z4366,Z459,Z459⟩,⟨Z1383,Z5276,Z1383,Z1383⟩,⟨Z2210,(R Z6328 u80 80),Z2210,Z2210⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7211,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z682,(R Z4584 u126 126),Z682,Z682⟩,⟨(R u29 Z1508 29),Z5552,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6484,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3464,(R Z7447 u80 80),Z3464,Z3464⟩⟩,⟨⟨(R u20 Z997 20),(R Z4960 u12 12),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1761,(R Z5752 u126 126),Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3715,Z7575,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4104 u12 12),Z7770,(R u65 Z233 65)⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5139,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u39 Z2032 39),Z6134,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R Z6856 u68 68) u108 108),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z503,Z4447,Z503,Z503⟩,⟨Z1412,Z5438,Z1412,Z1412⟩,⟨Z2247,Z6383,Z2247,Z2247⟩,⟨(R Z3260 u128 128),(R Z7302 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z748,(R Z4666 u126 126),Z748,Z748⟩,⟨(R u29 Z1566 29),Z5603,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z6526,Z2435,Z2435⟩,⟨Z3563,Z7498,Z3563,Z3563⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4985 u12 12),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1823,(R Z5816 u126 126),Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3739,Z7618,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,Z7654,(R u65 Z29 65)⟩,⟨Z1133,(R Z5015 u12 12),Z1133,Z1133⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5980 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2734,(R (R Z6799 u68 68) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u39 Z320 39),Z4195,Z7846,(R u39 Z320 39)⟩,⟨Z1328,Z5212,Z1328,Z1328⟩,⟨Z2139,Z6212,Z2139,Z2139⟩,⟨(R u124 Z2986 124),(R Z6985 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z546,Z4511,Z546,Z546⟩,⟨(R u29 Z1474 29),Z5488,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6428,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3326,Z7350,Z3326,Z3326⟩⟩,⟨⟨Z883,(R Z4904 u12 12),Z883,Z883⟩,⟨(R Z1653 u80 80),Z5667,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),Z6578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,Z7528,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R Z7690 u108 108),(R u65 Z68 65)⟩,⟨Z1171,(R Z5050 u12 12),Z1171,Z1171⟩,⟨Z1946,(R Z6012 u68 68),Z1946,Z1946⟩,⟨(R u56 Z2796 56),(R Z6820 u68 68),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z4314,(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1356,Z5257,Z1356,Z1356⟩,⟨(R Z2185 u108 108),Z6274,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3033 124),Z7124,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4546 u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),(R Z5530 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6464,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3422,(R Z7417 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z983 u84 84),(R Z4927 u12 12),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1734,Z5719,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6620,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3677,Z7553,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4078 u12 12),(R Z7734 u108 108),(R u65 Z126 65)⟩,⟨Z1199,Z5101,Z1199,Z1199⟩,⟨(R u39 Z1983 39),Z6088,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2846 56),(R Z6840 u68 68),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z486,Z4395,Z486,Z486⟩,⟨Z1388,(R Z5301 u126 126),Z1388,Z1388⟩,⟨Z2215,Z6350,Z2215,Z2215⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7220 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z696,Z4599,Z696,Z696⟩,⟨(R u93 Z1528 93),Z5567,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6500,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3527,(R Z7463 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4966 u12 12),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u39 Z1770 39),Z5760,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2577 49),Z6664,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3721,(R Z7581 u108 108),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4119 u12 12),Z7782,(R Z270 u8 8)⟩,⟨(R u72 Z1241 72),(R Z5146 u126 126),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u56 Z2042 56),Z6150,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2895 49),(R (R Z6865 u68 68) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z507,(R Z4462 u126 126),Z507,Z507⟩,⟨(R u20 Z1418 20),Z5454,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6394,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u64 Z3267 64),Z7315,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4672,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z5620,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2455 64),Z6540,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3570,Z7504,Z3570,Z3570⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4991 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z5846,Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z6743 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3759,Z7624,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R Z7636 u108 108),(R u1 Z18 1)⟩,⟨Z1101,(R Z4997 u12 12),Z1101,Z1101⟩,⟨Z1834,(R Z5868 u126 126),Z1834,Z1834⟩,⟨(R u124 Z2662 124),(R (R Z6782 u68 68) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z282,Z4151,(R Z7800 u108 108),Z282⟩,⟨(R u93 Z1286 93),(R Z5155 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2074 72),Z6170,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2934 113),(R Z6874 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4471,Z512,Z512⟩,⟨(R u124 Z1443 124),(R Z5462 u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2301 45),Z6406,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7337,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z787,Z4691,Z787,Z787⟩,⟨(R u93 Z1591 93),(R Z5641 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6550,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3578,Z7510,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3857,(R Z7668 u108 108),Z35⟩,⟨Z1140,(R Z5023 u12 12),Z1140,Z1140⟩,⟨(R u109 Z1905 109),(R Z5990 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R Z6807 u68 68),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z332 72),Z4216,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1336,Z5221,Z1336,Z1336⟩,⟨Z2151,Z6222,Z2151,Z2151⟩,⟨Z3018,Z7027,Z3018,Z3018⟩⟩,⟨⟨Z555,Z4519,Z555,Z555⟩,⟨(R u93 Z1485 93),(R Z5497 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6438,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R Z7398 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z930 u84 84),(R Z4910 u12 12),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5696 u126 126),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),Z6588,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,Z7535,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z7699,Z88⟩,⟨Z1178,Z5068,Z1178,Z1178⟩,⟨Z1951,(R Z6022 u68 68),Z1951,Z1951⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6825 u68 68),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4336,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1368,Z5263,Z1368,Z1368⟩,⟨Z2192,(R Z6294 u80 80),Z2192,Z2192⟩,⟨Z3051,Z7165,Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4551,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5537,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6472,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3454,(R Z7428 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u20 Z990 20),(R Z4936 u12 12),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1751,(R Z5736 u126 126),Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R Z6635 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3684,Z7567,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4087 u12 12),(R Z7749 u108 108),(R Z139 u68 68)⟩,⟨(R u56 Z1205 56),(R Z5113 u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1999 39),(R Z6112 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6845 u68 68),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z496,(R Z4415 u126 126),Z496,Z496⟩,⟨Z1402,Z5422,Z1402,Z1402⟩,⟨(R Z2237 u108 108),Z6366,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3169 64),(R Z7250 u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4615 u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1552 u126 126),Z5576,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2398 45),Z6510,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3534,(R Z7479 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u20 Z1006 20),(R Z4974 u12 12),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1814 u103 103),Z5782,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z6678,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3729,Z7593,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z7641,(R u65 Z22 65)⟩,⟨Z1118,(R Z5003 u12 12),Z1118,Z1118⟩,⟨Z1838,(R Z5962 u68 68),Z1838,Z1838⟩,⟨(R u49 Z2682 49),(R (R Z6788 u68 68) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4167,(R Z7818 u108 108),(R u72 Z287 72)⟩,⟨Z1304,(R Z5176 u126 126),Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z6190,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2967 u60 60),Z6896,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4492,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1451,(R Z5471 u126 126),Z1451,Z1451⟩,⟨(R u45 Z2312 45),Z6412,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,Z7341,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4704 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R Z5652 u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z6558,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3593,Z7516,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7675,(R u1 Z39 1)⟩,⟨Z1145,(R Z5036 u12 12),Z1145,Z1145⟩,⟨Z1924,(R Z5998 u68 68),Z1924,Z1924⟩,⟨(R Z2783 u120 120),(R (R Z6811 u68 68) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4231,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R Z5233 u126 126),Z1347,Z1347⟩,⟨Z2158,Z6246,Z2158,Z2158⟩,⟨(R Z3024 u60 60),Z7083,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z561,Z4530,Z561,Z561⟩,⟨(R u93 Z1489 93),(R Z5508 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6451,Z2329,Z2329⟩,⟨Z3355,(R (R Z7404 u80 80) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z934,(R Z4915 u12 12),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5707 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6596,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3647,Z7542,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4055 u12 12),Z7709,(R u1 Z92 1)⟩,⟨Z1184,Z5091,Z1184,Z1184⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6831 u68 68),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4351,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z5271,Z1380,Z1380⟩,⟨Z2203,(R Z6304 u80 80),Z2203,Z2203⟩,⟨(R u124 Z3093 124),(R Z7199 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4567,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5546,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6478,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3460,(R Z7438 u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u20 Z994 20),(R Z4955 u12 12),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1757,Z5742,Z1757,Z1757⟩,⟨(R u113 Z2555 113),(R Z6642 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3708,Z7572,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4099 u12 12),Z7759,(R u65 Z226 65)⟩,⟨(R u20 Z1212 20),Z5128,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z2003 39),Z6126,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z6851 u68 68),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z500,Z4427,Z500,Z500⟩,⟨Z1409,Z5430,Z1409,Z1409⟩,⟨Z2241,(R Z6374 u108 108),Z2241,Z2241⟩,⟨Z3237,Z7279,Z3237,Z3237⟩⟩,⟨⟨Z741,Z4651,Z741,Z741⟩,⟨(R u29 Z1556 29),Z5593,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z6518,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3540,(R Z7494 u108 108),Z3540,Z3540⟩⟩,⟨⟨Z1042,(R Z4981 u12 12),Z1042,Z1042⟩,⟨Z1820,(R Z5805 u126 126),Z1820,Z1820⟩,⟨(R u113 Z2602 113),Z6690,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3735,(R Z7612 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,Z7647,(R u65 Z26 65)⟩,⟨Z1124,(R (R Z5010 u12 12) u126 126),Z1124,Z1124⟩,⟨Z1856,(R (R Z5970 u68 68) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z6796 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z293,(R Z4183 u126 126),Z7833,Z293⟩,⟨Z1322,Z5186,Z1322,Z1322⟩,⟨Z2133,Z6204,Z2133,Z2133⟩,⟨(R Z2972 u60 60),Z6959,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z543,(R Z4506 u126 126),Z543,Z543⟩,⟨(R Z1460 u84 84),Z5476,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),(R Z6422 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,Z7347,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4730 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1626 64),(R Z5661 u126 126),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2507 113),(R Z6574 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,Z7522,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,Z7680,(R u1 Z45 1)⟩,⟨Z1160,(R (R Z5045 u12 12) u126 126),Z1160,Z1160⟩,⟨Z1937,(R Z6006 u68 68),Z1937,Z1937⟩,⟨Z2787,(R Z6815 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z395 72),(R Z4247 u126 126),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1353,Z5248,Z1353,Z1353⟩,⟨Z2182,(R Z6266 u108 108),Z2182,Z2182⟩,⟨(R u124 Z3030 124),Z7104,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z594,Z4534,Z594,Z594⟩,⟨(R u93 Z1493 93),Z5522,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6458,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3385,(R Z7411 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z943 20),(R Z4922 u12 12),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5712,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6610,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3672,(R Z7548 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4071 u12 12),Z7718,(R u1 Z103 1)⟩,⟨Z1196,Z5096,Z1196,Z1196⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R u56 Z2843 56),(R Z6835 u68 68),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z478,Z4378,Z478,Z478⟩,⟨Z1384,(R Z5283 u126 126),Z1384,Z1384⟩,⟨Z2211,(R Z6329 u80 80),Z2211,Z2211⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7212,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z692,Z4587,Z692,Z692⟩,⟨(R u29 Z1509 29),Z5553,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6486,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3465,(R Z7448 u80 80),Z3465,Z3465⟩⟩,⟨⟨(R u20 Z998 20),(R Z4961 u12 12),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1762,Z5754,Z1762,Z1762⟩,⟨Z2574,Z6658,Z2574,Z2574⟩,⟨Z3716,Z7576,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4114 u12 12) u126 126),(R Z7776 u108 108),Z244⟩,⟨Z1229,Z5141,Z1229,Z1229⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6142 u108 108),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2859 56),(R Z6857 u68 68),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z504,Z4450,Z504,Z504⟩,⟨Z1413,(R Z5441 u126 126),Z1413,Z1413⟩,⟨Z2253,Z6386,Z2253,Z2253⟩,⟨(R Z3261 u128 128),Z7308,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z750,(R Z4667 u126 126),Z750,Z750⟩,⟨(R u29 Z1567 29),(R Z5606 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2452 64),Z6528,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3564,Z7501,Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4986 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R Z5841 u126 126),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6702,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3741,Z7619,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3852,Z7655,(R u65 Z30 65)⟩,⟨Z1134,(R Z5016 u12 12),Z1134,Z1134⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5982 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2748 56),(R Z6800 u68 68),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4203,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1329,Z5213,Z1329,Z1329⟩,⟨Z2144,Z6214,Z2144,Z2144⟩,⟨(R u124 Z2987 124),Z6987,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z547,Z4514,Z547,Z547⟩,⟨(R u29 Z1477 29),Z5489,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6430,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R Z7363 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u20 Z894 20),(R Z4906 u12 12),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1654 u128 128),(R Z5670 u126 126),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),Z6580,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,Z7531,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7691,(R u65 Z69 65)⟩,⟨Z1172,(R (R Z5056 u12 12) u126 126),Z1172,Z1172⟩,⟨Z1947,(R Z6014 u68 68),Z1947,Z1947⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6821 u68 68),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z4326,(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1357,Z5258,Z1357,Z1357⟩,⟨(R Z2186 u108 108),Z6276,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3034 124),Z7133,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4547 u126 126),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1497 93),Z5532,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),(R Z6466 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3427,(R Z7418 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z984 u84 84),(R Z4930 u12 12),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1735,Z5720,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6624,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3679,Z7554,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4079 u12 12),Z7735,(R u65 Z127 65)⟩,⟨Z1200,Z5104,Z1200,Z1200⟩,⟨(R u39 Z1984 39),Z6090,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2847 56),(R (R Z6841 u68 68) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z488,Z4402,Z488,Z488⟩,⟨Z1391,(R Z5305 u126 126),Z1391,Z1391⟩,⟨Z2232,Z6354,Z2232,Z2232⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7224,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z714,Z4602,Z714,Z714⟩,⟨(R u93 Z1529 93),(R Z5570 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z6502,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3528,(R Z7465 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4968 u12 12),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1789,(R Z5772 u126 126),Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6666,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3722,Z7582,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z273 u8 8),Z4123,Z7783,(R Z273 u8 8)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5147,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u56 Z2047 56),Z6154,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u49 Z2901 49),(R (R Z6866 u68 68) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z508,(R Z4463 u126 126),Z508,Z508⟩,⟨(R u20 Z1424 20),Z5455,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6401,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u64 Z3268 64),Z7320,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4675,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5623 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2457,(R Z6542 u108 108),Z2457,Z2457⟩,⟨Z3572,(R Z7505 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4992 u12 12),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,(R Z5852 u126 126),Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z6761 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3763,Z7625,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30449 ok30449)
