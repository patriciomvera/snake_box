import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s38674 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 140747018469390) (lf 57349)) (node (lf 1269907) (lf 954863182198366262) (lf 1269907) (lf 1269907)) (node (lf 140750441922748) (lf 9371846795140289593372) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 891797947900542990) (lf 1892455) (lf 1892455))) (node (node (lf 40133852274697) (lf 3506557) (lf 12348686392) (lf 40133852274697)) (node (lf 15772016811) (lf 6641539514444890226704) (lf 15772016811) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 139649520484396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192058031) (lf 16846225512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938927759) (lf 1143997876691820568) (lf 1153040264211398712) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 6346382606463792283672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7986634775) (lf 1080987067414741036) (lf 7986634775) (lf 7986634775)) (node (lf 17248985321) (lf 138001863278660) (lf 17248985321) (lf 17248985321))) (node (node (lf 117110136348821) (lf 11678277678) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 1080969473886257176) (lf 516147) (lf 516147)) (node (lf 1826975) (lf 1080980472223924296) (lf 1826975) (lf 1826975)) (node (lf 3162383) (lf 1153003977105915912) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3408215) (lf 891794095449096212) (lf 1335435)) (node (lf 10551960982613777399822) (lf 131954483134528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14295834821) (lf 6420241643651337650206) (lf 14295834821) (lf 14295834821)) (node (lf 16040911015) (lf 738675560972320788) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803497552822404) (lf 774698303698001936) (lf 17181491270) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 16107307024) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845455) (lf 105565330604086) (lf 16040845455) (lf 16040845455)) (node (lf 1153054011731837160) (lf 1130504672546062372) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361898505) (lf 878301993364799516) (lf 8560262136579375169606) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 7379409281792660979736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622493385) (lf 1080969475362652206) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089211) (lf 1130531063107223622) (lf 2089211) (lf 2089211))) (node (node (lf 3691241495) (lf 1966243) (lf 3691241495) (lf 3691241495)) (node (lf 2056363) (lf 7379409283991684235292) (lf 2056363) (lf 2056363)) (node (lf 140752589652184) (lf 882790748243132424) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359007) (lf 828737103596027912) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 6789140491931134230550) (lf 9463472261)) (node (lf 29140078338053) (lf 1144030862041055299) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 6715425577628246376478) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 16845553686) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887652997285959254020) (lf 131952335257616) (lf 17181868148) (lf 9887652997285959254020)) (node (lf 131404458745999) (lf 8264925050528321617936) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 16107962464) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 140748495478820) (lf 7852433461) (lf 7852433461))) (node (node (lf 3422740499) (lf 1144021518205829148) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 6641602569237720039448) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 8265006135112823734324) (lf 2056413) (lf 2056413)) (node (lf 9445881521099197104318) (lf 17181139024) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31337759301653) (lf 1144021519279570988) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 6641602571436743295004) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 1130484879725854732) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 1153049057083326472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 101166076067876) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 1080947483116503056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 7822320294045380313118) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 11141341222) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11611119757) (lf 819738699561877528) (lf 8560262117887677497380) (lf 11611119757)) (node (lf 92487031301390908245950482) (lf 7379562399781945344016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771141) (lf 1080962878158569516) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783975) (lf 140748628738075) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801187861) (lf 878307491057238046) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542169) (lf 6715425574329711493144) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843421) (lf 9371810780636921724982) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 1152998479547695112) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507017) (lf 900827139937992756) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575607) (lf 7084360458003596869660) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 1130522263121756172) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 1153040261258608652) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 90169885884436) (lf 155659)) (node (lf 10478164998020038606868) (lf 1144014369366499382) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 581699) (lf 9371954881531346681884) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 972862741193359374) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205143286557491204) (lf 3408255) (lf 17181376568) (lf 9740205143286557491204)) (node (lf 7315234859) (lf 7822131135164449013776) (lf 7315234859) (lf 7315234859)) (node (lf 15906611397) (lf 109962840309806) (lf 15906611397) (lf 15906611397)) (node (lf 17114718443) (lf 16846274670) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480971) (lf 878288799225069596) (lf 8560181070686570725444) (lf 10671480971)) (node (lf 99517816152213) (lf 7084252369413516525592) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856315781142) (lf 8264952088618760306734) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 16443580601) (lf 1130531062973005892) (lf 16443580601) (lf 16443580601))) (node (node (lf 7822230220957885309074) (lf 12215148598) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548467) (lf 9371846792941266337816) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 9371954912317672259668) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326223) (lf 108860778528776) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 1153040261795479572) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 954873085252239432) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369674949) (lf 7379472335485979164702) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 1130504671472320532) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 878297594512916496) (lf 2097232) (lf 1006739467)) (node (lf 1433647) (lf 6715389541134645952528) (lf 1433647) (lf 1433647)) (node (lf 15973728398) (lf 16107618358) (lf 15973728398) (lf 15973728398)) (node (lf 140753663525096) (lf 1130512369127571492) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5435957261) (lf 900805692213452828) (lf 1108004263508508752) (lf 5435957261)) (node (lf 31339772796967) (lf 9371657641756916432920) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307448473) (lf 9371846805035894243374) (lf 119311307448473) (lf 119311307448473)) (node (lf 208914994790460) (lf 1130537660177088582) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 100615985504407) (lf 783720896249823267) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575925) (lf 9371657643955939688476) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 85221278613512) (lf 827427) (lf 827427)) (node (lf 3522847) (lf 7969876220142187741192) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 8781388851895389683734) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 1144037459110920259) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 1080962877219045406) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 1130494776001740822) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049483) (lf 734172511369134104) (lf 8560036937906308562980) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 7084360451406527102992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 6715398563727063498796) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 1130512369261789222) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161191059) (lf 774706001822973982) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 7822194189957278826520) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826971) (lf 1080973873811882036) (lf 1826971) (lf 1826971)) (node (lf 17249067201) (lf 1130537661385048152) (lf 17249067201) (lf 17249067201))) (node (node (lf 48932092846103) (lf 864786790262095907) (lf 48932092846103) (lf 48932092846103)) (node (lf 864795044384964764) (lf 7822194192156302082076) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990891) (lf 738675560435449868) (lf 1990891) (lf 1990891)) (node (lf 3195187) (lf 82472767504396) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 118758262374436) (lf 4765048839)) (node (lf 127005338427527) (lf 6346382602065745772560) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595147973) (lf 9371900839435329765406) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177901) (lf 13153894427) (lf 16175177901) (lf 16175177901))) (node (node (lf 25840603766799) (lf 878307490654584856) (lf 1153022670817132582) (lf 25840603766799)) (node (lf 12282388627) (lf 9371810759746200797200) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 1080963977670213676) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323383) (lf 1130512370469748792) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117108257235091) (lf 954852741804097566) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107974297) (lf 8264952076524132401176) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810589) (lf 9371900852629469298742) (lf 1810589) (lf 1810589)) (node (lf 3416479) (lf 7231790284410349322248) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007049) (lf 131953475354659) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292335) (lf 9371756723147742019612) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 1130534357749841932) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 101164599672846) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 118757188632596) (lf 1204357)) (node (lf 990878240020267148) (lf 954868679756480547) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630403) (lf 98966650126366) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1071941932995690510) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499207) (lf 734170311808974864) (lf 127556503011396) (lf 110510650499207)) (node (lf 7315234829) (lf 94567664025616) (lf 7315234829) (lf 7315234829)) (node (lf 15839494340) (lf 139649654702126) (lf 15839494340) (lf 15839494340)) (node (lf 140203773452463) (lf 16510050422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745222791) (lf 878296495806578716) (lf 140750642348100) (lf 11745222791)) (node (lf 101716973625493) (lf 1080949682676662296) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385241) (lf 7379517380278345973806) (lf 5973385241) (lf 5973385241)) (node (lf 17248755897) (lf 1130537660042870852) (lf 17248755897) (lf 17248755897))) (node (node (lf 1237015) (lf 13423108168) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 9371954879332323426328) (lf 1564851) (lf 1564851)) (node (lf 1585320401323098192) (lf 698136016694919176) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277077) (lf 134149546344456) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 108861718052886) (lf 2483101701)) (node (lf 319523) (lf 1144024264971190339) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 9371720695450234617886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621353597059760200) (lf 1130512368053829652) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 765696608578928779) (lf 900809545336029200) (lf 134154915053656) (lf 765696608578928779)) (node (lf 3154436111) (lf 8264916043329066860560) (lf 3154436111) (lf 3154436111)) (node (lf 1513262256791027728) (lf 16107700288) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577880275) (lf 1130531060825522212) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 954848888547205148) (lf 140753863868496) (lf 79724123619464)) (node (lf 65424767508519) (lf 100065759117336) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564270233) (lf 9371954891426951331886) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 127553751547984) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 878307491996762156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 100066027552796) (lf 4094074925) (lf 4094074925)) (node (lf 942187) (lf 1130531058946473992) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 7969885227341442498568) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3260777) (lf 7305739397988488773654) (lf 13221666949)) (node (lf 1026919682631049378) (lf 83572547584016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852101) (lf 8264961087021922041886) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 85222218137622) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 878288798956634136) (lf 7969876235535350530084) (lf 95117487743109)) (node (lf 3154485265) (lf 1080962876279521296) (lf 3154485265) (lf 3154485265)) (node (lf 102762089264516544363790356) (lf 8264925065921484406828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134705544077493) (lf 1130522264866586662) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1220629) (lf 878297595452440606) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 6641611576436974796824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 9371900851529957670964) (lf 1810525) (lf 1810525)) (node (lf 17248952545) (lf 1130534363923857512) (lf 17248952545) (lf 17248952545))) (node (node (lf 48932092846089) (lf 131954482987054) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592287) (lf 6641611578635998052380) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 828747552983023628) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 118756651761676) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 134151425392676) (lf 13355786375)) (node (lf 1035927981061849222) (lf 7084252365015470014480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 95669054717996) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324271) (lf 13288824902) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961448974183116652550) (lf 954846689523687448) (lf 1153040263003439142) (lf 9961448974183116652550)) (node (lf 1482805) (lf 9371846788543219826704) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 8265006130714777223212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896665) (lf 1130522266074546232) (lf 16577896665) (lf 16577896665))) (node (node (lf 86321931657349) (lf 131952335372318) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 7379517368183718068248) (lf 12416639129) (lf 12416639129)) (node (lf 6510338079) (lf 1080973874617188416) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 82472499068936) (lf 3178761) (lf 3178761))) (node (node (lf 7969822186296669536392) (lf 1144013272338382900) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325167) (lf 9371765730346996776988) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 1130538755796418572) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 6125057700878335901710) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 828743700665794580) (lf 1204359)) (node (lf 1302559) (lf 1008911876090257472) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 116558836432926) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257863) (lf 698140415546802196) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187435657) (lf 711647910458277904) (lf 118760544075846) (lf 110511187435657)) (node (lf 130304812884133) (lf 105562780467216) (lf 130304812884133) (lf 130304812884133)) (node (lf 129757137633420) (lf 116560312827956) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507192107241) (lf 2097403) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9346855575561) (lf 810737553593761820) (lf 1153040265016705092) (lf 9346855575561)) (node (lf 134702322458773) (lf 6420178589958019465240) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 9371765740242601426990) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153056760913395896) (lf 108862053679174) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 3691192343) (lf 14228676692) (lf 3691192343) (lf 3691192343)) (node (lf 1466539) (lf 6420178592157042720796) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 1130493675550572552) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391773) (lf 7305658325498614562824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 134150485868566) (lf 4630618117)) (node (lf 1368227) (lf 131955623100451) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 7822203200455068467230) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145191) (lf 1130533258775068692) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740957921293) (lf 954842291477438480) (lf 17181769832) (lf 24740957921293)) (node (lf 61026049810447) (lf 6715398548333900709904) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309199059) (lf 16107765832) (lf 16309199059) (lf 16309199059)) (node (lf 7852679253) (lf 1098968479434702884) (lf 7852679253) (lf 7852679253))) (node (node (lf 9731948680) (lf 131952335355932) (lf 9731948680) (lf 9731948680)) (node (lf 65424633159703) (lf 123155503644696) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 8264961099116549947444) (lf 778323) (lf 778323)) (node (lf 14093884494345342271550) (lf 138004682096720) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 819742003801809030) (lf 954857684640227372) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 499757) (lf 123155772080156) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 1130537656016338952) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 1044909887320621064) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1044917583902015510) (lf 1543577607)) (node (lf 1368103) (lf 6715299469142098378768) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 7822284265248361283614) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742765) (lf 1071941933532561430) (lf 7315742765) (lf 7315742765))) (node (node (lf 11611021453) (lf 774708756306296856) (lf 1153029267752779812) (lf 11611021453)) (node (lf 167128854790160) (lf 7822239221555506102288) (lf 167128854790160) (lf 167128854790160)) (node (lf 134704470319301) (lf 7084360466799689891884) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523800679) (lf 1071947981182058534) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190542357) (lf 819744752982736926) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 7822203197156533583896) (lf 1515577) (lf 1515577)) (node (lf 761941) (lf 7379562420672666271798) (lf 761941) (lf 761941)) (node (lf 3162371) (lf 1130538762775740532) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 864790088797028387) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341879) (lf 7822203199355556839452) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 1130512367516958732) (lf 7852597349) (lf 7852597349)) (node (lf 3277113) (lf 7231862344203410636812) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 118758396592166) (lf 11208417415)) (node (lf 11745468587) (lf 9371648630159615164432) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 109962706092076) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194347) (lf 14496235547) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 131951596167192) (lf 7969885253729721565240) (lf 9731956875)) (node (lf 31339638464533) (lf 9371954874934276915216) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986683987) (lf 1080973873275011116) (lf 7986683987) (lf 7986683987)) (node (lf 17249001657) (lf 1130538758749208632) (lf 17249001657) (lf 17249001657))) (node (node (lf 117108257235077) (lf 1144001175226966046) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526425) (lf 9371765728147973521432) (lf 12953526425) (lf 12953526425)) (node (lf 1843423) (lf 9371900858127027437632) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 7305586267904576503816) (lf 3326217) (lf 3326217))) (node (node (lf 253979) (lf 864791188510081078) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 1080969474154692636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 738675560569667598) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 7969732108252646506510) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 1153040261392826382) (lf 90117)) (node (lf 1269899) (lf 131953610481718) (lf 1269899) (lf 1269899)) (node (lf 140750441922744) (lf 8265096193911231774748) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 1130512367651176462) (lf 7449944167) (lf 7449944167))) (node (node (lf 9739988966106397196292) (lf 3539325) (lf 118759604551736) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 6715326490739862650896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 98967723868206) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 17114734831) (lf 15838961772) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671497359) (lf 1144003925751349272) (lf 1153055657374416952) (lf 10671497359)) (node (lf 93091568025198314593337364) (lf 6420169582758764707864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986536471) (lf 1144046258291195948) (lf 7986536471) (lf 7986536471)) (node (lf 17248985305) (lf 972885282054144068) (lf 17248985305) (lf 17248985305))) (node (node (lf 117110136283269) (lf 13087653934) (lf 117110136283269) (lf 117110136283269)) (node (lf 516123) (lf 9371810764144247308312) (lf 516123) (lf 516123)) (node (lf 17114587295) (lf 9371900862525073948744) (lf 17114587295) (lf 17114587295)) (node (lf 3211535) (lf 90169080578056) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3424599) (lf 8560181044298291658772) (lf 1597579)) (node (lf 105014031999119) (lf 1144019866924638272) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369576645) (lf 6641602572536254922782) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 1130493676355878932) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803498022609030) (lf 774708755769425936) (lf 14496235600) (lf 900803498022609030)) (node (lf 1062952877763674252) (lf 139647641436176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15973728454) (lf 109963377180726) (lf 15973728454) (lf 15973728454)) (node (lf 132507124990184) (lf 882795697320525860) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5435957263) (lf 864776894657355804) (lf 1153040265150922822) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 7822131139562495524888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272277) (lf 9371810776238875213870) (lf 15101272277) (lf 15101272277)) (node (lf 2056435) (lf 1130533262130511942) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301523) (lf 17046986878) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056347) (lf 7822131141761518780444) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 1130511267736879112) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 8560117987306438590472) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 7231862349700968775702) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 1144030866671910996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 7084360459103108497438) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 738675561106538518) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321394720907) (lf 131951059558416) (lf 17181884534) (lf 86321394720907)) (node (lf 855780147877691534) (lf 1080959577744588816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 139653010145376) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724904574675183108148) (lf 1130504672680280102) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 82814444134824463330082835) (lf 10940039198) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 6715389545532692463640) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 1080969475765305396) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 1044953871208480856) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48929945346069) (lf 810743593928343587) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 6715389547731715719196) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 698140415009931276) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 1153051256106614792) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 107763145932836) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 9371630615761105649680) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 1080973872335487006) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 16845684774) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 878301993096364056) (lf 1153040262869221412) (lf 6346382602072256233604)) (node (lf 12282405043) (lf 7822284257551779889168) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 9371756731943835041836) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783927) (lf 140748629696550) (lf 17114783927) (lf 17114783927))) (node (node (lf 83418980840614172431630340) (lf 900806791724818462) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1405154423445291032) (lf 7084360455804573614104) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101304989) (lf 7822320307239519846454) (lf 15101304989) (lf 15101304989)) (node (lf 3260675) (lf 78074452492296) (lf 3260675) (lf 3260675))) (node (node (lf 119309428007063) (lf 954862087988478004) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575599) (lf 7822230220953321111580) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 1044920335097200652) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 6051198666989325418510) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 101165002326036) (lf 77978150488493595035746308)) (node (lf 10478164998020038606860) (lf 1144021519950659638) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 614467) (lf 1144046257217454108) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1044920335231418382) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205143287027277830) (lf 3441023) (lf 108864805060676) (lf 9740205143287027277830)) (node (lf 59926403964941) (lf 8264852992934283558928) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832672909) (lf 116559910174766) (lf 14832672909) (lf 14832672909)) (node (lf 140203773485231) (lf 16375513115) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222795) (lf 10940022812) (lf 1153030369411907652) (lf 11745222795)) (node (lf 134702322573477) (lf 7379400274593406222360) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 1080962878292787246) (lf 1777753) (lf 1777753)) (node (lf 16443449529) (lf 1130533261996294212) (lf 16443449529) (lf 16443449529))) (node (node (lf 7822230218758660702340) (lf 13087719478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548459) (lf 8265096191712208519192) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 1144046260975550548) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 9127460872) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3440987) (lf 90170020102166) (lf 1089541)) (node (lf 999903581552459918) (lf 1008916280780783688) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14295801989) (lf 7822194193255813709854) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 882790749048438804) (lf 1908841) (lf 1908841))) (node (node (lf 5033287691) (lf 810727102260609040) (lf 127557845188696) (lf 5033287691)) (node (lf 3154468903) (lf 7084324422609508073488) (lf 3154468903) (lf 3154468903)) (node (lf 130856783495310) (lf 109964048269376) (lf 130856783495310) (lf 130856783495310)) (node (lf 7986913395) (lf 972867689868099620) (lf 7986913395) (lf 7986913395))) (node (node (lf 5435957257) (lf 900827138327379996) (lf 140751984590928) (lf 5435957257)) (node (lf 31339772796951) (lf 94568200896536) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368537) (lf 8265096203806836424750) (lf 14564368537) (lf 14564368537)) (node (lf 208914994659388) (lf 1130538759688732742) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 100615582834823) (lf 783720904101576748) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575917) (lf 94568469331996) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 137997836746760) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 8560172030501967134728) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 9076536757075279380502) (lf 11074117765)) (node (lf 99517413499013) (lf 139654084190334) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 9371756724247253647390) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 882790749182656534) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246859) (lf 702645109250031640) (lf 8781397866791225835556) (lf 10537246859)) (node (lf 1071961176664227982) (lf 7379508356586416799760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 7084333445201925619756) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443547861) (lf 91269867634726) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 8264916047727113371672) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 9371846808334429126708) (lf 2056403) (lf 2056403)) (node (lf 141304358904033) (lf 1130538760896692312) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 31337759285257) (lf 878307492130979886) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 8264916049926136627228) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1130493675819008012) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 90169349013516) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597689991) (lf 3195253) (lf 127554355527716) (lf 9597689991)) (node (lf 819750800901554310) (lf 6420169578360718196752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 1080987066475216926) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 13154607172) (lf 15906676909) (lf 15906676909))) (node (node (lf 25840603750411) (lf 900809545872900120) (lf 7969876236634862157862) (lf 25840603750411)) (node (lf 16308953267) (lf 7822320286348798918672) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 9371765739143089799212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280365750) (lf 101165472284728) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99516339626131) (lf 954849988058832926) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 1080962876816392216) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 1080987068085829686) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 7305577260705321746440) (lf 3449251) (lf 3449251))) (node (node (lf 828746454143238280) (lf 131953476263988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 7084369465202851627036) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 1098963530625744908) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 9530114062) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 134150351650836) (lf 1335429)) (node (lf 990895282651873428) (lf 954868685058244672) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 100066161770526) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1130534357884059662) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370119) (lf 684626312694005776) (lf 135253084520516) (lf 110511187370119)) (node (lf 59926403915789) (lf 95667175669776) (lf 59926403915789) (lf 59926403915789)) (node (lf 14765555852) (lf 100067638165556) (lf 14765555852) (lf 14765555852)) (node (lf 16040911023) (lf 16846340214) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745353871) (lf 783715955829489692) (lf 8560262135479863541828) (lf 11745353871)) (node (lf 134702591025317) (lf 9371648634557661675544) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288969) (lf 7822239238048180518958) (lf 6510288969) (lf 6510288969)) (node (lf 15638143161) (lf 1107993270875504708) (lf 15638143161) (lf 15638143161))) (node (node (lf 1677910035) (lf 13423370312) (lf 1677910035) (lf 1677910035)) (node (lf 1564843) (lf 1144046256949018648) (lf 1564843) (lf 1564843)) (node (lf 141302345490649) (lf 10402988040) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375385) (lf 135249057988616) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 10066984982) (lf 4630585349)) (node (lf 352291) (lf 1144024269602144328) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 6641611579735509680158) (lf 15503794375) (lf 15503794375)) (node (lf 1621353597059760200) (lf 85222083919892) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155085) (lf 900799095143686160) (lf 135254426697816) (lf 1155085)) (node (lf 7449468967) (lf 1080958478232944656) (lf 7449468967) (lf 7449468967)) (node (lf 1513262256791027728) (lf 139650862661696) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577880243) (lf 1130533259848810532) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 954870333855924252) (lf 1153049062452035672) (lf 79724123619464)) (node (lf 65424767508503) (lf 105563317338136) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008925627771322520) (lf 1144046258425413678) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1720444884563640414) (lf 138004279394384) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 711652314142883974) (lf 900814488306475052) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094074909) (lf 105563585773596) (lf 4094074909) (lf 4094074909)) (node (lf 876611) (lf 1130533257969762312) (lf 876611) (lf 876611)) (node (lf 3309861) (lf 8560181037701221892104) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 828744800177422358) (lf 13221798021)) (node (lf 1026915284114751620) (lf 6346364587667236257808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 1080963976730689566) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 137998776270870) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 10939990040) (lf 8560172045895129923620) (lf 9731940485)) (node (lf 4362461201) (lf 9371756716550672252944) (lf 4362461201) (lf 4362461201)) (node (lf 102762974726248130400632852) (lf 1080959579623637036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 1044926383417786406) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004465171) (lf 810737553727979550) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 6715398552731947221016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 1080987067951611956) (lf 6510321749) (lf 6510321749)) (node (lf 17248952513) (lf 1130534364192292972) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330573011789929414664) (lf 1144009973803499566) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523358271) (lf 6715398554930970476572) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 1130504670935449612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 129751768203276) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 135250937036836) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 7379400270195359711248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 98967589650476) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438291503) (lf 16845946950) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448981879765196806) (lf 954852741401444376) (lf 882806687403638840) (lf 9961448981879765196806)) (node (lf 31339638579221) (lf 1080980468465827856) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 1080969475228434476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 1130533261190987832) (lf 16577896633) (lf 16577896633))) (node (node (lf 99516339658901) (lf 131951999082526) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288703129) (lf 7822239225953552613400) (lf 106115288703129) (lf 106115288703129)) (node (lf 1040479) (lf 9371846814931498893376) (lf 1040479) (lf 1040479)) (node (lf 3211529) (lf 6124994647185017716744) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850667656) (lf 1144013269854871604) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325151) (lf 7379562406379015110684) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 698140415144149006) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 6789140487533087719438) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 7305793440084505690132) (lf 1335431)) (node (lf 10551816850382935736334) (lf 131954280759331) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953940559313576148996) (lf 123155906297886) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 9932333076) (lf 15638257831) (lf 15638257831))) (node (node (lf 684626317392527492) (lf 878288798419763216) (lf 127556637229126) (lf 684626317392527492)) (node (lf 130303739076749) (lf 109960827043856) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845511) (lf 123157382692916) (lf 16040845511) (lf 16040845511)) (node (lf 141303419363565) (lf 747687708499165220) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1140973581) (lf 878300893853155356) (lf 972886377069412422) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 6641539518842936737816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 7379562416274619760686) (lf 53332287332377) (lf 53332287332377)) (node (lf 1108019664322756792) (lf 138001997496390) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 30238650327059) (lf 15033720928) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 6641539521041959993372) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 747682759421771784) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440925) (lf 1153012773199069192) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 135249997512726) (lf 2483200005)) (node (lf 1400995) (lf 131955623100483) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 8264925058224903012382) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1130537656821645332) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740957888517) (lf 1008895936393117712) (lf 135255768875116) (lf 24740957888517)) (node (lf 61026049777679) (lf 7084333429808762830864) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 123159530176596) (lf 14295916691) (lf 14295916691)) (node (lf 7852679221) (lf 1130537657895387172) (lf 7852679221) (lf 7852679221))) (node (node (lf 9731932296) (lf 131951864864796) (lf 9731932296) (lf 9731932296)) (node (lf 93694038668630720082395158) (lf 16107372568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765570287955020955674) (lf 9371765743541136310324) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445881521099734106334) (lf 138005084799056) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 819742003734659206) (lf 1008900880973979692) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499741) (lf 16107405340) (lf 499741) (lf 499741)) (node (lf 1990885) (lf 1130538755527983112) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 140746615816200) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 140747555340310) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 7084234350616960499728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 8265006123018195828766) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 1130537656955863062) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293049477) (lf 783715955561054232) (lf 7969885242734605287460) (lf 95118293049477)) (node (lf 167130062749712) (lf 8264961079325340647440) (lf 167130062749712) (lf 167130062749712)) (node (lf 117112149942421) (lf 7379508371979579588652) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 1130534359494672422) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 819741998096760862) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 8264925054926368129048) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 7822284278442500816950) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 76974940848136) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462613) (lf 864790095440904244) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228243487) (lf 1080959578549895196) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 85221547048972) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 8560027917512914272268) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 130853024677926) (lf 13355901063)) (node (lf 11611234443) (lf 86871082516496) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258756) (lf 116559775957036) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507192090799) (lf 14496784472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87420906365063) (lf 131952335323160) (lf 972878680488017976) (lf 87420906365063)) (node (lf 64325255864357) (lf 1144046256412147728) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986683975) (lf 9371846803936382615596) (lf 7986683975) (lf 7986683975)) (node (lf 16577798361) (lf 891820488761327684) (lf 16577798361) (lf 16577798361))) (node (node (lf 117110136316053) (lf 1144021518340046878) (lf 117110136316053) (lf 117110136316053)) (node (lf 864792845495992472) (lf 7379562404179991855128) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17114603743) (lf 1080987068756918336) (lf 17114603743) (lf 17114603743)) (node (lf 3178765) (lf 675614716265152520) (lf 3178765) (lf 3178765))) (node (node (lf 221203) (lf 878307492667850806) (lf 221203) (lf 221203)) (node (lf 106115624304824) (lf 9371810766343270563868) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 747682759824424974) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 8560027918612425900046) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 82473304375316) (lf 286725)) (node (lf 1286173) (lf 131954483052598) (lf 1286173) (lf 1286173)) (node (lf 140750441906360) (lf 1080980469271134236) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986815079) (lf 85221681266702) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 129754720993336) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 7084261372214724771856) (lf 1417261) (lf 1417261)) (node (lf 1044953874296242312) (lf 100067235512366) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 140203907735727) (lf 16846258284) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745239183) (lf 1143997876692082712) (lf 891820483728162884) (lf 11745239183)) (node (lf 101716973740197) (lf 6641530511643681980440) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856315781190) (lf 6715425586424339398702) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 17248985273) (lf 1130522266879852612) (lf 17248985273) (lf 17248985273))) (node (node (lf 6641530511650192507012) (lf 12080930868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11584834534455200006170) (lf 7822320290746845429784) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 1144046260170244168) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 101164197019656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3490135) (lf 972858889278717972) (lf 1335443)) (node (lf 855771350710796430) (lf 1144021520621748288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490495621) (lf 6715389548831227346974) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 747682760227078164) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803498022609028) (lf 878296495001272336) (lf 15570108496) (lf 900803498022609028)) (node (lf 8707709974640019669132) (lf 6420241635954756255760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14899789966) (lf 116560447045686) (lf 14899789966) (lf 14899789966)) (node (lf 140753663541484) (lf 1130511269615927332) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140957193) (lf 864776894858919964) (lf 1153049061244076102) (lf 1140957193)) (node (lf 9002857885867424645268) (lf 8264852997332330070040) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622493337) (lf 7822320302841473335342) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056427) (lf 1071965573368102982) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 17046683715) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227824150015983770) (lf 8264852999531353325596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876645) (lf 891797947497889800) (lf 876645) (lf 876645)) (node (lf 3440927) (lf 7305793433487435923464) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3228003) (lf 7305649325995941199894) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 131956429054048) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852103) (lf 7822230222052832739358) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145161) (lf 1130493676490096662) (lf 16175145161) (lf 16175145161))) (node (node (lf 95117487743115) (lf 131954482741264) (lf 6789149506826970382372) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 9371729694952907980816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076821) (lf 17047617662) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662549) (lf 882796796832153638) (lf 16443662549) (lf 16443662549))) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 7084324427007554584600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 9371810779537410097204) (lf 1827027) (lf 1827027)) (node (lf 17249067249) (lf 1130533263338471512) (lf 17249067249) (lf 17249067249))) (node (node (lf 31337759301641) (lf 819750800632234030) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 7084324429206577840156) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 10403020812) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 1153052355618258952) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617434119) (lf 3309935) (lf 108862657576996) (lf 2617434119)) (node (lf 100617059360903) (lf 5829873768000938803216) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877828) (lf 9371846796239801221150) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175177957) (lf 12349300792) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 864780748853870616) (lf 8781695104366632828964) (lf 1171471)) (node (lf 12148170899) (lf 8265006115321614434320) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 7084369473998944649260) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 882806692436803640) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 900806791725080606) (lf 86321931657363) (lf 86321931657363)) (node (lf 1405158271937314840) (lf 7379508360984463310872) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810645) (lf 1080973873946099766) (lf 1810645) (lf 1810645)) (node (lf 3318163) (lf 1152999579059339272) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 1008905279020490804) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 8264952078723155656732) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 1130531059214909452) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 6051207674188580175886) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 108861583835156) (lf 1106053)) (node (lf 103914386137229) (lf 900825483422752832) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 94568603549726) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1130531059349127182) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205143287027277828) (lf 3506559) (lf 13153992772) (lf 9740205143287027277828)) (node (lf 3020201997) (lf 1080950781651435536) (lf 3020201997) (lf 3020201997)) (node (lf 15906414733) (lf 123156980039726) (lf 15906414733) (lf 15906414733)) (node (lf 16040943791) (lf 16846323828) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911367) (lf 10469531676) (lf 972885277557784644) (lf 96217938911367)) (node (lf 103916265447589) (lf 7822122132363240767512) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288981) (lf 9371756733043346669614) (lf 6510288981) (lf 6510288981)) (node (lf 17248887001) (lf 1071964473856475204) (lf 17248887001) (lf 17248887001))) (node (node (lf 7822230220957683957892) (lf 12886237248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548443) (lf 1080980469002698776) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 698134917183275016) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490067) (lf 118756383326216) (lf 3490067) (lf 3490067)))) (node (node (node (lf 872488965) (lf 3490139) (lf 101165136543766) (lf 872488965)) (node (lf 8191210140077751713934) (lf 131954817695811) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 8264916051025648255006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 1130511268542185492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9597722763) (lf 819734300642795536) (lf 129756868477016) (lf 9597722763)) (node (lf 3154468879) (lf 7379472327789397770256) (lf 3154468879) (lf 3154468879)) (node (lf 53331750363153) (lf 116561118134336) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 1130522264732368932) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389073414974177288) (lf 954848888546943004) (lf 140753058463824) (lf 10035389073414974177288)) (node (lf 34638441930791) (lf 95667712540696) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272265) (lf 1080980470479093806) (lf 15101272265) (lf 15101272265)) (node (lf 208914457788476) (lf 118757658394704) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 100615985488019) (lf 878297596391964716) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 95667980976156) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 1130522262853320712) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 1153029265873731592) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 7305658333195195957270) (lf 13221601413)) (node (lf 125906229502117) (lf 5756068777307456864272) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 7084369466302363254814) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 1130511268676403222) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988683) (lf 878287699444989976) (lf 1153012775078117412) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 7822230214356251344912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 7379481350381815316524) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 137999850012710) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 783713199668355102) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1080958478769815576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 8265096207105371308084) (lf 1728667) (lf 1728667)) (node (lf 141304358904001) (lf 1130533264412213352) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 48929945329673) (lf 1008901984982138926) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592311) (lf 1080958479038251036) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 747682759690207244) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 101164465455116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 129753378816036) (lf 10134560903)) (node (lf 1035927981531652258) (lf 6641530507245635469328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668906183) (lf 9371954882630858309662) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080994218402152620) (lf 16845930564) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81604190059559036492267526) (lf 900803493190197272) (lf 972868784883367974) (lf 81604190059559036492267526)) (node (lf 16308920467) (lf 8265042144118633463824) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 7379562415175108132908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249001717) (lf 138001057972280) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108525670547) (lf 1008893184392585246) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719513) (lf 9371756720948718764056) (lf 106115288719513) (lf 106115288719513)) (node (lf 794719) (lf 9371954895824997842998) (lf 794719) (lf 794719)) (node (lf 3514795) (lf 666607517010395144) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 131954483036212) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325175) (lf 7379517370382741323804) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 1130537656284774412) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 118756785979406) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 135249863294996) (lf 1597573)) (node (lf 990895282651873420) (lf 954868679756505152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 105563719991326) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1107970730014720014) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 702640711203520528) (lf 17181474884) (lf 84122371432581)) (node (lf 95119232770189) (lf 98965710602256) (lf 95119232770189) (lf 95119232770189)) (node (lf 15839297676) (lf 105565196386356) (lf 15839297676) (lf 15839297676)) (node (lf 17114718383) (lf 2097179) (lf 17114718383) (lf 17114718383))) (node (node (lf 6420178585566483398790) (lf 878297595318222876) (lf 8707836088069808390212) (lf 6420178585566483398790)) (node (lf 103915996881045) (lf 86871619387416) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288921) (lf 8264961095818015064110) (lf 6510288921) (lf 6510288921)) (node (lf 1153056760913527000) (lf 140750642962500) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 30238650343447) (lf 14228414548) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564827) (lf 86871887822876) (lf 1564827) (lf 1564827)) (node (lf 141302345474265) (lf 16845438984) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424537) (lf 17180983304) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 118757322850326) (lf 1409392645)) (node (lf 417827) (lf 1008922871206674499) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 6715398556030482104350) (lf 13490512007) (lf 13490512007)) (node (lf 197919140266056) (lf 137998642053140) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 15944059559947) (lf 954842291477176336) (lf 17181638744) (lf 15944059559947)) (node (lf 7449468943) (lf 9371720687753653223440) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 116561655005256) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1071946881670430756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724123619464) (lf 1008892084880957468) (lf 1153052360986968152) (lf 79724123619464)) (node (lf 30239992635415) (lf 109961363914776) (lf 30239992635415) (lf 30239992635415)) (node (lf 778333) (lf 7379517383576880857140) (lf 778333) (lf 778333)) (node (lf 1720444884563509310) (lf 138004547862608) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 819742003801809042) (lf 900827139401121836) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 499765) (lf 109961632350236) (lf 499765) (lf 499765)) (node (lf 106994141370981130044981282) (lf 1071941932593037320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 1153030365385375752) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3342697) (lf 882787995705966614) (lf 1105927)) (node (lf 1026919682161262724) (lf 6420151563962208682000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 9371765731446508404766) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126030764565946538) (lf 972862741730230294) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 95118293082253) (lf 10201096216) (lf 8781532974780047196196) (lf 95118293082253)) (node (lf 4362444817) (lf 7084369458605781860368) (lf 4362444817) (lf 4362444817)) (node (lf 119311307530437) (lf 9371729710346070769708) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1130531060959739942) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 810734798842003486) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 7084333434206809341976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 9371954894725486215220) (lf 794717) (lf 794717)) (node (lf 17248821441) (lf 1130537662727225452) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573028832560988180) (lf 1144021519413788718) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309039) (lf 7084333436405832597532) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 882790748511567884) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 135249326424076) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 17181212708) (lf 11208351879)) (node (lf 1400875) (lf 7822122127965194256400) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 100067101294636) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648378493627318318) (lf 1269840) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 87420906365067) (lf 954846689523949592) (lf 8560172056890246201400) (lf 87420906365067)) (node (lf 64325255864371) (lf 9371900831738748370960) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834291348) (lf 9371810775139363586092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249001705) (lf 1130534360702631992) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108525703317) (lf 131954482855966) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 8264961083723387158552) (lf 12953526453) (lf 12953526453)) (node (lf 778271) (lf 8265096213702441074752) (lf 778271) (lf 778271)) (node (lf 3227913) (lf 6789077433839769534472) (lf 3227913) (lf 3227913))) (node (node (lf 972878684850651272) (lf 1144021519816441908) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581121) (lf 7822284264148849655836) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 10403037198) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 7231862345302922264590) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 882786896194338836) (lf 1597575)) (node (lf 10551960965571011592206) (lf 131954281570368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115941660810297348) (lf 16107421726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 10403086356) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379382255801213173892) (lf 10939924496) (lf 134153707094086) (lf 7379382255801213173892)) (node (lf 846771849111306380) (lf 116557896908816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966907023) (lf 16107601972) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363561) (lf 1130494776941264932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44531361898509) (lf 819744752848519196) (lf 1044943972181082182) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 6715326495137909162008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972287513) (lf 7822284274044454305838) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153056760108089528) (lf 1130522267014070342) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 2080563219) (lf 15033172035) (lf 2080563219) (lf 2080563219)) (node (lf 2056371) (lf 6715326497336932417564) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 1130494775062216712) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490077) (lf 7231952413996934955016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 17181098006) (lf 4630683653)) (node (lf 1466531) (lf 131955624009812) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 1080959578684112926) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 1130538756333289492) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887580933094851559428) (lf 1008885487811190800) (lf 135255903092846) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 7379481334988652527632) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 16107864148) (lf 16309182611) (lf 16309182611)) (node (lf 7852564565) (lf 1130538757407031332) (lf 7852564565) (lf 7852564565))) (node (node (lf 1543675923) (lf 131954482839580) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 139648178307096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 7379562419573154644020) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 135250333057104) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1253401) (lf 131952939393068) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 139648446742556) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 698136016963354636) (lf 1876163) (lf 1876163)) (node (lf 3260711) (lf 8560262102494514708488) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3162479) (lf 1153040261929697302) (lf 4764803079)) (node (lf 10847144912193109418018) (lf 7379382255796850196496) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333810761) (lf 1080969474288910366) (lf 57730333810761) (lf 57730333810761)) (node (lf 1639370194860933164) (lf 11007123492) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10537246853) (lf 810737553325326360) (lf 8560181053094384680996) (lf 10537246853)) (node (lf 1466419) (lf 1080963975791165456) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 7822230229749414133804) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783987) (lf 1098969578946330662) (lf 17114783987) (lf 17114783987))) (node (node (lf 29139004465157) (lf 878301993499017246) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772813337) (lf 1080959578281459736) (lf 31339772813337) (lf 31339772813337)) (node (lf 761885) (lf 8265006136212335362102) (lf 761885) (lf 761885)) (node (lf 3195139) (lf 6789032397843495747592) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 864790088998453300) (lf 119307280507029) (lf 119307280507029)) (node (lf 8523341871) (lf 9371729701549977747484) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 137998105182220) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 828739302619283468) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 135251071254566) (lf 13356032135)) (node (lf 15772000427) (lf 6346391609265000529936) (lf 15772000427) (lf 15772000427)) (node (lf 972888033719779464) (lf 123156845821996) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203907735783) (lf 16846094424) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96216999387271) (lf 131951596429336) (lf 1044936275599687736) (lf 96216999387271)) (node (lf 64325255864341) (lf 5829873772398985314328) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973270551) (lf 1080980470344876076) (lf 5973270551) (lf 5973270551)) (node (lf 16577798329) (lf 1130512371275055172) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516339626117) (lf 11544059948) (lf 99516339626117) (lf 99516339626117)) (node (lf 516157) (lf 7822284261949826400280) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 9371954901322555981888) (lf 15101321375) (lf 15101321375)) (node (lf 3195149) (lf 7969669054559328321544) (lf 3195149) (lf 3195149))) (node (node (lf 1286299) (lf 900827140072210486) (lf 1286299) (lf 1286299)) (node (lf 1153027620231151800) (lf 7822320292945868685340) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 1130494775464869902) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 9002749776382260445198) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 675621313334919188) (lf 90119)) (node (lf 10478020865789331144716) (lf 1144014371850010678) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 9371900838335818137628) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 137998239399950) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205138888510980100) (lf 3383707) (lf 135252279214136) (lf 9740205138888510980100)) (node (lf 3020251149) (lf 7379409277394614468624) (lf 3020251149) (lf 3020251149)) (node (lf 1486246156182241290) (lf 105564793733166) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175194287) (lf 15973179502) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911371) (lf 711654507528044572) (lf 7969885260326791331908) (lf 96217938911371)) (node (lf 101716973740181) (lf 6715317487938654404632) (lf 101716973740181) (lf 101716973740181)) (node (lf 12617996333166321254422) (lf 7084360467899201519662) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 16443580633) (lf 1044942876092203076) (lf 16443580633) (lf 16443580633))) (node (node (lf 7822122132367603810436) (lf 13087703092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564861) (lf 1080973871932833816) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 1080987070099095636) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 107761266884616) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1044916484390387732) (lf 1597587)) (node (lf 999886538786652302) (lf 954873077803057219) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377215173) (lf 7084324430306089467934) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 1130494775867523092) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 783715955024183312) (lf 16509747280) (lf 1138699)) (node (lf 1062952877763625100) (lf 6641602564839673528336) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15973531790) (lf 123157516910646) (lf 15973531790) (lf 15973531790)) (node (lf 140753663541480) (lf 891802896575283236) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44531361882121) (lf 878307490923020316) (lf 1044953867785797712) (lf 44531361882121)) (node (lf 1499191) (lf 1080950782188306456) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 1080973873409228846) (lf 14564368585) (lf 14564368585)) (node (lf 208914994790492) (lf 1130534361642156102) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 87421443301511) (lf 17047249022) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548349) (lf 1080950782456741916) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 1130512367248523272) (lf 827459) (lf 827459)) (node (lf 3490079) (lf 882780299124572168) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 8560027923010472411158) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 131956429316192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 8264952079822667284510) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 747682760361295894) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731940491) (lf 1144021517400522768) (lf 7231871364596804927524) (lf 9731940491)) (node (lf 1071952929991475342) (lf 6715425569931664982032) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 6641611587432091074604) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 891803996086911014) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 7379472332187444281368) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 7822320306140008218676) (lf 2056415) (lf 2056415)) (node (lf 17249067233) (lf 1130534362850115672) (lf 17249067233) (lf 17249067233))) (node (node (lf 48929945346057) (lf 878301994572759086) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 7379472334386467536924) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 16845471756) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 78074720927756) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764917767) (lf 3342703) (lf 11006509092) (lf 4764917767)) (node (lf 127005875364007) (lf 85771570872336) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 1080980469405351966) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823917) (lf 16845832248) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17043571204107) (lf 864774695835664408) (lf 9076843009546522525732) (lf 17043571204107)) (node (lf 16308936883) (lf 1080969473349386256) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 7822239236948668891180) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421687) (lf 1130511270958104632) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99516071190675) (lf 900827138461597726) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719541) (lf 7822230218754297856024) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 1080980471015964726) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 81372987424776) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 1008913530995081268) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114341567) (lf 1080962877084827676) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 1071941932861472780) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 90169483231246) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 9932767252) (lf 1138821)) (node (lf 846763051944411276) (lf 900827140743299136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1614019) (lf 95668115193886) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1130533258372415502) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432583) (lf 3539327) (lf 118760409858116) (lf 84122371432583)) (node (lf 7315234853) (lf 9371657637358869921808) (lf 7315234853) (lf 7315234853)) (node (lf 15906611341) (lf 16107552814) (lf 15906611341) (lf 15906611341)) (node (lf 17114718439) (lf 16509747227) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480967) (lf 13087506460) (lf 1044942872669454404) (lf 10671480967)) (node (lf 103916265447573) (lf 8264843990133075312664) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385289) (lf 7084369475098456277038) (lf 5973385289) (lf 5973385289)) (node (lf 17248886969) (lf 1098986071620747332) (lf 17248886969) (lf 17248886969))) (node (node (lf 7822230220957885309060) (lf 13087801408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056381) (lf 9371900836136794882072) (lf 2056381) (lf 2056381)) (node (lf 1585320401457315920) (lf 1130480481410842632) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 127552476479496) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 107762206408726) (lf 1409359877)) (node (lf 303139) (lf 131954818703432) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1080958479172468766) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 891797948303196180) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 130856380121176) (lf 11476787339)) (node (lf 7449468971) (lf 7822194185559232315408) (lf 7449468971) (lf 7449468971)) (node (lf 184723389874192) (lf 123158187999296) (lf 184723389874192) (lf 184723389874192)) (node (lf 16577896691) (lf 1044925283906158628) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 954852741669879836) (lf 140753461166160) (lf 79724190736521)) (node (lf 31339772698647) (lf 98966247473176) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272217) (lf 9371900848231422787630) (lf 15101272217) (lf 15101272217)) (node (lf 1711431637323710524) (lf 138003205521488) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 100615985488007) (lf 810742495423397932) (lf 100615985488007) (lf 100615985488007)) (node (lf 532541) (lf 98966515908636) (lf 532541) (lf 532541)) (node (lf 843843) (lf 1044920334828765192) (lf 843843) (lf 843843)) (node (lf 3227941) (lf 891787498379329544) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 1153012774138593302) (lf 11074183301)) (node (lf 810742502000967812) (lf 5829855753602429288464) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259986953) (lf 7822239229252087496734) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 1130512368188047382) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321394720901) (lf 711652308504789016) (lf 7305793448880598712356) (lf 86321394720901)) (node (lf 4362461229) (lf 8264952072126085890064) (lf 4362461229) (lf 4362461229)) (node (lf 102762974726248130400632900) (lf 7822203208151649861676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443416757) (lf 972868789379727398) (lf 16443416757) (lf 16443416757))) (node (node (lf 7748434236364146507923) (lf 783715955963707422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 9371720692151699734552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967398977690) (lf 1080980470881746996) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 141304358772929) (lf 1071984265065775208) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 48932092846101) (lf 131953073610798) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592303) (lf 9371720694350722990108) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 1130494775330652172) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 9395896332) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 130852890460196) (lf 11208302727)) (node (lf 1035923583015338118) (lf 6715317483540607893520) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 1144046257351671838) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 13288128539) (lf 1957999) (lf 1957999))) (node (node (lf 9961376916589078724614) (lf 900827138058944536) (lf 140748629082150) (lf 9961376916589078724614)) (node (lf 8929043885775664726162) (lf 1080973871395962896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 7822284272944942678060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896681) (lf 972878684984377400) (lf 16577896681) (lf 16577896681))) (node (node (lf 117110136283283) (lf 131951998820382) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526455) (lf 7084369463003828371480) (lf 12953526455) (lf 12953526455)) (node (lf 8523620447) (lf 7822320312737077985344) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 8559955857719852957704) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850667668) (lf 1144013269854748707) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819226783) (lf 7822239228152575868956) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 1107970729880502284) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 135249460641806) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 17181081620) (lf 1138823)) (node (lf 8117414155484147122316) (lf 954870336271843392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910847266882) (lf 109961766567966) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577798375) (lf 1130538755930636302) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 878287698908119056) (lf 13288210502) (lf 110511187370117)) (node (lf 130303739125925) (lf 100065222246416) (lf 130303739125925) (lf 130303739125925)) (node (lf 15839494284) (lf 109963242962996) (lf 15839494284) (lf 15839494284)) (node (lf 9372026984762366017710) (lf 2097307) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1187857) (lf 810733698323603484) (lf 8781623064364780814404) (lf 1187857)) (node (lf 134702859460757) (lf 6346391613663047041048) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973286937) (lf 1080963977804431406) (lf 5973286937) (lf 5973286937)) (node (lf 1153056760913526968) (lf 140754334285892) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 2080579607) (lf 14227767363) (lf 2080579607) (lf 2080579607)) (node (lf 2056383) (lf 6346391615862070296604) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 738675560167014408) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 1153011673687425032) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 127553416003606) (lf 2483134469)) (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 7084333437505344225310) (lf 15503777927) (lf 15503777927)) (node (lf 197919140249672) (lf 1130522263658627092) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 24740957888523) (lf 954852740864573456) (lf 135255500439656) (lf 24740957888523)) (node (lf 61026049810471) (lf 6641611572038928285712) (lf 61026049810471) (lf 61026049810471)) (node (lf 696403) (lf 123158724870216) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 1130534359360454692) (lf 2007157) (lf 2007157))) (node (node (lf 9731948684) (lf 131951864602652) (lf 1153055659521900632) (lf 9731948684)) (node (lf 65424633258007) (lf 116558433779736) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 7822239241346715402292) (lf 761939) (lf 761939)) (node (lf 1720444884026638398) (lf 130852286480464) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 819738705199775878) (lf 954857684640038947) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094009373) (lf 116558702215196) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 1130534357481406472) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 972852292208951304) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3178861) (lf 8560172038198548529174) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 6641512492847125954576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 7379562407478526738462) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1130533258909286422) (lf 1941613) (lf 1941613))) (node (node (lf 10537279629) (lf 13087473688) (lf 9076680879959936892964) (lf 10537279629)) (node (lf 167130062766124) (lf 7379517363785671557136) (lf 167130062766124) (lf 167130062766124)) (node (lf 119311307530389) (lf 6715425585324827770924) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800691) (lf 1130533259983028262) (lf 8523800691) (lf 8523800691))) (node (node (lf 29139004497941) (lf 878300893987373086) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 7379481339386699038744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 1144046258828066868) (lf 6510321693) (lf 6510321693)) (node (lf 1157564758318907584) (lf 1130538762373087342) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10330573028832560988168) (lf 819754099167117364) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228309023) (lf 7379481341585722294300) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 891797947766325260) (lf 7315726437) (lf 7315726437)) (node (lf 3211577) (lf 17181016076) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 11140726822) (lf 13355835527)) (node (lf 3154485291) (lf 1080949682139791376) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 105564659515436) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735787) (lf 2056272) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96216999387275) (lf 1008913529116033048) (lf 1153029269094957112) (lf 96216999387275)) (node (lf 64324987412501) (lf 1080987065535692816) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973368903) (lf 7822320301741961707564) (lf 5973368903) (lf 5973368903)) (node (lf 17249001689) (lf 1130537659237564472) (lf 17249001689) (lf 17249001689))) (node (node (lf 99516071190661) (lf 1144003926154002462) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 1080963976328036376) (lf 12416622745) (lf 12416622745)) (node (lf 8523603999) (lf 1080980471687053376) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 7231799291609604079624) (lf 3293449) (lf 3293449))) (node (node (lf 237595) (lf 864791188308672547) (lf 237595) (lf 237595)) (node (lf 4362575929) (lf 8265006121918684200988) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 16845488142) (lf 15906676901) (lf 15906676901)) (node (lf 3260741) (lf 7305649321597894688782) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 8560172037099036901396) (lf 1204363)) (node (lf 10551960982613777399830) (lf 131954280783936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565910645915652) (lf 139648580960286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 16845537300) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 13087408144) (lf 135253218738246) (lf 900799099506311300)) (node (lf 1062952877763674276) (lf 123154966773776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040648847) (lf 139650057355316) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347177) (lf 828752501791981604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140973577) (lf 819740898585133084) (lf 140750776565830) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 7084261376612771282968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287234073) (lf 8265006131814288850990) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153055660596461752) (lf 1044943975603830854) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 30238650327047) (lf 15033983072) (lf 30238650327047) (lf 30238650327047)) (node (lf 1400987) (lf 7084261378811794538524) (lf 1400987) (lf 1400987)) (node (lf 140752589668568) (lf 1130504670667014152) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522845) (lf 7305739390291907379208) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 6125057705276382412822) (lf 4630814725)) (node (lf 1351717) (lf 1144030864524427348) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 9371729702649489375262) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145189) (lf 10403102742) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887652990688889487364) (lf 1008913528579162128) (lf 135256305746036) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 7822203192758487072784) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089987672217763986) (lf 139652204838996) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 7852564533) (lf 140748494503963) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422724115) (lf 1144000075715338268) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 6420241640352802766872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 7822284277342989189172) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 138005219033168) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 13745439023113) (lf 1144008874291871788) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 6420241642551826022428) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 698139315498287116) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 1153040260990173192) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543626759) (lf 3211631) (lf 91270471270436) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 7822104113566684741648) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 9371810767442782191646) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 16845668388) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988677) (lf 819744752580083736) (lf 1153030367264423972) (lf 11610988677)) (node (lf 3691421747) (lf 9371765723749927010320) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 8264952087519248678956) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880247) (lf 1107976778201088038) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509573) (lf 864777994370547742) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558553) (lf 9371729699350954491928) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305045) (lf 1080969475899523126) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 9076428662987640897544) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 900818892459933748) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341855) (lf 6715425576528734748700) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 972862741059141644) (lf 7852630117) (lf 7852630117)) (node (lf 3506491) (lf 140746884251660) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3441021) (lf 108863999754296) (lf 1122313)) (node (lf 11745452171) (lf 6420178585559972954128) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 16107536428) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194343) (lf 15570526312) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 131954482806808) (lf 140749837041720) (lf 9731956871)) (node (lf 64324987297813) (lf 85772107743256) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986683927) (lf 9371900847131911159852) (lf 7986683927) (lf 7986683927)) (node (lf 16577667257) (lf 107762542051396) (lf 16577667257) (lf 16577667257))) (node (node (lf 117108525670533) (lf 13087637548) (lf 117108525670533) (lf 117108525670533)) (node (lf 499739) (lf 8265006119719660945432) (lf 499739) (lf 499739)) (node (lf 2089183) (lf 1144046259633373248) (lf 2089183) (lf 2089183)) (node (lf 3244301) (lf 8559964864919107715080) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 954863187500105782) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151800) (lf 1080973872201269276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 882790748645785614) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 9076536752677232869390) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p38674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492c04552c98562097a963c779258b1f8c4029252a5870bc41b152c187e6160c8f9485590aa1f0294cc32f05fa481c94c52bf89c6061a95ec5c90d2d4aee319921d10954ae6159825ea56f101c2f284c70839487e208846b243d4ad6264841ca56706f405052b18bf213849105151881e454242ac7e310aa18ba957d28700ba214c956c0890eef20c43bb52ab83c24aa603680a086ab188c038843886a70d4c1c88354a41708bc905529984624a62953c3e722f14a96118833104c248d431a52a38f761e164388784a543173c2e18438a53f004400681b0a53b00340d9529b8462097c9248088a53318240328260864b11e40514321864a0e24190529783f215bc1ef87352286087a8cbc07d232d4a562bc859ca52715fc341873aa3430fc48d051d7875e0ee466c41b98372402c0e690828373072c0e89010836b06e400c81b49f231b8c8eb4f839ece3e4417f8f82a52308dc025824ea51f05140c2528d8a5a4a2e3a8859ea513007c0659158a50f181c31952858bfa095a941c4db0a9d4a0605680e2a4ff0424014527d8cde128a139c3eb07de09ca93dc40f0bfa095c0b580cb005149e61f4834ca4ef05140d945b98b6e16e434b52758a8e1292114c1ff240208a2939c7e310a949c62fa9188a4df01a43adc6330eb6212a123c22f006e0a4c123526d828a062a935c0ad022945b60ff916d0a9d498e0b69262a4d308e43128272a4cf14f425145a18af2128a114c5810451167e2d0853d0b3d1f861c287ef0fc1499619f888b0fa721cc3e952638ace44e2115c3ef045508560fe8214a4c315f42cc525f89721ad2435c87710d5497611d827b005148c602e9230a4b70cc4130525987c60fea92bc0ff02711ff63b8875b8eb61ff421852558036174a929c6130863102421852518f6221b6431886ca49f0b8c1d251ef83c247ba926c2390c42174a925c2612493453c3b85247829a12fa922c5790949490e310806f04dd3d7e094812b1ebd490626a9220a47f021c3d6c7ad247b21dc3b9523b909e1f1e43887c6a47318c491bc25f246b453c425523390ea1f0a918c4090862021c917c7fd10ea1dc2916c461088e369a915c279058548a677b82f91c75489e03584a4a44b133c43f881b90e6206a911c695022a1292910c40f08ea487e023842c90f7174c39186b10a9d1da643d8769106a162a394c3af0e51106e203841aa43b21d43fe521b8a86124a90cc3311945485e1178246a42b01b404e521380d601c42525211880e176c229841aa41f1dfc3d7520d8af21662905c2f90bba00ec12452098bb6115c319520786c61edc43a87d4a40b09e40578114a407480c094811b1fd5480e7e381231f9d48060a28186a3ff160c1f98740a2a70fac8a951fd8aca108424951fb83f20f5c0ca821ea3f3191435451f787ce1c8436e87490e7d47d641d883d0fd547ce0ff8228a3e31424202c76b0f49063e0fb858b099608220c4c1890022063a201c237008a17ec1898254814b10141c384028147029400680a2a3df01b4051475f8ee61d76005875f0eb947b639086dd0e7e151435a51eb8b1a47a639b91e7910a20ca8f2c8370f2b21cc3ca51e387e21d0a8f0c6030c69477e2ee8246a3bb08e413751d9847247628edc2390c4e09ba8ecc34104e1475e1f6873c89cb1364272854ea3ab08e430d826ea3a70bac1d251d18aca125a8e7c6cf0e354736171834ea39701440c551c9a37e1f5a8e3c875109547160a281b68e871c843a147d990c61f62135c23904d5384e207823700a600a2437c5650a9d1e3e43b878e90bb21d442e47658eca21ba708ce131c22153a8e1d1bf1099470641887f8a37f21dc3d651bd86b62cba3dac04f0632062a3b3c7670f6902c610180b0a35b187c31382c48edf1ea42c6876f107d1e868d687a0a37719bc16451b9906616328dbc62504e146d611c8272a36705140d851b182260b228d7c3c7042546b64438832a35705fc0b68028a35305a40bc8028a34f09e416442138ace084a8d2c56509d9468e24f9096845716040ff8113045546460fe9190a3431c842bf86950e81467e11c862704e546761e084008eff21c43bf47f782c61fdc3c8c8630f21216e438885aa3371584249519990ee1fca8cbc62704e14656419881f910e207a8c9c799106920968a48834904720f4412476b8ed6208a8c8c569078208528c7c7f910621eca8c6c3bf22e544ee2b4913a8e7b1c8439e518b8fe621dc42651898ca219b28c3c7cf10e621fa8c2c2790589460e3b68880a30302cc32b9172a2ff060c21584f4a2fb221443c517b877e0fea8bcc373228145de06e8214a2eb08ec11e83a4a2e709e41515171a2ba0fe28b7c7e70f3321f43cc516d829a08a23e6c87d0f9945ae209854ea2d312dc284516781be092c152516582a21adc277516385c6458613c83c30749457e0fb855d041145768a487e6a2b70f140b99138a2b3085410883c50315455e2ae872aa2ab05ec0fa515383fe06a411451518bf210b28a7c8750f6d1fb63b787ec90831d6c42085b4a29b0514014514b83fe08aa8a4c87d10f5451e3f29145910e1e828a1c88d0f4f20f43d34885910e22128a0c3bd07f544fe1e1829ea27b221444387e4a27707f407083c704291db63b6879c842707f40ba8212a27307f4109459183ee155c1d682088b1f07e42b883d1043d14d62c885350b1d) (q (ReplayFast.packedGroup 6 0x28495581d926a221dc25391c7256a4c6c30a85ed0c8e1a7483a45eda01241a41ac85ef0bda418c276832120e2132417e8d46a6a341a4833906b08ba4d648329351236e4d6a9a8c60708ba4d4421884fb243a41cc425883b20ea1bb48385359a0d611749ac535f862e13aa20cc4c908314d76031929a8f831f04929535b8c0e18d4425921d0862018c7fc84fb1ffd4d669a9887d26af3f9c8bbd06b20be45dc8395355828a456298dc54509494c261f4834ea5f741ac2239064a56b41a42229064a55f030c01452a58eaa029294dd2530c260ac43e0527b8afa452a86dc5630421221e44390db088e43823e0c8050f82097a91cc62123b9433e86790db087a4342867c451088a433a8f0c7530149477e2c083f3229545fe3c8800aa2ef018443a5159836606dc86ec3eb0b02452a443c45d088a437243ec627087121de30c8438831f155c0c748758c124a92439c05b253521c622792ae90d308dc93d486383fa4562424c6092471211e2eb8630908b18248f0408d8c12023241ec473261120ee225931a9063015c990482f80b64b22187c065061d20b603492fa845f08bc8ef482b8aca45fa104c1f70411086e0fc821a844307e411048298ad245da122c22f0489090e1178242849308bc124420b83ee082a103c1f7040d105e20384168833101c20c441f880e107a10fc1f9043d08760fc821c84c708c4131425b8462096a12fc23104bd0976118825c8fdf115c95a47a98fde1ea23cfc7ef0f3d202641e8808828720f40a147e3907a20ea3c4c7e30f111de63f187788f9320c43e448039062200a3c3c8310f0d201e43488068f1721a43c547cf90e61f3a3efc87d0fbd1e3643e878c9017221c40547d1910e1f423b1c8630ec5121e4388486902b21c440a47dd90ee1f72170c87705c11df643b877c8f9721d43e5475990ea1d622dac8490b69209e42385b4901f21142da453b905e14ea406c82b0a75202e413853a901320b429d47df905214ea243c80d090d1f7640584868f97202424347c9901e121a1c2c7df07091e363ee838485c31f2417047638f960b820a1c78d0285002e3b1800a8ec31d8400547598eb2002a2e4c5c90cd948ce0fe9232a5cb018c97252618ac64982950c07b25410c960f48324a59b01a4966435588220d52139c23904e54a1611b9284a48708e4921525f8e46497a123c5e3048d491e2099246a5271c84949525380d2494a8bdc3e322f5053e100814e8d6b1c8c35a428384760a0a39dc7210e751cfe390873e8e831c843a0426d847209b2107c1fd041d08460fe8210842f07f410b4257846e095a12ac23704a9094611b825084a708dc12946558e4a195221cc41108710bbe11e82ee897f104c25f424f846e093a113c1ff044d08b60ff822c844b07fc11251578776455a8dbc079236d4c562bf9314a6a7188c98751d980f247628ffc72123fd467e03e919ea6a3018c0348ff0a69f0e641c9834e84df00a42e2826ea69b068c014534b81ea00a2904c45724114d26315871aa68f169433a534580da0a9e0ef80a084c31824118933304c10a86150838b054d13962fc84e5243d4d0e34386a2a68305440f7533f8cea169431752b5807a4ad299ec105026d471e29e84a48f6f181c3db91c7250d458e1f49162a677011c050479d8f3a0e1441e87dea66b0bc40c5434380de0d0a3e0c7e30f811ede11887b704c20c9c0db523783ce010c99a51e1846247841599236a47308c41599238a673011c23a92aaa66f0bf45975209807a48248c592b4a66b01bc050408d811a4cce91a8632a36f08e41a591b6a32f08e41b89196a663160425152898ad24a221a1c2390685206643e8818a65f0bc40b152b5880e176c95a52838afe153a273c4e725051076203841ca65b08c413047fd8c0e1ff2995c119010d4ca63038430a64708e49915327805e07340445325821600a295cc23125714c8e1a09196a6431824964531f8bb6180c318531d824a021a98dc5d9250d0d0e3128342a633462c94352738ef249cc3185317a4e61de298ac69523c54bd60f292f4a627492404152e780f64b9a26bc4d70a9d4c4624e854ea61f104403d8438908719d42da885f10ee210a986c56509dd4c2e1e991eb8ade47aa42cc87710b14c2602385ef244214ac05053078bca1334361478190ea1e02430c87110c14c162d482d8a607079c97a52cb8bde4b2a980c0a701e14bfe2bd859ca597138c96547db910e1f6c1c252c984624b2297ec5a308614bee19792cca58b01a496292cca5f308e48cb44f583b20282278c4f10a7e13d2962d2c50f814bde1df829ca5eb010c050442d881e10b2979c43125b703c43c28800a467159c10847f38fe621dc03492da8b5348cc3db430f8b52168c1978260860f0c3c18383a4a58f4b1c044408d84620232978c64b0cb94b9e30c841125cd4bbe2e292ed8b8e00a2975c48b0a9d4ba6208861725cf11b421c52e58c1a10c2971c6dd0ba54b862d19230a5bf11a432347f990ee210c2da4271847209c23b2c7650ff14b7600180f0a5b71ffc929525b8462016c046c61124b5022e045800101190d0e1a18270a5b3101c019841ca38b076c8e252cb881e4b2a96bc61324614b563cc87a2a5a70a041d252d1893e04e291ed23d0fe54b3e01992b6a597014496552cd8462184c13051d98c364762965c4730859492e11881c5065e) (ReplayFast.packedGroup 6 0x4326309806905661f0220cc03d0831431e313810523b941c633486a2a0df176c98c81e6a0d7499c24950658c0e111c831c4311fe6200282fc2bf0c4246d2825c145269649da824c2bf2471411e91a81e689bf0fac1a844d789be135a7f3c36d07f502360468fe6a08b00e440850438b161f7c41a4811895e204c4089199243a4bf281fc06325ca0ad496d502b85c60c6a7ffc62523b93ff6175925e9fb70a042e947ef8a8a12a231bd18b0c6912c60a7802886ab1524252408d8c6e12c4031808d087641a423c847520d60d548314637811a12c4217850b0c6e105423d907509f61bd483946378c6e0234831847720d518de258808d087618da3c1c42f094d18de03186070862487431b45a58c061692258c4b1207e4192258c4b11ffe4192258d06520ce048c3c1808d08763ff43f784b1102a213c31a47ef88d6189c03791dd0246418c3f786871fb51fbe2ed82a9087641bc301862d109a212c8cc87810fde40249aa902b00be03c4001850d08393ff63c1806f0c4e023483391dd0132048c7fe8687154140fe046846f20d11696408881510ba213c33a85a50c593ffe046847120d53ff621d906508d641bc83186030bb618b47fac84f1fe720542574fe587ca10023c1c7831fcd3f8e36784ea8f07417c3c1808d08764d727edc51516751e0e82f808d1fb6023421d878320d53f6e23890649fb30fb41d248878f321642422c38b04291e167ed93208f074c848a786368ec3212c3aed21d24a50d5630384310bb64aea077c56109210236077806f011a0d5215dc16f029d0a9e2ec863283cf00e490841938bca1072077c0ef1fcd03ce271842c81df0a9c07980ef110e02340c940ef81e60234153807126b6028c05081170056010402180ee8327079c42285ec81df4d44815805f0576065c4b2819301de02a47e542bb80be23b482f8fcb20de1d7405482bb0f0603c22f6cb35032e305a0f3cb350332328a079c0f303ce023483385ed0e2603cc833808d03ce0a9c7f285ed26e63fd49658fe325623ff47f9832103824cda2f6d0c91ffe431a079c08d01e601bc1aac0a1008204dc05142638ec203c2079c35503ce1c4c830835504c6079c04682a720ca417c833902b0146045c30990e125624b2c0799071064240240cb933686ab4bec131c08d054e419c038835510ee4d6c21c8601207e017c05080a3008e010408b85ed1fb202a482182bb208a03c419c878504c54116873845321ad410e872845321a940fe99d90429fff011c03880a083cf419c0f392b49fe3453c12d41e780e221dc951408d9fe2079c04682a71ffe01bc253862123ba1a1c65c4fff83d24b127fdc3c122713fe61f282249fe30a9c0f39378910f40fc030929b208921161f5822483cf0234153807106aa21dc43e81e703d221147f28ff31ffe3fec7f8806510e921168bb906083cf0a9c04681e700e24d6c43e8877110e017c835905f108a41ba443d047207e4d6482441e7a6e23fe2046d06721a6419c825808d03ce4ad2046d369110e023402085ef0a5610b297dd2fb20cd221e825808d00820a9c83381ef110e17bc216856526361c24277504b811a0104833807110ee10e42db842d0a564a8a4b1c56904210236833936520960a9c0f490d3011a471c249408d80e20d5443b887d06a602347f28ff320823fc2046c353011a4184820905e81df03bc4b18760a1a7434c870d065087a418a869c07110ee418c229906a8ec31e143b05043a08e114c821504ba0963f9a867c5650925412e9be904b26f51fd640a87f4a097419c9b290cf054e01c41aa887d21a541061978ca2811b411c8209043209640fc2ed80610119434e86981e526ae4182869d02b20d2017c835900920c63f2c82f87ef027a00d420380a904624daa867d0cf00e221dc86990d108a643829b8cfe506aa13fc7ff536786e20d4a9b2d37126ce4d949bed37326f54d969b8936526cf079c0f492b120ce4d9c09b83211596418480482fd20e118de42586358c6e168c31a475d80c208c48048fcb205604f401a80a90eb94d969b2937b854e4de6832906909fa40aa962d05f20c24b14197902aa58b4b1483253778bea125a9bac4e922a14d960238071087216dc216852b054e01c41aa935b087216dc2548545008e10b42b2936525ea13bc3829074a6e701c443b5371808e4da42f7842d0a564dc403892b520cd4dc60238137013d4dbe2c1822ca6d3419c9b4807125f54da6833936925f54db67538ea90a9d4da602382a720ce10e41aa85b7085a4da40f492a2a6d314ac9b2c1ef09d21c6a9a8c581044d4bf697e841a854f0a9c9b44ff78bd613ce34c8646854f13cc036935110ee0a9c0218041008e4d9483344f380da4d4443b82a70086011c0089067219e07840d981b707d6452c2a2853d0afa14cc38384f29feb3fdc21e8ff4a6d71d643f8536980da0a9c0089158a6cb078404a936526cf3f9c08e8fcaa6cb471c98d924509da2bb4575850d20d14d46153801100da456403681df03c24d4483042638f76098a91ad18b26c13f6e91a93609fb33f6c2298fd8a1a7117422890d2a643018499053638c12097a9b0c5db0c614d6e30f8438a1933fec2238ff6a18f3fec2298ff48bdb432422990c6854f17b403682a720c14d660308844a54741ac22e906881e70184158825f254603ca6a3c71f0d5e1c722f6c06d20ce))) (q (ReplayFast.packedGroup 6 0x4bce03192f2a9c7213431a54e181164f240958ddaa9bf19449264481881e104424054dd840207fc0d946338c0a18caa6dc24b0539536602e94d783a20222977c20104064bbaa6ac2f90662324a0f1c201072a0e6c0ff81b30376078c1a7408380b206fc04154d38152046c05f54d188c2127c78f4f158e023c52a67c41b247a021a760c77d017d3ae676087011d715336363831ea99746fc3e254c9825604946ed54c786824a7a721c20103fe06f40e581bf1d3e390c1a081b0a98b4c5c04354c38ae2522aa60c2b502360b622d4c2b30c1e016c16c85a904bd09be11c826e9c23384415a82b11db138462a485430a9a37ec1598e10a97f3b141588dfea97b150c24b54bba492021aa5cc3d107f152de3039230a96b4d9411754b3a37e52c6426862ea95f065c10e53b78c4e01f49db54ad830205d41bd54ab8cbe19942e954a98bea17cc27554a78aaa45c439647e98fa61fa2a52c7250a9d528e11d8239058552862ab9186a93f1094242549d8ade07dc2ab87dea93709fc1645499881e1242a4bc3eb03520892a4ac3eb035e0892a49c557290952462ab94852326162aa47c557290a464c2c6548d81ba085aa45c22129131e842c55487910a45141ef9469044219bc07284aaa90b0edc05c820aa90715bc2b88c5ea903443c7dc8443223951fe25b851109a551f637183ed28f715fc39f42cb82e60c82163c2cb07260b1aa3cc175246551961e29464a8e7041434382c88e971d2c3429472a8ef05d42765475a69e0b12a39c3f10e8151c606b8210a8ab0de4a2a4373877a0dcc1ff546f80ea09aaa36d2f9094d51ae9a9887d069d512ea25887ea8d30f7c2bb8736a8cf059c0bb8028a8cb05cc10754638bee094aa0bc151282d51861f19178a57b170c95e46b18d6212faa2fc34100f246ca0a3c6b3028d4bfe3a792fea37703948dd545d8ac64a52a2dc37507fd09462fb8250a8b31d4ca0054578e924682a2ac3c107fd514e06b91908b3715ec3a3859aa8a3158ca21544f8e8a1a147c8544d8d0e0414254544b9036134a93cc26524f1512633386610ba5511e35b9156a88b0f4c39a54438ea24a52a20c52f25153f9e1f08fe6a87f157ca1ec52324194a961bc92a4a8131d4ca04543b876a1b04395543990461422a1ac6830d4903460689434a86f09e4082869507e20b22a1ac0c5005150ce07c80b0a8630b8c18f542f892650b62fa842ca8571b540c88352a85305ec2774303876a0c0c39554278fa61e92a12c62104d9508e4428736a84312ec0a7481d8f3e2072a0fc37907f550761bc83fea837195c396541982e60c7aa0bc6b7063d50563a9941386f20292a08c1510641503e0bd831ea81b01d4014540b8cd20364151540986ea0292a03c3e7280b1d2420054038afa454aa00c3e106de0ffa9f4c3ef27d14ffe1ef873527fb450c110518782ae0822181d18706054fee19193f987320a7a9fbc393053d4fd60c09138a7e7202444644cf9036133a9f8c3e308014fbe1f182c8a7db1b6c39a53eb85be1f6a9f4c10124f54f9e08082c89047208c44653e581aa08529f1c04f049d4f860c8904d8daa0d427ccc56304293dce1f0836d07fd019e8268f9900d2019c7b94f99a09a3e640328f78a09b016402d805d20994f7e2f49386a7bb076493b53db8be20114129537388e24dca8e4d39705f647229ecc057023e020a9ebc1cb270a1eb404552b7807e4e5c8c792b6a29b01cc8a653d58256022a9e9c61304bd4f469c38125247d4f3e2d1825ea79b1ddc0454147828e0bba82fc07520bd4f2e0188125247e4eba9e4c12501154f1e30493c58bba18c20c9c4cd0325412603a9048a787182431953c18096094a9dfc46708594ef62308634a777185432352df8bde4b7a9d1c5fd27454ee62f382ff01061eb4124539b809e4e6a869c5e921a54ede2fe805325b54ed68ee916304e14a3e0278315049e0f1c94753b3809e17ec18c825481e7119c07953b1805e072c43853af8bba4e1a9d6c08726af1ddc9ab53ab8fce0fe29d4c607089e00c42ee93a08507194c14153a78bba180c9b29386a65700b402b932aa74b119c43e53a380a610b29d0d273010d1e463c882488eb7180c3ad533b8bd24cea9cfc05325c94dd60289374a573183c95c539d851a02fa9cdc5f127330c4412a539785f64e5a397c8830e5d4e5e2f38248a72b17a420d53938c1a00b40939230a7230b8c1a851c9a3920d8a3c8c79102c54e3e924825ea71b01e4972538b888e18c29c4c7590ef71dec05f521583c248529c3c037051a485a9c2c03d27070be4124538188f20114955537f80ca0cbc9965359807e11049ac8248a46b48d4426537d85c60fa41a8523b85b248ec31a537b8b6e094a9bcc3c322e54dc606c8494a6d7011403792e4a6d317c41295365a37e21343185359a37e2134943535790a618d29aac03f0bd24cec17c934b8ff61d9c124533b8992107299bc75d0f554bee22b92faa66b076404d531980da027a97ec2f9241647241b252fb8bd2485c8c7841ca5cb186c2f892db84e2477412a916304a54b162fe8254a5770b3c52952b58bfa094a951c06d03be026a94dc047013d48d68df82488f6316048f947918f221ec28c5c04708ee027a8bbc06b0135439e0b990e5878a15a489c50e18c62213486bd199083543563049360a1a700fc20e824909824cd23c2c6090f09) (q (ReplayFast.packedGroup 6 0x1ac6c94eaf807e3c1a743c5bd0b7e00a272ec2b1130137269d785dd26c936f622384531df51e1e01484110949090e2a182430f0e08e49a34d978822128a3c3c243073e0e546cb8787058a53a42088201040636f44c080289b7b150c72e47878f0e37246de4d978f0e37241c6839f29e60a7473a82431b2e49f47054d979b7a3a1c6cb8e9b05663ad26cbc28d1b2e3abc7698ec51db2114c9d34eaf85663c347a784530c12411a743cdcd0566379a705ce6105663a1a6dec49f1ce11e1e1c6839f29e60a7473a8243297a36f43c38e111baa244c14689ab275e1ecc8e08d9703ce52fa6cbc0471b2d26ae70582b11da5244e74d82b11bf11e1e73a8dbd02520e541cf82c3071a53cc14e94bd03fa15249ef85bf0b9a26ac489828d016e3a6c6fc8061095203c43c387bf27a23a6c9908eaea7bf090c2a1934789264b861008203081e011c0144dbd9b92090c10085430406375c2088dbd0052397602384929b7b39d41ca839f058637346de8123056204dc4534dc9871a0e7ca79829d1cea090ca5e85431b92124c0238e5d051a365a93ed4bd0ca20e341cf94f3053a17ac9e84dc9885e15246e68dc924fa378c6ea84a2a4fb111c6d7c761278d36a61cf8395040607fc08a849f0589365e100820312fa25fc0144d91885e53a26c6c2fb18e5090e1218da91b1a3c646cb94c90a92128c2528d9125ae41247654d919b1a090c78c8da91b2236bca5e839f04020e3410184431baa3bfc709829c9c5f4b5c7624d978402080c72c8e1329f5090e10085430406090c71794f11b2d411621e8039095e411440980071d8138be6c6854909460e341cf823f053a52f46c88d8d1b5e37562f593de848752f46c88d8d1b5e17ac1cf8201071a080c121844908aa3bec709829d1baa4f7c7924dd58a9249f2121d4c91b1a090c6eb805d0402080c7178dc91c2653ec6ea8ea7810e1dcc8cc92e1083538be02e8031114753d404342438a86124c75394e5081e0e341cf823f053a53241008203048600a409d88a284870e341cf823f053a00b4a648d8d03fa0144212842b178e33dc9a38e2f02b2058404587ad04854d1e016805d268d53966c88d8d1b5e52f41cf838d0a92150c2a694f3053a4db42f5939329c93a9e1468285297a36446c68daf0bd63a9c9c994f329cb3ad49efc65127a31a643364ea7851a08042a1820329e23a9a6d7cde31b5e3cc478f94c90402150c10193d129e23aba9e8c05d089200b49a3d2e127a136366c88d8d1cfd4b7e22a8f07a9ca4f7a771c2391e0d36362a18d8d092536d66da8f0308aa3cb26dac45908be3bfa6c6cd8d08d221f26d2c1051535366e1ca839b25d24b9c1a84d8d8402080c7718d8d1b52366c0948da51b6a0acc307921b1c26365c01b828d05b21f143e191bf10ba4d1c90b4da5a5be10ec6d2861929fd4b7ea5e8da529da150c96f8492a9db3b8c6cd8d8d1b4a0e7c100838d072a080c1628db50566486c7098469053a365c1468ccc9e0f17ac1cd854d0ca2174c38486fd0d693b8e2a1849329da3b8c6e6805b299208041018e131e0e39646f39505810e492495c54ed9dc637346ed94c91b4a0804101845508be37546ef8e131e0e4b2c9738e591bce36fc6e181bf26253b8e7718da50c3253b2783cda50c323c1ca5e54ed88760e7c2a48395040607fca7f82c529da12a2a81cecb08aa3b12989c05b26264ae2a80cf3708aa3c32a7fcff729793b8e2a18ee3092553968c793949dc753246d294bd073e08041c682031c2611a414e92df29ca016c77154e58406080470994e51dc73a6c1468cf90d3e3b8aa72c02d010e1dc48a782030402384c95c8eb5051a31e296fc6191e0f1a6496f4da59b220e7c100838d0406378c6d78f311da60494a7f8f4f1b4a3c1c709829d1d5e0a34a728a909b4b53fc7a7805b024a00b422a80870ee61dc48cc914f0836168c4178da4a9ff016c092802d0402080c15992b90f761efc3e3877705b2021c14684551d5e384c78354fd82622a4aa7dc02d00663752a7ccac315ce2ace1678ab2a9c31834918520fa41e02faa69c36b063d3966018802d1b91369624f8e0a9b23538472c82010406368470994f91b1a365c6d4828d006e4ebc22387af1b4a1dfc24f94d31b2153e672c94e108761184227935b1e31538672c8201040653847098da19b42116c2308efe9b4336a42298da0a9c3396410181ff29c236346da8d971b520a349d781290f5e1f1ca6082d91b220aa4a76c13b02295386231845b08c2113ca648eff1e5a376c79b90671e320a349d787af0f8e0b6415993a51d9539666c994bd299239646ed94ed1b9200c4a7094f59fe61dd272cc54304060804a788e58a9df53747254e599b265324a7794f51cb23972a7bc2bf1d3553d62a485430a9a4db49e593a700b6015c7928ec720923802a79c2010a86080ca78ce13092539669d793cb274e1ecc02b80590eee4f240de94dd1cb2127c6f954e1a9c2021c0de805929e553b6a7684110402080c11b85f71c2600a46ea802b009e36fca7894e1010606f4a79d4dd1b8553c63b987772332214c0c9931f26c237ac6f386050c1219446f78dcd0d5e4932a76c2010406375ca76860700ba384c6ea8033298b53149b054ef805a52daa76cdc91bae4ea602e93a8a9d7021c02e8e70a9d3152425154e780d2212281fc0a9023640faa72c49f0269) (ReplayFast.packedGroup 6 0x9641ab8e0b1d2238fc19c8d108057016c30c804b009201340158013001a005474185eb1b6a14943578e211c6604ac3b3c0870ee646649ca46af809a36d402d802b0d5e1dcc3b89199229e4ae420d804b1d0617a43088eb48d5f021c993812b1e5918462f586510d32037c33645259b6a016c7418e2b1d463bfc781883102564c9c98993b90ee23c34787914f0ca2174c3578f130c2220bc24f8dfe840f39843b386f3001a090c0258049009a02cc7418207135604ac292870f1e8126ae74186f3001a090c059804900961d9c7308207009a00ac4d58aed1b8a07340458773233246fc6f38ee526763a7a6f3c00d04860134025802b1bce3a8c0c98eb89bcf366c9cb8f151e1d37167818eab1dde36862f493d69b3717a49c24d359a6a295c0ac8a6c9a6b05840ad8a4c95db15342a1800d0486013402484ed0c320054741839f03fa0e5477192f923b60b248638a9d14ce05640b08a5106d22a524d5c00d0486012470e45259dfe38cc8338eeb26aa3cb2103c619001a0e342a4839507364ba4973846d1fee1c4c3a184a90636366c072919f020a081c0958e3320ce3cf47288eeb05f20ccc69a420783fe07f45788a73150e2b2c2bb83df076608843d187990416081c2ab855b02ae2bb4575852514b91d9e00686f3087621da379ce830de61d9c73f846108b6370a418c1bd037e53ba3ffc237009600a23b3ce7f0de63a0c4d587670066370a3b3c6f313561ffc4d587671bce368402a807710623b2a6d0cde713561d9c6d08ecb00b6127c418ce05023e52ec4184da19bce176c20a89ab0ece36847088deb00ae3714700c11f010d37163b88777229e214c9b18dc49bd737ec79b805b1091368603f8da91e6e045c3018ecb00b636826f3c9ab0ece1bcc6f58e191d0638046f3884c9c33127c70ac11f1c0937ae3b386f313563a0c6f587731bcf46646f34deb882253cc024804b0bb638640438deb093e380698f8f369bd7015c70249ab8ece1bcc6f589ab009a01240258e010256385424f8e250bb618d470cc00d109a214c8cc91bf0eee1074043808b00b206f472194dd1c31390e7638e429c4b07fc7518e2b0bba3c343018631109a214c8df87772416022c0418ee5037a531c7254e15809a04ac025804908223a0c70a8ea31c5637fc2ee8057010e1dcc3bb91bf10a6092431882ff0c0a180c7878f131c4a3c3270ac12b242207fc3fd91990ef22134043808b26c2015c02c81bd0c0a37cc70a834b253d3b1e0ad82489c4b194435785f32499380609589ab001a37ac70080870116016c02c81bd29ba391a700c6f31356012c024804d002637ac3b3877710a63804763877710a61dcc8cc84111d063b146e28e250ca2187c0c993611dba18142f98edf0d5e174a763c77710a64f1a700cea321aa3a6a4d5cdeb0ece10443798e830402080ca79848d0256380476380870ee61dc48cc914f24223a8c7628237106200a403b89aa9d8f0804101805500b600a411b8e9a9c031bcc6f5812b0ece1044a798e011d0612343b987772332214c90893c71d8938060438def80b639826f5c6f31bc7378c74147678de63a0ca7487671bc700cc2468e6a8fff370c74147679d0607f410187ff1bc637ac08b80e31bce0a1414d87fb0ece419a6f5cde3296e3c626f3d5211b85378e0958de30ee653aa6f1d1991bc648447354de3891a3a0a3ffce83001a013402580d30ffe4664a908efb1b863a8c6e6c12b27511ffe6e687ff265239c26e6c20303fe017402d80571d8e380415f81148ecf1d9c1174dc3891a3bfa4d5c48d1bfd1bce12189ab265601d478f951d0de637347638ed927263b2a379c243265601d478f89ab2a3a378c03980551e0e1824769802d1bae370c6f78de729ce492c2ec8dd10de637aa769c24300aa3c1c0438771229e4d8c15986091e0e48c47924de3848601547838de31da63d3c01695049e3f090c995807513563c1c79894c51e3e378c769802d25ad53164d5932b1e62090c02a8f07298a181c9188431005a20047f98ddaa98b26ac12180551e0e548a798d4c51e62113c78c4def9b86140c6f755239e3e375c78c802d08c24eb2a90c5db0835547e309882eaa3b547422784491e61547678f84611e314cae4d583549b8b3b4c76c931f1d8903b67028e511bb63b2c6e2802d01520ac40764dc5a6563712a7ec8250e5926ae121807700fa3c1c03f94fd1356547403b8435026a2a6aa8ec4611d960ac470254fd872a090c03b839f00fa0b0c783807f29f9546e1b58377036954660259518a57f014495f5307809204ca3b2c765260d54662fb829b04a5545e0978242aa2b14b42cc5513801a01041215511830e0c8a743c20104063a1aa87c06b06a954362a492128f23179c17f8790aa171c4c18f40ed81da1dc2a84c2b1038a0cbc9ec924904b5541e2218430a9ff1fcc9ca54f38402080c11c807d005153c62f4803f247f48fc90b54ed83fa150c10180e3009a1242a72c1c501155346293848281db08c43c0914f04be096c07685af03361d62a65c5770441531622494d08feb1fd420d4da19b42531477f54c99e6e4ae476554bf8aba0eec39654bda28e0fe28edc07d23b54afe10081fd257d4f7e1588a92a7a34ebc9b2d4cb05b14d1e98b8846a60b11249c9527d85664c1495c51c18bd613ce30a84f2a2ff45fc0b14f078486371408d81251bea)))) (q (q (ReplayFast.packedGroup 6 0x14c9424ea3a272085405691aa9d3f0b8c0c094d29d3715dc43c9145110a0884741c2b528d139fe1ef87349cc30eec2ae879922920824a0b91569cbb15640ac83bb041139662b993ec9ca31b7c37294aa9c9715ec1f6873e9c8f156ca424e438aee4514442821f06661cd2719c3ef022608b2717c623087138ae2b7858a9c4b060436784ee9c434ddc2494e1d85ca371270cc0d528c9385606b94789c231b8c1a84e0b8ada155c2c54de18d0a1d148ff4ddf9bc2377c2a74e098ac2165a702d1f1043d37fe054803522fd37ee2ba8197043d37e62c08df58206452a6f9c58b1bdf479c39a4deb8a1a45a26f3c58307e61cfa6f1c53d0a8a376e36794289baf06a41f5834c9ba31a0c8ff4dc5858a0b24056940c9b870f0c9fc831c9b7f1574105473b8d1e1b8439d4dbd8f3e220c3964db580ea49a2576caed0951139e02884e7285936a62b482149b371a242e94d918776082a576d26b00ee128a4d5c3e719551cf61f886850e79244e37092e291530fcc2c191ff0e7e19f497148a787e64dba451c4890a9d21c601985db10e2176c9438033109a4664288841c907b00c42ee88709063016c9b1482fa33246fc86947ff80de20f23c3c46900fa21da3b3c06d028a07640db46f38402080c3ff41e380f64d4c0f146af85fe0922308c42109090d5603d81e284c34ccc12f40ed865e098202ac073037500ae0158d9300aa03b414dc06b2a2d03b674180ed0536184403883548c23544c10085490406090c24685ed082253cc01484a91cea39ac1ca839f0586114c2288f431c123b3c34c82b1139d17b67358e7b087e39c214dc0550536544c100854904061e1c1ca82392946260473082b11be90a6e1cf839503fe0244037806d011e0b0c64485ed11450156a898e83040207f4101861108762bb412180e3053612341428055047200a420889ab0d5e227a02ad513040607f4576824301c60a14741848d0536184421d81ff00aa49ac6d482a9105e1494418405595da090ca898e830536184421d848d040607f40718285073e08041ca82c30d5e015448988a7115200a202ac61108763a0ca898aed04860a6c246820303fa038c14286af00aa08043b38411118200a2357c6f30a4a1aba576c6110876544c741807100de024c035806d15da3c1c14d848d0ece0232576c395073e0b0c0ff8a9314a229ec0cb88a39c8e0ac46f94767840607f407182850a4a228a308d5132a1a027a292c5e90a4915362f4803f0ecd03b607686112a2601c423792ef087103b60158d9301da3a0ca89950f048612346c88aed04863a0c2a484a3094a0414343829b0a9936460ff854904061294a8b811495db36f478c84411dfd03b60768e7e93571524a8b89ab09450a6e0fe82030536038a451cefb1d8a4d746ff454d83fa080c0718285040215242a1854d03fe228c0148aed0bb614949b690670c0e4e2c42588c50d5e49ac3ae94f709452bb62a481ff1df63a8c30385dd0c62231442586f30eba49ac76282bf0945228e0ff823906aa49ac154882f0bba1494418cefb040e3b12417c5490a8615349b68e9b040f01a41034525807e14923b3c19305fe4d2a076c02b01da11e46c940ed81da3a0c2f593bb29d11bce77f81231bfd1abe83381231bf118460158d9289e700fc2f4921681db3a0c34c94e880ab07f4101866901c500ae74186f300aa10ec2f584f329d200ac3798e83073e15241ca841129e603b412180770586184425440ed80aa3a0c2468411005653cc1cf8201072a080c0768077093e540ca808029058a0acc4c040ed80aa3a0c2468411005653cc3798619073e15241ca82c301da194434c86110d2e36d438692e90e7d03b62a484a880ab01543578e7080ab03b40158e83082253cc2468055106236a408b8def1cd61044a798203040200a411b882f0066021c3b8914f2572127c3b34831882200aca79883100b6015c6fd4831872a104401594f3073e0b0c41882030402015401480ed1d0612344518dff1cba3b12451c2371d061234208802b29e600cc04387730ee246648a7882f272a106c48993ce80ab03b43798e83091a104401594f3073e0e5402a807705861844a8c88a28c23006c30c84110bd61842451c8310ece228c77f94c9006652ea3b3ceb50ece3c32451c82f25723fcc3dd482f9d363b143b3c0310ecd03b601586af04863c1c4178055003a3c64a79807b00ee03b2417c24300360074783802b1d061bcc2f5807f073e0e54451882f0c3253cc03b82c3026a2af470886118ca21a6434b86110ba520be12180551e0e1abc41748a3a436090c02a8f070d5e1bcc234882f9bae00b445146af8de61abc016802f105e3c1ca7d8e591b7e376c965939b1bbe37440e894f5011520be6f186af9b221abc2178e830de617ac2a486510d3219b424682850536036441784a513562bb40958ecb29fe370a576c05d29e238ba4d5c20303fe0afc03a8114906304ac70a482f80ba419c751812b1d4d1f0600e92548d5f090c379842f0d5e0d5403980751e0e4b5c90d8e4709fa11cc76746af8de63a0c8e08d908c2315241ca839b0a9a1b7439f87010d69149620d918f242d0ce66cd81cb255a1eca015c02b29d23a0c379800d0c22090a103c6130f8100ae0068243009a1bcc741839f072a1864103825900564ba4973846d1fee0b1419c8e7508aa39aa19cc39b072a) (q (ReplayFast.packedGroup 6 0x4eac657837523c23302ac5c6c727c95626a2495878caa174a702c4b71c0956162208faeab070b8c1a65581852e0e92abfd1f300e6452aabec3c302fa036c107557b910a3962abcc54523e555de020809aaaeb49fc1125205a40a49ac1515269808202726cdc56724d11d062bf873b1b361d028a1c57507be39640d09142aae70c241d2557182a207c2aa1c58123e6550c8a5556f8e6a3984444556d85c61b8c1a7550987765422ab5c041053955a61268dc2aacf0b2416186212acb01bc138554587e25512ab1c6e31bcd5586265872aaabf105426851b184f246c2863c667218d46c61f791b0aabb065419f555b832247ca42ec85d10ad06062b38180aab31a0ca75554b8aee47eaa9fc0e12a2715a424b53aba2764eaaa86c74529b94eae66093ab2676266c4cf8bb9075e54341e9951311121e8c3f383f906b254740ff85491836532ca9ed53f28d15476171950522c61c8caa553aba67654741d7950d07a654f4aaa93aaaaaf0f341af83f8aaab2ce41af8ca6a4a349443615553875e1caaaa8c0a31f2946c634391b0aa9f1b5473f554d87220b9493f914aaa7f19bca9f554b85c6458c1f4872523cd5526367817b0641551e3228482aa8b1a4434593b8aa87068c93f55418cd20a82454d1ff0cee22a2a6ec68329b954fe07284a8aa7b0ebc9c99513177154ee035807303d954e6025820eaa6f06ec0f85535a5be223a70ec39107323872a99c6870d4d54c673f9143a286087a9f0ce7f27c2087aa95c5810d0e54aaa97c53f093154b60bd82e529d15476a8e9392aa57044c25453cf847a4f3aa93c27907e21a1439e938b0c4a4612a8ed51d267653eca93552984ce4612a80c3d32a01549e1e983af2a4e0fa413c8bb92a2622243d194a7183646eea3491bb2995549e1d78bb9194e544ca92c8891cb1548e74b8e9922c55476a868cc0aa2f460c6df5513a2921e642ae8dbf0e5a02cc32b9378aa1f14f424b53d38d2a4f4aa86ccc325d24ceaa84d1490f320f0c2ae8e611b7e1cb4a78c39929e1541e392827d074954161e1824d0d9a0c72a81c66f09514d662bb9358aa0321e444194ff9c864b7aa7dc173078653ca9a4c6d526914f5e32293d6a69b069c9a654f58b0253d2a7bc06b013d53d693f84a8a9e7038410754f18166195c15154ef849a1b3419054eb8e8a3e42a74c1a3284149fe087927ea9cf1d1494954dd8afe1d0298cc1f5263207baa6cc55d0e59535e16e87daa9a70f6c110532582224c928b0c20105ca45829fcc55d07765314104410d821a4fe2a64c24b02ee0c82a63d0ef20b60cbc87f548d82fa5232964c0e907b64b22a62d18322ad52ee2118494854b0f0c333824d054952de73087a2a95f05ac0be8028a78f0fb417186450e8a47b47c886e3278e1c7433b867d1bce0d3c1a885310f82493401381b2a94f06a471954779d5613c2a2fc3cf07a230eaa1dc4bf0a9d50a6310941980f24772a0bc55122d53f6e1cc838b073e3f6aa06c1a116494ffe1cc838b06394fe60838028a7eb47cc8b681b6a7db2dd40cb8c50a7cb0b9c35a47658eca064a9eec31d063e013c1294a47948a291c2e951ed85ce1b1c8f653d78a621c6a9e9c3f125f609e40898e33236e0b329e7c2e500514f1e3668716a7730f0c8b0917505ce174a6dec3b90aba36f490d53a58f32486a374c17b264d1b9e37486e6a72b05ac014539385aa31f29c5c2c526de0b229c2c04d09093f6e8ba8fdb0749334616982d519a14da60259368a6ef012c940536f80ea09c26e8c7451ba14d8e17383a4a6c3103c208847aa6b303a4110534b8342086a8cfc4270da217fa191d19f06454cee1698c8ca65701bc1355327884214a4278531f860a0e9297dc58307e61d0a0c0c181042d4bbe34885d28dcf1b9c2e952898aca4a22751c5671d454ba63a291a0a0df054435b852720dd4b8e3719314a5bf1fb41fc52cf8a5251da964c57504414ad61e380e105454ab63458654a53f0fac1d2529984fa1952944c42109213b1e1e28ec6a50b06842ba821ea4d30f0c0c080e1042d49560bd84f0a497149c0c0906ea4371574a4251f1884617fa8f3c5d322fe099c1a7519f87320a928c3c6b90ff145fe36f86e50ba545a633c867f0ba5137e17184dea1a70f1489c50c78786093413c829ea0df10842785047850219527fbc67b0d02174a438c44110e13fce02d9508908f18244234f4f875e529a7a1c05b29ad3d0622694d89e7b00fc97d475b888e1d6a79bc5e926b13cc6223906e9e5b181c9c54f2588a6411a3c2c4530f093c7e007928890d301444344e9f8d9e3a7a712c5671c4937ae2b68dea9e33176431946af8bce1aba559c2d315653c5601892de9e270174a834f0f8aea52ba041c02f01053c362bb93fe9e0f0f14a0c4eff8766461a77dc037272907ee03092c8828707ec0a14763846a1d8a170c23505c1121e20584868fbb102c3ee47c988161f223e5c40b0f953bbe0e092989cff15dc73f4e5987b23962775c5790951378e2958de29b7f0eec6df473b8afe1cea772c561092d3b8e01f93949dbf01a49e94edd80f6537276cc55928753b4e22c92ce832700f40c941db83b6517a767c06d27b93b2e1e393e49d8f159c9fa40f380a203ca762c07b2749183630682b50c9619d2414c1fd10513ae61e082129c6716047194eb5882253ca755c053256921f603e887c9d4f) (ReplayFast.packedGroup 6 0x5b56a4596d385aa29eab68c2cf16595b3ea4596cd981e0b3c606548b8ae20f44a4556cb86be2a5ab64c2d316595afeb5f8a92ad8f0b541698c70ad8b146c57556c385a60b5459f45058ada1412b60c3b919955afe1678a90ad7b0064006818cac4f1b14b1356bb81b24742b5cc3eb1bf15ade1e983d118d95ad608191dead670e1c39f529187b637ea128ceab04a24a4424a56b186de0292b57c3bb0f3245246df94d901665a1ab56c58107ca37d2b55d17d0e595aa616f966ea81b06ac1328352a7c74a449f1820ea7db50349f6555d87ae557219cc03306711f0601087c10ba55a9e75382570bee1242177c2ef07490156b4f8054ab9b5a7cae6540d83325032b52c56709d95a8e06d8171041d0d1eab181b685df0d1c17756a183be47cab4fc01f003204523e0c7c100460452359c23d004a006c0d9835685df052c35982eea84f0b7c1eb9426ad3b051411242118ad205c4108555b8b02556ab4dc6cf281d53ce1e394f28437065410d541d87ca5072b4cc3e50f615a5e10b93b305391ce61ec8738a6b30f749ac4c0382ae300ab22c3e92c89084606e8210ad2b0ebc39656938d6e1c5219dc2ab0675568693f95a1005121ee311887aaabb1e943e9955cacdf09dc1d8878c9fcb0f047f252b58cd24ad2aaec2df06ba55723f4d1890ca259ba19ec2df079a58bc3f4833cad230d84805568fa28e58bab1bd63b0f454186830915fac6e457ab46c1e123e50086010801b02295a2e1f6857f2d0a1a243a156898dc61d0a19fc35d067d5a1e32b82a0a7d70f549f556858afe174c373868f0e85590e1f183bf2c8556ae1ef95aaad070bac1a756818a7a12a2a9ac3d32a6959fe25e86b49f9b3f340949080acfb1bdc38186b4acf759cc39b5679acf204a40958f60acf33f7c0928fbaa377451444291ba86071b042ac815b06051ce62b987389807056c6015677ac66460c76c5673877659cab3ac3612b4a3bfab39c889111e59c6b1d92dea83f0f94a0f566f8b6e1a5ab36c19924c959ae1748350acd321e43cb83b322be0bdc8ab566787ca59961df8400acc70f341e98d6c90e711343098872acc3008400980e2acbf18642e9565d87da1b8cb2dc7490e7d086e1eb87d1228a0cec10d825901ca0b0aa3dc3ed0dc61d24a3d55e9abd21e6ab2cc7452ac5595e1ad8d6cac770eecb1d42bd8166573a057c2bd015d49961ec86db24ca3962b2ac5f72c8d594e13282c2aca30a7cb27c04b2c9b17c412a564b85d65926362925eac8f011412a5645a28a22149f083992375590e13c918111121e8c8dd56418be20a82b1fc657092958f60d7946aac771e648a4915f05fa455ab1cc6870d494dbe30d936eac6f0bfc8ab56358d961c7ab19c3b30ab6058410456318fce58be1e683f8a3030eec2ae8799229246028ddc3df23754a161eb9284a30336fc8c0872cac5b185c375562b8f320822962c05325891f3e3cd87cf0601509e0d08575067e509c10f562987c60ff2b13c6cb0ba51cbe2ae83bb0e5e36fab12d17f0dee104c20784eaac47012c024831aac43428c7c681211fd95746ae887e4a5df16048b5468b8d164bbab0fc31f009e0c72b0ec023002a038ab0dc57707be087ab0cc3df1c85532e1ef94caac2f159424c56158a6212129d5d5fd008a0c6a9c9d39306ea4eaaad5c3f9228e552a9d5d5ab27274eac9c95555aaaa32baad5d5ab2c270ef492c55a3ab460b32b08c5830226583e34a84a8ac1b09fc06580b0a8231adca08560b8daa4f5a9c9d393195d582633780e5058d51b6a3682c6ac0f10848d256058be619b2a9ad5350e6d580e13f80b0ac0308ec11c82c4abff099493c8073058d57b699295eca7fb51a41ef857727f957f618d95e304a557ee29895468e731b6c39c55f9ab5e1cdaafbc2e30d9a1b1c8f352d38e4a4b4aafac68d0d26174aaf9d59b250157c60d781ad005157be0898e3305070a0c03c82c2abdb0b1ca4d826500510cde1ec85771cfe0cdc10f53638e464d8aacdc04900960c82141d59b059102be0578282a91b15a41e2948cabd71e94af4c79503a94e5676383c503fa15a487388291e3e4e5486955e780f61292af2c1fd0ad245aa9e0d5e327820c6a9f0c57707be451444293e0abc70c6c2fd831eabc31adc38f554d87d60d3aa9cc5812a9905f61e2817d2a720c82ae4c07b036d4a7e171929e99a33344ae455dfa28a3c3a702c5750a223812aeec7a70709576e145878cabb30c742fb93dcabaf3aac24a55d58a82125aae9c0e91e1957464428e7eab9f195c8e855cd80e606c2ae5c16f063d56b61f395acab93347cae3c2d119e10dce3a48372ab8b14c4322871eab8749ac0069280ab8315fcadfc683095145768ae9156ab7b0f948a555bb8aca1242adcc79b0f2a074aadbc6b7298956d636686c722d156ce2c084a8a2830f948a055b18b02454aad7c76d11191d7e3af8088a98b531490d517987ca45e2397c79f0e5d56ae9d595aaab5b1d34a6e55ab991a0b4463e55a983220752ad3c81909a556968b783f8ab3b156cace55a3a5f212aaad0c1a726a1567e2ad83ad2b3b0564104559b8d2609c41615599835649e2acbd33b195d56069fb83fc860b0f0c1829580a8ff0564a3f556b8786092cab55595802a009c0c3559387ca0ffaa98c57707be0b8c1a795830daa0644a985591a4fe4d42ac7c3bb22bd563621984a6a757))) (q (ReplayFast.packedGroup 6 0x1d148aa91cf0daa4bb42d2562587d25804b12925f23cd572e1c393dc9b6b4a040f686cf1b2e3b1caf9800f0e8a5bcc2b28493092e103c34f8db509c6518c1904db580421b3c0729155239e1b5472892ed1b6a5cba976d7151e1a14545274d97a50207b408987530d9e365c4c1818387864bb418e8321047a060ca9c52ed8786043c0848237049649fc9e795ca9b2f07b436792811d8e57cc08781090b0207fc6cb856523fa124c71084a308564bb49e7838f27b906061e28180a5031d4c94056eb88c24e9a940c70f20e21c3c35186570e220dac1bb81ed0d9e5cfc76383590aca20ac940861109265bccb75840f18ee5d1411c974326495d16b97851f14a15d0ea8d974189760aeab9fc1130ea61c3c8388c76ae7702040eb570185ce5c02314c4330c515c7622d910ca53f07fc94f56c5830e0c8253ec0df06461252244d6c514b907b653e848903da41c41bb83c30e021a7c38694c91b8607cc0fa823700e6059c902932508225c2e933949883db122453e810920e216041bb87010d3e1c346cb81ed1b85122653e90712e3a5cec53e83c3091218e431f86f50e021a7c6e1823704965c2c13c972d0a7e14f49f28d972b115c762c0973b14fa365c838810f021218e437a87010d3e370c12597132e395cee53e870f20e15ce6644851f0a322cda4c1c98f13060b4c44f570ba0e219a400792052e5a01dc93356e5a95e44e20f6c23704964d340f65377875a082a857c23b053d3f46b728c1494fb42bc1bb8753091203943a293770cae1a7cb9d90e70aaa3f4428587032be65bcc53e4fd1a1ce0ddc0fa8177285a4a04b798fd12de32a6c28c8a9ca6ef0ddc35193770c7e1c0416583212be605dcb7856e5adca29ea423d0a31f1a42ac2308846a6ef4e8cb88937709295b9e9d18494a63f0bc48518f8d215639f4230931f108d42beb7386a30cae1d4cb9c8585091203943a28533215e5cacb8d8555075e1cb4b858879228a532c53d84ad182d5b9e3a984890d3e31dc088887724ce5cb4248804d092d42be8518f8d02562a642aa96e68b4b428c7c690af215604ac23085a5095d5cf628f851914bd5cee0898c76ae73044cb9bc75318ed5c2eb6d970b2e2d561e31c863f0e021a7c9ee823d0732561ab9ad735178a0b4c5df573585aa0b445ea57338c4e52aab98cbbd29962e52b97d0a31f1a42bc83c90b12156016c23085d910915cb634f84912e3f17bc21650ada1563e3485690690c6a175cb8f572b8a1a14545be5729904a1caa423d0ab1f1a42b483c90690bae211cb8fc031246929f6b8f856f0b1620cc41a91452292532c53e8a8507561cb2b93cab5158a0b3c574432380a60c8a244c4890c8a11fcaa3850b0ea60394351848d09461604b798a7b15322a742ac948a9be715bc6f9858b07ba0f6441a8e6117a53d767ae81291f415c9664896d9183d5c8e2b78df31e1a0f741ec8c34ae4325f416a898cae3f2a3ca458ae8ae3b0f0c08493cf2a0a0c7c0c3967f0452061c1c980252b115c6e59e851b197d5c66469851b13295c5e527851b15115c5628a8a62addb29d428d8a4cadab15bc6f955df9346250c8a189888913104424487530a6219141bb84850d4641c424681f52de6227454c96ed2d7d12263a98488a8770b94a1d4489891210cc20886450aaa1a8caef9717090a1c4437b87032e2a5c641e192812da95c5611e9714ae33576418e831f2a0a198411b81872cfe174ab8bc6450d4641c424696d581ca5bcc63b8a911532294454e81130a365b52aefc4330822004caef84670e221bdc381959b092652ac29f93e4ae2b0b9ca5555df8c8a527aa1dc39d05ce50ea244c48902e614c41bb81f489130f1403b841101ca1d14a4684890a161d4c38886f70e065c4c00f80ad0212042c0d991db042a0d4cb6f85512bbd5c4e1e293cf063e0c7411b94ae89130f1432286a3090a12242468214ae2315a424855df8ae2530c2c583df07ae20ccaef8b78ae1f0ebca5c570d83225222b85d6db05aa2c5c28f8c28ae13195c35156eb95ae5bac570570781a600a215dc2e50575047608e84b129160f6c64352ed8aca124c9888439085612ec9765705823e048c7c55703a14a113c7c557018d92497a18cceab09da0c64275400f801e003408a4c89953632241698caa9fa342ac7e88603215d5b3e0fa81f302ce06ea9fdc79904153f3e88d9127089e3eda7e3c3c327f53d6e1ac83f889635b3460a411da9865b3a08ccfc7023a04647e741e583ca077c258411982323e2a08ec11d02423d6ab7fc0712dfb011404f47a18f42087a7e3cfeb1f8e049c7b154898ae2522410f56fb808a53da98fc30d263d3f6639082e31fb15be66728ad529222faab7bc56d0b151d9680890b10eca423a0f6c1ed062207ca076c06501d95bd60ec91f2adbb05dc0b3927e86470f0c026805106455b5eb6e96d69fa342ac8478fd11e4a428ab79d6f31f9e04947c556f3825204ac7ad56f1885a1252b77c97d13020b3c4c656ed82ce05dc99256eb879a3d3ab74c07300ea560ab73d48b14f55b9616a8c0c98ef5afc63b507b856a0ac483d56e38fc61632b6bcc27186e0b445424c77990e5b5c63b56bfad8e5afab70c6692a7d5b7e53d8c1505a6303a6d4c0d71b515b3eb678c14adbb5b7461082d314f95b7616782d514fd5b6e2b883d10b1a1e8411056d987b6530ab6bc2d11531) (q (ReplayFast.packedGroup 6 0x1c0c3888a7b063207f4763817d1e3e129c2998411086a5c4a18cc0670ea629ec13686f70e221c0c18c850b00421d142c284a72d021fbc351811108224f9432b86690cbe199485682e322b214ccb128c76a2b319a4208843308ce52acb308492a15b15547f683bb0e5a22043f18e0aa0f70f446fd507980f249da7fac7991b7e02cc1e182a30732398253dc26d0ea6142c03380210a62129c43e82c70aaa044454c8a9314f60f4483d94c29fdb29e4537914314c9370e15a94ca9913343c8a18d22890321f4253432381d2534a18cc70d04db1d4c136831900420c8c34d86870cfe32248aa81f503e605dc0b381111b863fb424096f09fdb0f0c114841100f6497401480cd0545370e73d8e7d1fda01e49da4c8986461a7434380210222370c0888f8d214642ac7f6846123b6551c64443238632008483883c30d3e0c8c3f782290822186431f86f50e024a0270ec547095109b61bb80211c3a04447fa867f0d0e12041b5826d20f13fd61bb8ff4a0f31d947f64ff580423874088868723b6370c7f6cfed27be41e270ec70f20e20c62240c48306471a742534295878608a4ada829486331d4c7fa8319064645540108e1d06320c8c03390ad0cf21a1c7fa84830902121421a96cf0846456438d96ef2b694566b77917ea15b00847fa8319064645540338e1d03e6129c03d84110fde5634b6786a302222274a558e512b153fd6010869d094e186418c832303e601ec7f5c64508711e863d0858c9ec7189c2e94db5a286339252ec5710f2e1e648a28835108f0884091858c8633008418c869d0222370c6da4319908e1b3c19180212d021fbc18c93ff0f820b24b9b48478042211c52e8e1da5da36d67c690a3215611846da4a5d8042129c20887ef0ea60c8c52e838707160b2463b4847908e008403387530e8a10ec3228db52e5612a42b583af0d46044432b97172dda5c54a6c83df10f24514442821f09fe51126e1c51514a136d6b1090a3215621a67fa8634908f008425384110fde0c8c1e2886914ba4bb4b10884694bb1bd438093e52b0d21a6b4083c5042a434c0fe84a708220bc421d8645090a10d42468869215a3c7cb8c96e4908f42ac7c690a308c22a6a3b2c5130a2a2972244d73d09110c8e3a98db50ea60dac010832286230bc442390a321563e3485890b306223aac23086ab0ec90c8ea368c7682235c147b1812b1fd5019e010858102220f0c1918dc300ce1c44381852b1c3a1292033cdc30646019c08885810042161438884a507861a6c11484112b6a0a548ac85329b870c8c293832300ce1a6c088858100421c4438186f70a6212946e1824b049a0f0c1148411086a0a548b483092cfe061c014925d01920a8a14ac3c30452370c18f824d052945660ee9350864700842c084a500420444033832326a2122e03d935a86470f0c34d82290cf21a742c081ff2a8e121421a84812b6a0c8c8ac871b1b8609348b4887b05ce0c7c24582a307265a7492e515987861a6c11495b50df20ddc191842322d24d44a9c967f22b1387643e8e1d240a0c7c1c882e523454bb6289850d19694a069f2925f8ba609f4ac4520585c60facb1e9582a34757241124e1d9c3a01ec9a850af8b6e10e27e3c5270c2319143084e1d82f605bc8ac93509be70edc1044defadc622326cbcdef0b1929fe1688cf494fb0b4c16a8cd4932732cc408cc91059e32023e0c391070e0c72364d425292a477214ac2e722d107b60b981f48307016c43a411180421604ade822b18ed019ead980218e8a0394010869b0d0e19fc33c84a103da0f0c114806703064814364801d052a370c12687c10e460b9c25c925f063e1b542aa817b22fe044497685650a9e39d40958d92852b1b2434d86f92b7610a43e082e724bd060e3a9874503da0084033810f0212127c34e866f0d9e534440881830aaa0a52408c6cf0d360f0c11486f90e221594add8429105652648b493cf24bd019e3a980668da305240c345a5a8d21cdc53f83d51505019e010869b03da0f0c11486790cfe127c343869d00ce1b442d2969f001e481400e80732b6a370c12687c105ce0c7c0c38d9703e64e8cb3e853f0921169603386d10aaa008434e81ed0d360f0c11486790cfe127c343866f0e8a169414a95b51b8629f4126927f2a7245a4b3f86d522fe322440884ad2e06468a408c555153a2a8c28c8df28b4b0f0c114848308fe1bdc381840f06461694a9c967f24fd0a5644f8993095a0a52368c02103da1a6ca9f4295931e4c2c4d34229846e42ba033c1ed0042127c343869d0d360ddc1b587050e224124aa3913b04525a7c00795cd030e019c7e34229878608a41c98223053e019e9d18066845329f40ff82291f8e4e8c24a9739052a4c7a033c0672e72423c85590a321323e34368803308a62042368d0a302563e32364c6d10d921f026dac68718ed365e29884828b4b11fc20784230ba507b601086872e6d0446b919724804307b40889281004219a486382790d9e4de49a18dc301be18e437a82370aca5264ac48e1d24bd00860888669022207b43678d97250200841e186a3240a370c31c863f0dea007403b9267092e2bb414a854527ca562215dc5470945044694081ed0d9e365c6da811102163b1caf980e52de615942498e21092e103c215865f279e58942d2852b09c613540da83210576384a2d2c69f0552) (ReplayFast.packedGroup 6 0x1bd437d8617083e440c86c95cb0876191c0328fbf22461e1c9a990f120ba07147b0832f038a016c352849f20060ac47f9825b00621ef487187d9258659327b0c48d0d3244ac7f09135024e00b498940658876107c37a86fb0c2e440c86c95cb0c8e019422f81d11ec2123434c911f2cf23f7c8978787005a4c4c8774f61883e440c37e86ef0dea185c323911f22621a949a98787093e416ca6390ef06c6400402c87d505623fc2032c6f51f6a1bd43c38f9b26a63e04032841f085a159430b86471eca123434c86691ec259e47e2946324fa0a347cb4f658dea3e6c88193531f020cbc032841f0c2e191c7e186a5093e3d947dd84970562048c12d87bb0f8e0b64142828f26d23e5aae5d5cb088a11347dd55cb9f7e56f6224912aa1ff43fc88c843d225543fe217844521fd442e885912308a243faadac6fb0dea42d484a84512151436686c86f526e64282ac5c989131a0d6c4c250d98dea436422290a8a2630bc412a9130aadb01ac04e531d805a4c729bfc031010d44de02d8086a2071bd437e9088a1ff444421f911e8b5b1b0c2d6937ea1ef0bfc80c50df87e647ca2cdc50d1c15107e31f864319721bd42f7841f2129143e2b0859a883f107c28790d98dea1bec85a441fa1b218fc2f8841f197a3fd4ab6441f8dea1bec37786fd0be2175420f50d98c7e3274321863f21b232e26f7c56f1bde511286cd13722061bd437d86fd0bde436417d910121ee114487f50d98bde17c487190d921be11649b98f96a20718fcac58cb10df617bc37784f10daa440c1ad836119522cec3718175198a2eec2b9915722fa511289bc6f50df61bbc31f8cbd0d82143c89b51038dea1bbc37e9102ab37054427855938a8a165aac5c6f50dfa02926cbc56f1b2d56262b284eaa263419c89882fb21fd561e03791dcab030efcac0518f81b20a8220fd0e3226e440401f9397231e107aab6c5171675437e86f843f21b155260ca83d72911551e2b18216aa7f0de43a995c4aa6f20d4a74c799229236fca5f80b32c7d5366ac792d5043d534677f92d51bf5528616f966ca81f0b8c1b4940ea8973b64360944aa90f0ecc104547780ea475298fc439094d034e1ee96d48043008406980d7263d51ae1b5956ca78f0dac9e352cf8ace4b3a925c6cf24953d060188f409e3f07f478f534b87ae4d2a9f2c3c12b254ab60b494e885030a049564e9f878a3a7a357c03b0d5d4cfe1d994a0a08f042cb0142ed85da59fa346c68d208d48161cf802b0cae0e3415147b780d21eda6e2d6011b89412e039904aa15b180c99f499380f651aa069c0d3284a0082188c3111ade146c5bd43118a3e14645be40d380424ed4069426d87b2343a08ec3ad04d9034e01080d30ea604ec08e83590e8a04e408283110e1e48144c993e50a1642b42468484a15b195c7a790aca40b04740108753027204143a2870f01ca04ec05986a30cde4812188c0210272041408e870506d61be4388870f28de5cbc34d8310a7f70edc9fd87a2a8cf1504248411d80420474a12c0d902754ed608181389d373a6c4ea96d912f53a6e8f483df07ba2542250c3cf1d35047608e86870d3a19bc06980210e8a1d4c09d813901660394081849f094248147638555276a142c2418fe2a40b48144c993e50e6e222444687990f4e36fcb9853e587a60f7464351e98ade47a42c550ad9956147c59945a587a60f3c1e68d18823b1d4c010813901fe041408180e50276169485680d325da1a7c246848527ca15547f1811ca7cb38bc8e752ed8d463fae31c8fea9fc73f8c28f851b19693f8e59b851916691696010813b094e041408180e524ce1d4c856954727ca123425185451fc64bb42d253e5a15a1d14aa380210276129c07c80ff020a040c93386a30c7e1bd438091d52b36094c3e08321239a5264b96816f2bbe00a29efc41104725cca9e7cfa908a63ef2985c31d26ea0c6a8d1c3b90e5542b63a98021215a468a2d2c55502390a561db820a81a70ddc069869b0042468c07f80f90b4a0a542079370852b0f0c11494670529169601085a501a61a748d1849f0906128408180e50d0e1d143a9930b0aaa4bb49dad2052e4a162c419948709614c7e09d8020a61705ec36794771fe94a06ad78590a40b15bc2b88c1e982b57e410545a5a346034c250849f00421a1c3a28753020615b4072850b027602cc06b85550b165c944198835228a521c3cc973126ee3052069c0210b4a034a8aac3a70e593fb66268e5918bd378ea7e858a8b4b03648388669092a0a8432296bb2745034e1bb802122aa1a7c38686450c7218fc37a870101a6040c08280ff23ba3fb4322870d06ee21dc6f192670b4a5cb2069d6810fde04d42488ddb01a610b28aac3770ea6008435191a301ca040c08290ad027645542468555090a4bb408e50ad820a040c07285552159468e09c8020a2b3144c2868a28a15b142c08e4ff586ee55227f6c2e32b9647326f1c01102ee54da2d2cde3094509b6ad2820a82fb15542c5402182fa1a6c34380210ea654fc63b406789c656ea010c74502fa1a6c343866f04da142c03380210ea6044418c87110dee15542c58833106a22142d28fed14f251a45324fed85c61e646df8e6101660e1c24b849506a2473476291c68b4b0c642c58833110a20d47f685a51fea5c9a53dc0e92db10c662b78571151d05f613680210b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x36c2349c24f0d261ff46ce90c91b6d1ff6033824f00ba1ff49ab812b010e00b46f495191e8d37a68648de88ffb019c76b8edb2a324c146e746938c56019c77790d9049e1874349805d0ffa3b5ca8c812b1b824eb23feceef00ba436430e80671be20174127812b0ffa44da6f8c62b1dde17f4127802f1b82546485d8e3910ea095c77947fd849e1ff26e0ceef0bfa093c0168dc104ae060a349ceef21b21874962824f1b3a36ec03488751b3e0c4c6dc87611e31019e77790d90c0217f41278547046e195c0338df10d2636c42eb8f171b4e128c310926f1b393c5e1d083971ec6187c6ce86a31b6e0b1478b46939dde3aac32b83a1071e0a8cada95211dde43649628053081e151c1ce854b046e1294349806b025e02b408a809b1c265b749a6814eab6b3bbc755865707420e3c15182bb2a433bbc755846b01b25bfa6f8ceef21b2518c89a4dd38c3a0aea033c6572a42019a0c1cde51b9e37c40c18dd2aa433bbc86c952128c6187c35155219dde436489a8eef0bfa103c391823722d21a8a033c06700fe3bbc86c95211c0e44d424195b4aa435484adac24f1971551612b930caa4318ac033807f1dde43642198482aa17095c277406782563bbc0338eab0cae0e841c782a301b22a82033ceef00ce17f42078723046e45a2033ceef00ce119c15d40678cae3bbc86c8eab049e150424b80d900ce518c30f86a32a15019e03382baaa1704ac57740679dde436431086152746195c033824f1d02398c70f85d7005e481e304812b240d52c6159922ca783151c913539983d2028299ac06d266920c61598830a71f0aa415991db1b39496e42691992a4148b6092805b271e44da90cc063265144d630a82baa247493415d4f47a1923d4a784c64526c1394e02e802f039602223f9c7f3032536b665a86c1192d1fd61a7921884af013c9cc424f8fea3c24962843b2746093c12b8e53259636b2784c24f04ae39cc6ca84431cd93bbe2a084932a3212426d6cdad1b4e3c6c22f8f1c9b5b3bbc6d584451b593bbe224844d1e5d394e1c78541073a152c367950b09dd1fd63fa8e809bb7448c6d384411b451fd612b824f09c348b46d5844f1e35093e127806b0a8e095c252424f808a095c21d80a1049e103c2de825508760e3c1ce87f521e2394c3838f211e1210f4799424f88760114050838f073a093c6ed8eef2589093e21d8045013e138400f80a104ae0e3c1ce82370fea4c0c0f48e3501a24f041274e358a82124a270c04508760e742a58237005213846edc43b008a028412b85410a961fd49628ddb27451fd63fa8e351e3a10f47974e3588a210fc78d47f59dfa3c042228f0489c34aac981814e84af38d4736843b1c6a1fd427094c7008a01c405096ff28c61044217872507420e8c1c78547072e15041ce854b046e3aac2fe92c521b2487c7b1887b0c3e05eca0591851dde13bc201825708ba3d1c7688f178566323a777d2b11ca51fd671a94630fea3c24703d463046e17f47b18ed5226a3aaa3face3508c2118c3fa82371e0217f47b18ecd21b21804317805b1096453c2178e068feb38d421d8eef1e0a1fd43818f169ddf4b149d186cf24b5138671a9463087636c46d192c5274613842ec86cf1b71138611b8e351b4617f42a384110a821c941d1887b1b76518c6d88dab08764e8c26090d90c024b14178845d1b5a13846dc86ab0d8621aca584e3588221c9439182371c6a174c21b8e35298e114c22b845b08763bbc6d553699b6e36741d08397058a4da2777c23708220e841ce854b008a5bfc1298f2f25564c0c0a7802901a250ca729d30303d20c7a71ad4c708a6116c20a843b0bf636ac87f8f3b008a01c405092ab260607a47298e3510fa3bb47778ecca98f3a04a31c2370be244c29b4c2b319094c5e9ab808a9ec71c9439184111ec50d2e39187210c4a0d2c37553139b5611746d6530790064ca296cc62f277a496a961c5db08b64b62703d32125723ce478d849f1c0d496e2ec8f3aa40f18c498b9136a26b0a1486c805b0c3e3d44799812b24f944c639287230822597a897c41110f53706016802f1b81215642a925aa25700b40938086840f1c9439086970552081a7a3cf1d1e0a3d1c30f90d8a247113c22d8efca217175c31750ffa1fe3c142298f2ea2073bc42258ee8a1ff115c22e8f009cfb39f422e8e7684af0e841cb82c5073a0d3c79f8ecd1dda3ce419882b31a2e41c48e78256a1e343c422384531df943c678d84411e0143be877844108963c12877cf1d08ae3bf286cc7250e4608dc20785fd0ba541762ef84c7082d1fd62ed85d91e2112ce2f087f5096509860348260a0b70a3c90b500380c20ac4130500180de5bf27f8c75306ea58a27f0c5db08824a1a7efc6150d3a191a130c60904c13f1602193069f870564af4959c9f7f158494a4fad8cd21a927cdc7212a89185e20f86170c8d3e5e3cc91490fc63e060c7915686e70fcc1b94f6582b2563c8c9859a8fab0f9cb2d44f580da010c27a47ad8f5a4e5a2d6c32f06c61f542d6914f061d16b63eb87d510d6453c2d647bda40e4b3237ac6f50df60194ada8047001a185c3de4f61851e31ca3dec43b08721ef47b095bd22453d86226845f223d1ef67df8fbb088a3ed212dd0ff2215019637d86f521b2019412d8fad1f7e11447dd425b84b6117c22c911084b7446422a912a80cb) (q (ReplayFast.packedGroup 6 0x16542a749e788223d4c8078342887f133420890a11cee10fc73a90b4899b279c208840f1cda42548458e6b088a465c84744b38966103c7f8908c896712cc7f8900f099a403622090a4899b12cc21d84111fe2403c84d90a108b63e2422b90990822007400a8703213a0284981852b201a13344cc500f8822425c4f3843b002a110c21f900f216a3e5437a90c32556140c81e500f93ce10fc38690a29fe312cc208840f1cee3d1c3868f53211611148474f5388a210f484c4f478822103c7a3908b088e42427a3c43d08a6426a73bc411081e425421e90a09c0f381c208840f1ced3bd622d95849cef39dc7d284451f4d39de228843f1f5d381e22c8e069c9f4364ac74e49846608d43c64a37877a3fc247bc8c705a62892259cef509663d4c89a8e491e8e28dcb3b8e4f117e39dc51b82050822009c00a840f08fa026447b818702b2409273bce49226a3d1c2598ef5040a39dc80785312b2939de51b81590a6223da73ace751cee465c8544e499dea149c72450cf881e433a8b8c3bd05c60d9c73051358966157489a840f2a6d3d4e25989e7881e4232259cef5077615744f384b31ea6142c29685310a4e23dc51b84b722e1465e2ca859322d5448e2088581224545c6ace8159226f1e6c40d84d0a247040c2524f5393ce142c2ae91231d9320d4b7b44b39dea279c2ae840f09663d1c76495370a165bda764ca370aca3b22259cef513ce142c1dd855d040a16f40138015081e1304b3b8f53106a44dc29896f7030e22fc47b81172b3a05643cf8883297e195c9b884b3007e094c80451378a5a279e208840f08f619144f34a4787a60fe24f3d1371e8e172c2e285bd0b9e291a45fc8bf2726279a89bc40f0ada54dc207841108f615742c586451c9228f62868a3c9deb3bd47a38a2b224620d4724859b145144d62b6858ca247103ca7450d9a30652fa831c68309453d4e3cc91492b1e13348ab4f478ac23b2278bc6b702a24fe277ac50b1ddd3bce390857b22d53bbe77784111d92158451585710ade259c51993310d0628ba777c55d081e3b242b08a2b2a6e162a764c40f2932124c32b8ec381663ad6a8b94be9c9f131c26493f89c93103c209856509d656ec24986b70cae02cc3974e27881e104c8ac85150aca13acadd91a511de124c35b865702ea02cc397892a9c0f1044207845f089a4412701c041270916ae0fd85ab0cb916c632e85b10d8537f60ad8157176d37c664c8baf02b22cba6f4c06f25e9374e02b812108c2021a6ddc0591b75370602e8031247d36ee01881c501111fde266819305fa1fda43dc3c127e11a4e1e08ea286871a4c85590a3088e42620efc1df03d2465c1a18875213242cc281903490eb21d481884ff213d21d627d884f89fa40ea3fec52b09e11c9e06c8eaa8d271a4c852844b212d1a4e22e8445213518762af8598883b17747964313807e1072127c05300ce3ad49db406780ce39da0c1d2c50d9e4e8a033ceef258a3aac029838f073a060c033824f08ea4ac4271831f03d20284051806b01b204da127ceef21b2093c3118dd2849f093c03383130c563bbc8e792c4898b0eec8b894be849f019c0c18eef0bfa15042a584032a15019e0c18eef0bfa103c3928723243e448c77785fd0306487c15d8eef0bfa060c910921f0626019c86c92c51d56093c390861d098a3c747a28ed11e9619a40348875198a1b6c778836b1951131677785fd0306487c91090d90c3a0c4c3158693098a1ff49d982570e351a4e77785fd081e1c8c11b91691979131677785fd0306487c0338eab072e0e7426284cb0d26100c1a787270cd23c8c27d90ba8e4f1c846548cc51cb245f439347fd9c6213ec71e46939e5213ec7ac431383063bbc18984771d010c4e0c194c71dde4b1402993a30d26151c3fe817b06251ff61c7839d0d9e0c7a349ceef2746060ca6385fd00a6151c2a5840304ae4c340f48313a44e02820c1c0671dde17f4349818304ae1ff41898e071dde4364300824f1e463c8471895190c2a186c0178dd91e4e52c476443138ffa3bbc2fe818304ae4b14189869300ce43643008eab050a103c12787250e4621ec7918f291c6254642ec802f1bb204ac903862f1d92213c429924d0f8e1ddc79382d92982020c1548e031c9e0d04a37487b846e3bbc2fe8f631cc63bbc86c92c50ffa08dc2fe8f630256151c20785410e4a0e8c43d81830626019c300824f00b637c4043877710a64b623feceef0d26019c755828521b2093c6d98da72a32518c30f8d8f1b6236dc094938f2475060e3498eef21b217f420787250746151c1cb8541073a08dc0c18da71b3e3d8c43d861f1b3a0d3c16dcdbb06624da20c1c6931dde43640c186271ce5060e09586931dde3aac14290d90306381c7908ec90c2a016c93e8f26830704ac34980671dde4364300824f0ffa54640c18dd91dd23b24016922d00b621d41598f2b0c3a3c9a0c1c62b02563bbc86c86011d560a142fe8053081e093c39283a30a8e0e5c2a0839d046e21ec30f834f0306370416d8ef529623b0a16dc40f1bd23b6c31a923b109e214c15a87c70eee37f416d93c929ca06f40e596cb1c92412c7134de980b621d493e8f568ffb3bbc755828521b23c8c76b861f00b649f47a94693885e1c94777840f0e4617f48918eef21b21a4c3fe812b00ba3bbc86c8601049e418a3fec42f226a) (ReplayFast.packedGroup 6 0x6cc37183ed22321c8420889e1228a20cc51480651caa155416584a51dde3cc628a88ee9ddf1044207847d025e433a72ace55282e162a514c50b0e22162c1a88551073645aa4f0c5710b1e087c1ed89ca93a3278476c8a2892373d1c208840f211a403484b44cd89321c844e8891b099a12cc2bf95e51199246e013801d06d606cc70844cd893244642088027003a103c0d8891b0afe13343868f311dde40c48178441206d3cc6208840f08fe12940978fc9206240bc81b8f31206513362bf90c10e42104420780651dde11f4252829b099a45aa777c9fd145e259a4e8c499218227441b588ff1236007424c8027036240f2517c51513f71554aa449d1803a126401381b31c22430447f891b004e00740d9903c923706640cb895c91c747ec6fd83d113f5142600e8499004e1d240d9947b0a1223444ae8199207914263a491a128f61264471850907ae43aa471c8e3034240f2284c5710afe1f5436a8dfb0f4a45143b588330a2a065c28485370b15126624c8548918b103c48d90948b130f9c8834499a182231424c96b50b12126429885c50b7a27443238f4693a3142c777892a938f12cc48a45898a56445c28584110afe128c252869501ca15b42c48833228a4434942822107b60f444e3965d13952316298852b21821c842bf88c5145e579488b856d0a1627442c451178aae154c49949d18e4215fcaf28833228a445c94289d1112f12cc44b51198afe104400e80232446128a88bc7212bca4436259890893a320cc8a2857f13a24b244ae965d05a625824e8c9d10dee1b8c8d089c693a3430498a89d0945f14c488690c1118a15fc1f9968d21f628ba462c8c5095a28ba87dc411081e43eca408441222b113c7d3510d8e1a1bec6f351078e92515287dc411081e441477a911ca1bf103c34c9710868f0d1c86f50eda3ea0fe2875c3db138d43461ed94d09f8706647e150c18822418e2bf9062a163019c96d50ab87d606a49c850a58d9e14ac92a481dac662074269509da89e549a848c6c1202507b629581ec8933172c2de840f0ad2035c24c8ecb0cd9423e207856901ae124a0c0c0d70301416e0ca9004a04b15a406b82169ceb0ef473a4fa98ad251c2708c2e307da38427a9c5310a913c0e04c81f49de745bc1044e7585c60d9c18f4a17875e555a507c2e306ce0f841a649e787ca516a48dc4112142403c22090b8904b0f748f4454980ca16f42e7840f082607b44f382f1104a283c2a484b3124e4b3c50b86d30d8243022a4c1ed1c0e20940328a0f0f42104420784b3124e07f42a484130eae243e3909282904b381c4cf882507ce1d24a2a88be904b246c41284b30822103c487499989662502412c5bd002a279c178891b04aa0de42e7840f08264b3c3698a3d104a1434521482593ce246c209840f259e15bc4cc891b13ce104c20792cf0aaa0ed4412872a93331b044cc4a3da162420c17d9068945713fc73f491b93ce0bc470380650b7a173c515891b1d7228a436986c122b242c248dc0651235279e03289e7123601944f390e713c1279e784843f1e1217b62e585bd081e279cb8841ed83da261c2f68a3d117d17b67038065081e104c51584b3125617b42aa8e751452389641a91491db128f651e8555081e104c96789990ada3b64412c825059528f6703899e85970b2c2c5490f88f6191449e41ed83da22fe259890e85974564208840f0a9228f20f6c377082638940f68ef30d6e005416585bd29f6094a0f6c2f11c0e019451581ed117d3bce2aa955311021f8c4cc856d0a1a162a73ad1592ded23de1fa84b3121e0b8c2e285bd003a00540fe83c502e657f418d806725b6458c73888f713a939c61f6946a83db02640f64e6b8ade51123d0c5690f41381e2b0920c93cf44ec336491b896624aa433c6d30e3d1ef64bd80e913a91e8625989268f130f8c91545ed82ea5a92034c015003a027a032c0650bda11144f3900f00d103c6433878901e117b620789e70822422a12dc5e320b501a6208840f00d2442422e910480d3112c222910e80cb246c21d8015003a1e8404f811704b6381c2de85c500d210f40338411081e01942f692db21d9019621d8015003a1e8404f81170142096c70385bd04aa0ddc034843d21f6005400e843b0f42027c08b85bd1c0e096c12a80a1037a01a421e82f10f7a0cc4032912880d316f400a82530b8a0a14033801d081e3c0c96d90eb00d249f488b8fdf2231381e207908f12361104855491b8822426212dc411213210ec2e285bd0822103c703891b0c8e1a7c12d491b881e246a703ce07087a428a703c015003a10ec3d0809f081e434488a828f26e225fa48dc91b221a1104893491b888e10f488947a19c0e104420787a11f523ec421e8fb68f43104420787a10892115488347a18822103c886844322350ff61f083fd077a3b6448d45958ae20f5c3d045498c8a11ea266c569087f12cc49e42bf87de452a103c561096610fc26685490b2a081c296920c840f10fc4958563040e104473991972419081e21f8ef30b96171420884130af2153c15d84a50d2e0afc1038e628b2b10fc26684131d32167c296892b0ac6150a2a4c43f0966510c2b1928d1255150e2bc854e899b07f449585490a86545221fc411081e13342ca843f0bda39c421e8e748b2b10447398441087a403c740443f887e133420989e70b26))) (q (ReplayFast.packedGroup 6 0x7b40118065211e4432032c01d040e267c2598065106607b41e99145059725742a4406986e25912032c01500ca14ac103899f03da25742aa82ca804701a41038023118901a6032850b040e267c00e81ed07fa104403484ad1136155425380e5291501a621d83fd0822103c93380690bda12422a8c64f0cea1f7442f454991fe0882259c0151ea612cc8478998896700540f6897b146601942858207133e00741e8852b1486154ca4481a114160dc44ba8835229223dc2a841ed896600740f68014899b0b843ed44b38456448c259801d112e0b4c4e344b3802a15242858015040e267c2aa96f7106620d444291490a62231c00a8207133e13344e88a3322b6396429e915313f910fe13c891a803b008c4c74015935a12cc2858065087e104400e8015081e171479844b38046227c3d08023113e13342aa897510664514259892703fa23a472a92ee913f227c26689a6917f1b546f5489f887e227c45f82d512fd22fe21f8023117e07f41e38a25130620fc3f6883522920f4c46b8555075e1cb450b83f90cae262c1b089d522c6261a512c5551c5525d61fe841112e926d62ab8e2b23ea22924bac58b0ad6128a443c887106925861d4897491d3008c4748a250b7a25824bac36107f124f61b593e092370fbc9f348e3a9160ad48f448c58eae231221fc43f00ca231e462870d123510fe4d6843f2246008c2668a2512c20f7c47483fd0822129c2aa80e50a2a530a21fd123087e259c47180e51e621554a45443f8aaa423c20883fd094e0394886948b118e10fa165c58b0a160b2a499c6450d45231673b88c4914b0eb452340238046229421f4023a276008a2e5c3e10b9524461b391cc91ff0394471c3fd0822129a452d4151149233606a829c914b1d4c0528023077e1d4ca0090c106ea0d6446b89a7131652844c345cf876e56722e5c367272116f61ef8dfa891f1d4c322871c88271c34861426fa37646e2013c105058d008e208840f091e008c01380990a6211f2013c8a507fa103c20880272c3a41aa013c48f004616f42e7840f082615a4967915b1265008e2e585bd081e09bc471826f0046123c20784b3122215a4013849284df008ca2984b31221008e1fe8411081e008c83540278822007420786452aee11fa011c48f08760ff42088027003a00542078023094e23fc08b812f020a23347c5908d212e00cc96b826f20ed23fe1fe841124ce103c2488657094e4cc42478207133e007400a802301c604541e083e311fe28a42858555077253f4b7b492b8c8a1a9a466c41107fa129c0729331081e02cc103899f28a604bc23f88cd0c8a25d449e8f0f0aae4fea466cff11199123e24788ff8b9616f420788ff07fa104493348a58b9616f420788e2891f0ff4208970b1e8e229432b8207133e15544da88810fc624ac01580650a163954247916b0ad6162a7a3c3fd0822103c83549b58e5a52fc1dc8910914b3954af2856b081e5c4432b908f125601942858207133e2294256900f1235229645283b90aaa378a2f6c411081e43ec34f85ec9257081c4cf90c1081e26d4519856f0aaa0ee4259892b2e22195c39688810fc6389e2aa858b0a16389a784c3c11fcd3bbe3a986a49d3715bca484e5587fa104415d4a29a6c21a7c20049f58c061ef24f6c067051e419a4eac3a113d9272e22384611f4926c63a8859c87fb0ff44d6c207133d25462ac84b702b6512a4a0c52f1c0d24ce369953e92431d4c43d436d86da45ea2f6d111223e110c7dd455193ea3b6452144418daa5a4a1fec5510bda104420783fd21be15a4b8884930d36444488f912d0882181c3de951920cd0ff625985ed218226642b785510cde103c2aa91eb0b1a0df41e983d9106a249c49091490e5a195cadd89330ea60dbc1fe4909851e14923dec5db007e43822a8c40f0f7a1244b888551096617b486089410cde104489191c71212245607293fc857f040415f45518bda43044cc85510bda19bc44b84ad096624ac78486870a16209448a494b877e507a463c50b1e111ef64d88ff10bda1a643348657218219bc208840f1396423c4a588c70aaa12b4519847b0d0e142c3de8e9a9297254444687a7111245242f685550e5a0ee44a588a526b21a1c4d649518ade17b433794690e6e0f7434389509397250448889090aaa0ee44e0d6ab28d126c62f686570cd23fc4514869b1fca27042aa89b10e5927062f686570cd23fc4514869b1fca430443c88851396270451282cf2a5627524e5c5ed0cde15bc39b83d307ba1a1c4e549b1875e0ee44d84a298bda43043378941122215bc2aa83b90d0e1cb448a887907ba508a510c0b3026d28163a3859c91ff19b424848e391fe238a4f6c067053d1106208840f2222447c220912c93c30edc148820a92bb15bc2b8897a92af019c1d0838f053d17b62f6843e91ff19b4b8848e38b9616f4207961d0cda1252468c3c107f5133626687210b065794860843e8b8b026c23e45098202477a266c4992182142426685c50afe23442b888ff144228144f688e306be0ea4b4748d18e4223444ae895712c20d741d4962f0fce1e6499f95e5121117162e2947c91df41ec8a394b88b8b43044ba92e30932009c00e81b30dc617144f088ef0e2247741a948ef80ca28a40cb88ee9453009c00e801500464d84387826f06a527862b8850925c615fc24c8027003a) (q (ReplayFast.packedGroup 6 0x1fa23e2c0671b2a398c72f81d1107a1fd42ee8e731d264d4c3e2432f868639f41cb8007071e0fec1ce8cab112e13d41a68ca31c82398c1978e66912f0ebc0038e9900ce0e3c1cb8541073a0c6c89c8c97176a0b5c2ae86b70dda554c1a78883194621ce3f6886986b658ba3f4c6ed1e951f1673180ed1c8116a62d4895c8f873bc417d8f488b5316a473347bd9e520bec774464780ce0e741c785e3863a3bc444b8f4889d7074443943439d023a641a1870d1d32001c2f1870100ce0e841c786470bde17ac14f854b0a8213ac03387c30f7a1f147568ebb1d4a11646d647bd8a9615042758ef70f7a36b23e2c7c5051e3d147858f5508b24ada3e2cc7918e60bec78884591e911f0e0338d9f1b321fa46c68db88c8f019c1d0838f072e3f7c3e185c72c02191c34f8753053e5bba3e1d1311fbe0aea3decef11dce11646cf45e380ce0e3c1ce870106390d0e7408e99000e0e5c1c783fb0a8e150439085e3068616643ab45e38e1a3a622d5c35f2b5516a617d8e8c8687151c9b9869d09450b5e03382d71d423aec17e8e2285af48a417d82ff1c5108be2f5822e84bb59dc630422f8d3e19b20f4c0671d7a0be471e41e59df648f489541df80b64dfa060c0670bba176475d4061a62611842318f2e800f231474c87250a82152c0f28525045e011c03086570bea1234a16866d0d36077c003806f1bd202840f4870509dd001e2a385410a96001c6f28ddd08ba259a003c0670686001c83385a91d61001e01b828d01823ccc76a8129056649f416c80071d821f12060c3591cc64ebc3d787c70efe1eac8a78603051a00dc15992b904ba0b5c00383cd098a03021a1c0671ea23adc76d85dd275e1824a5941df918a0794030848d1d321c9429285f50cda1a6c0ef42618aba04720efc95d1d123a049d38dc680c3079411780470bc6098403081df014109860238547072e5a846fa809c80c30d0c46281e512ba14941d083970e42018415482c5058619bc072849f0f7a0a3c7a68f231dae17741304061918a0794117895d0bc60d0c02385250b563874030866f0bba1f0c1478e0f20063b5a3e1c5dd0e4233ec6149469111a1e9ca6590031cc51ef667d93fd1851178e4ba822e868708bc2a39213118a079411785e3008e02840f483428bc7011c43e87bd26b63872030cf331e9a178c1478ed51c1a0ac4030812305b21f143e191bf0f024b7490b47bd87420e5c24f82c50b5757542a38397025e23a22d4c45d118d08be0f288c51d32019c2d486f90f7a08bc8338eb11b323aa409585aa845f21a42708635109a212c8df921d045e000401893291b4d235e30393c490d33ccc7a68db11e4204ac2f184491b811ef629287250bea19b434d82ba8df3149403387250df217d4246866d0d361ef48338d991d52372c9828eb68f7b0a346f28ddd1b1e37346ec46f980ce1be43f4812b0f7a3acc7a693a91e451ef63f4812b00ce0a3c7588ea90b57017483245a983ca231474c80670b5216ac3f487bd1d620a3c7a647e980ce36641478db28f7b3a6446281e50b5216ac37c812b08c221a437cc9ed1e6916ae03385ab0f7a419c6d585dd006208bc8df884d0c5e181437c47bd8b5616a42928d9508c204ac67c8aad25a21a8a2d5c5a900ce3ac47998f4d1b62178c0958031242e1eac3d7914f10b61f1c16c82a925e23d4424f8e0d0b56476c76a45a98a4a019c39287230bea1234336869b27be16a43de90671b56377479c8ecd024a0acc2f647bd87420e5c16287bd00ce367474e8edb2dd6373a3dec0670c121ef43f48d991d6e372c23082b3005a48b23f4c5dd051a23fc6c747bd98f231c423082b31b6d16a60338eb11e6636c46f28f511daa04ac14685a88a4b019c1d0838f053a12344ea41e5918a3a04a338e9900ce249c8338f0103ca3ce430188d70f790796780806720ce1c9434d81e51b56116c29282852c0a3cec7719199109a3c6437cc6f91e7d149622d80670a4a419a0f2ce35072e1fa40f285bf2946462424f828521e214920f2c97507420e5c3f481e524ea21f416141e5802a01041ce854b025e02b40f2809c8fd31c8447b87e892eb01c49e049678e22377a493d4671cda249c4aec0671cbd249e74c84531972114c34d89f51d1123fe2308031240d23de02087250a8e0e5c39086970c3e129406c806b11d30274b50926a91af1c4487f48c78e223ab22f0c5e1007e0a3ca5a48c58e1e3a6244fc03f233246fc18986c10491226e08d85ec912f0bec64b47f5872e0e7436a87f489cf00542b185790212139c1cb838f23e620a48a6913889cf00542b181fd0af2153c27380dd24fe217e0a4916d070e44e2273c56303fa125c24984e721b51f761e883ad0aae297410547a186c223ba379c01507d209e4171916322c2080c902962300525ba4b29464f87320e2c18d45ed851a4f422e2c015018e5c1a2a4c015019e4aba259d02d1f0a06fc8054499802a3f1401480c381860612208cdfd1be1103e20785110a2a32ea207cb370a1a2ce20f6d72b03d90ff600a85f729bd0b2e00a86f30485000e97980032461081e008929c83db35d42888b7e803b166c5b44015840e267c00a8499003901961b4937c80470d64b22401d87fa00744198023040e267c0f6895d1c4d007600e8207133e12cc8a2806507a607b416543fd9ea60052032c02303da00547a989668047) (ReplayFast.packedGroup 6 0x15ec5024ddd87be376e6fd8571228a20cc2aa8dd98a2a162a6e7c5811b97452cabf86049b8f15b44ea4dc58a1a15b441a89d49307007c00c89829b8314547054db98aae38aa6dbc56f1b67154c3b4c7691db10ff613c82c322e60ff414e410b84f2032408580b081e303c433a4db1875a3bcc4524dada28a163a6d5c4211ac9369e1e98da387521574b3a4d9f87a257ac10f4d9d8f324524ac791650e5536661e996d4903b156c0b0881c9b2b065c7024d8f8d1e1a241a14cb588aa079214cc34126550a5e14b8299074932ae2bf91f69947025c049802898f300cc22a805b299d31c6056804900292ed68a58387042917062e0836b05c6170c2db854a94bb0c84755961694871b8c7254a3384f246141c3829e9453015c7004a0ba64249249ec49fd8ca2187c1a149f5a14e3fbc0908f9293db14b4322871493ab154c2c549d1ab1e37fc6df49a78aba04744d384c4938f1c841f9916c935b109406e849289cf49840fe85790ac214b4297800709ce153c93d84a526a205341f595c8934f02cc32b8ee4933f12dc2b68506933315842ce498f834a06ac2e2498b8afe1a24254498788924f5200ac01522991a4e00a869293070054b89497f802a497a4bdc0152db925d600a94ae92cf0054b13495d802a57c2493c0152b41244e00a934c91ff0054b4248f7802a5a2a474c0152b21231e00a95ec918b0054afb48a9802a57d2345c0150d15227e00a9394912f0054a7a4871802a45a23a0c0150e81215600a95748feb0054aa147e9802a54e23e1c01526491ef600a927e821b005408646f9802a3e6a373c0152771191e00a8fda8c670054454462f802a5472312c0150dcd181600a8ea28bff00546e245e3802a244a2f0c0151ca1174e00a94de8b530054a24454b802a479a2a3c0151fed150600a917e8a4b00548d444fb802a52aa270c0152355034600a80d0873b0054825434b802a49721a1c0150ba500a600a80288663182402d85dd00620cc4996834301120d7491a93c28687177493943318c121774999431380e211ac21c42db824248c2123c36b2399088e02792e4818301e41118349236501860959316800f018474c86f70626091c003834301820184033838f072e0e741a78e6305b601ac981831b1c3e397c73394d51d250b6e304806709c2127c16d84611dda419c79f85dd10a90b6e1ce8397069e0b6c6cf4313800e03040308e9907420e5c1ce86f70e060d3c1618e631cce019c1ce838f063a0c4c64282b11bed0c4e03383311d7a3d6470b82fb0562320a123c0070182018474c8e631cce1fd437b8e9283d315542b78de2818300540308e990e06001c1a1887d0e4a1c8c1c783970e420fec0f483130eae0304123924c8627019c1ce838f000e018474c8703063a142c1a1852f0a46138459a8cb512a2325a16bc4b701871564a2540c186863a6403086f70186001c1c787030182019c1ce831d0c5e21348cc82d71bb6325c7468e6d0d824b0c44f8d9885af3a641a1862b000e0e3c033839d00c21c0c18e831305ae138c028942d0d450c4e1a184e1192d07a61cb8007073a018474c8547062607a2197c04109250c4e37b8621209255948a583510577078410392aa848f18ac03383a1071e1a6c14f85ff09c21be463c41e990fa0aea061c6050c063d5a030c0070626018411c80c31ec617e4033839d071e0c741978c9704723d8c2fc85a88187149403080670a8e15042a580c326da019c27d84fd1d7a0d2c72240c3800e0c4c1978067071e0e7406193750636325c00a800700c21c8c39282390626030c2fc85d326ea189429281e909f63ba417c8e3083d307a477c40c3802a0d0c0038061062608e431587250e46030c2fa85d30c4a1c6a061c00706860184292862b01863c8c38d84fd0696395a061c067073a0e3c003831d06861774030852506260cbc2f087bd05ae4a1c028884d10a646fc3bb824709fa399c00a823905f63d046f68e5b1b7201e40a281d90052030c04e45e180ce0e741c78007063a0cbc64b452586260cbc1a1800700ce0e3c1ce8ead1de217742928f1d250e21348df920b1c6e4dd42f1452580ce3ab40038313065e018411c838f073a3d8c2fc85e286270cbc1a183131e0a538c03386331d590c4e1978343000e3a642f0895d0bba0c4c7738efd250e213442991bf0eee482c27e8f411c5a393427a8da28627399c2ee92b70626191c4388f290c661492323c5dd1b4e4a1c4268633a3323b8a189c3131ce5149642686330dda3caa189d355256e17743918f37250e0bc44269199062613f426086471c761bb436985f30a49191e720814503b2010c41745e190fa0182292ce391c7a18142f0432f868643fc003834300c20cbc35b8067073a0e3c18e82390c8e3ab43e187e91ec617d47a285251ec11fa678e84471e5d191e225845d10fa3c6a197c239065e3bc48818ef708ae3d8c2fc8ee6865f08e4197844b08ba115c32387e91e76225c7b18f1a912f17e42f98f0a8c8f117422582390c8e0054392872321de3ca479385f924991fa6197844b00ce180c3f490ef1e523aa49ba8e312216470c90547e9865e117411c86479ec63cec2fc90fe865f3d2487f801500ce3ab42ee82390e4a1c8c2fc93750ba638dc30094b3241501861a1832f00c2191a3e2d17d1cfd191e1a1800700ce0cbc74c8e670f8a3ab476886470fea)))) (q (q (ReplayFast.packedGroup 6 0xd1c41f8dc111f50d1e3cf88e4862f144c7054025921600944c24219847208f41b88dd6830f1e6441a8dc0804b59dc4ca401b8786237a009c01b07ea0d1c28787470af614bc00996b3062d004e0098025046e14bc291818704310c5e70e8013004a08f411b85230e16544210cc6ff0de20c820d8c4b71039006e4d183f5068e16641ac801b1c3a0f0c48588d312fa0b54167889d13024fa41af8943116e262200dc52f00364a2c525401b921616641ac801b07a60fd41a38239047a08dc46f838703621adc19081512b1e1e5c4428219069e510472c8a0284331b542b9873483630fd41a388df0786455c440876d1b7e51042e685bf046e19b446481b127d2385c4a3401b87a614bc1ac83f5068e171c00d80250ba2086445b86eb037607bc1ac88df02a20c5cac787190f2e1d447218a0291bf08f411b831d1e2e0c6a45bc57707a615741d68239047a54c445b83870daa55ba45bc239047a08dc4ac4599921616641fa834706ee0eb411b88ef1c72237c4bb8575116e25c40c88dfa916f0fd41a38377116d25c611b83f5068e0ddc1d682392b061f0435b897092b30d4c1a78191070e087c18d87a302a258aa477c3f5068e0ddca0188b787ea0d1c11b88df140e0f344d3459987ea0d1c2e38239003600942e8823d116e1bac1b58e1d070e0d342cc81b291bf0f4c1d6855d13b522de1fa8347116e242c1d689df1c72268c1fc87e5110a396446f88ef12b1277e1fa8599068d276e4b894111b6122de11c836b116e0d4a3a5c57b0e95275e1e88dec92a71f948a2888512a516662be8013004a08dc2b089990b321c4429187032d89274e3438a32937f1d4470449bd9c2e3f4c148828f1f950c0e70f83810605266e1468f3c93231554aa94971a2ba0fe24b4c3ad2b4a567a4a9d4cb2c1251a24a7c5710aae0fe408e87e501664514110892f81ca04d248ec685058923ce11c823b07de23ca48cc56f0e6d239649c933f11f5237628d89d491b70f14aa348c9943a390446041b1939e26f41678a1c814b06c41ba80a48da715548d141b191921b4c1f183e107ce0f2c472891903f215c40d889f1137e281c4e983b504ee0b7c3c687a3282647ec48148d98ae20c8a0d8c91911ca1b4c46c941307c20f8c4e283e5003600940d888db032a40f246cc8c9123223942aa86d307c20f941e5801b004a2474a34866f11ba504c0d888d91bda237a46cc3b505be07e411c823705660abc866904f0fc2065444188d9051e1cb246ec91911ca23242aa86d307c2275c4f59413125623744ef851f2a91247648c88e511921b4c1f0888d0f4e24744eb94132a96237248ec88d0f4e4d6444487990da60f8449788af2826237ca29933f123924be44687a7111207e436983cb05be59bca09954b11b1246647288c90aaa1b4c1f183e107ce0f941e58239046e251c4a9897712b2253c1dc856f05be09dc4b8891910f21cb432b892f0e6e2224b37828f1d7d24be33786a4923322143ed873705663b82472c6d307ca1d4c4b88753137a1d4c4f587530da60f9c52587530da60f8450181f90da61d4c1f189cf05be0f2cb379524919323244cd46d38da60e3c20086d30b9a16fc3a9866d046e3a1472f828f12f9029647280a48da71b4c472891907820ef4a09897d004a004c0c28237121626144698157051e402248cc40111cb1d4c4d046d3805645d447286d291e70404161472f88a64382369c3c1077a23cc4be89851216004c00d80251192266c39781850142234c36981570a4e1454808472f8b9a16fc11b8379282a19b4842906d1c2e1cba479c3c1074e227448590d90aba082c059813a91cb00ac8ba83c1121636f44be472f85f61cba464c3470eaa51741a3894111ca232446948e58eaa148c2cf48c9804a004c0c286d38b7e17443698995130a37f484848b1877e19a41144891847608dc06c829c868f25041a3943f11ca276c2df8013004a1744369818b1322284a1a3c941002600941a388c903163ea44a0834711e622c444848c9868e158ca1e4347928216fc00980250ba20614a1f86d311920d1c48c89e302b2405c3a889ea868f0d1c0ad8157125d0d1e00d802520261b0451f874714860d1c0d889ff20b625a245bc2390036009411e81b32a9a06da458c013004a25047038523031614b4458945113d522c600d85c7087216fc009842d1f5222dc04e88b102b638b24c8c15b212123ce08b89410026006c01282371c0e148c296818b013a26344c2899111a60d840408e289193250446488f2868f006c012857d068d38c683a908905f238c2722c799229258ec8304e3b86b638ea720c2d5137938f611c823d261138eeb579630947f24bc6d38a3e9c730f441e989769c6f14447e14e3587a6387e70f8ed89c630bec9fc48c991ba59dc4644e2d9c5a38c48108455203538c62218449203938b67b58f69087a3db2714cf830e163e12713c4b509a1388e1d996749c3f220c3f689609c3b004c012823d046e0c7418d86cf030d385e148828d20d90cfe16f833e9c1f0d6ca134e0d80e601ec8e34e059c0a3dec82981cb200d38167028f6d038a4062702c1c1037e3e822e9c2c90ba60b0a700c2c92c0204326ffd5e92b1d37eea5e821e9bef15643ef49998afa26623d0c3a90f4137d62898df1895a14d26f6c1970a2a52226f2c10326a1378e1f781010449377e33784a6940b) (q (ReplayFast.packedGroup 6 0x10c42d1887500f247644819087270641ca3bfc4710f050b6e22482da88e311c403980772076427c27e877e88e311c43bfc41321651c1e7ef90c288e3183c238909e8c1f11a443b447188e241cc3078f931d22240c83e9015039a00bc02d844d258d183e2858e91120641f4029937308ee02842f8909f2746429c222837726e6427c23b85ef219242f47ef86cf0e3111c68539015001241f401d860f21661ffc7c9861b04e21c1c3898327217e421c23891c88c1f002483e860f0efe1e4494d8f928f2304ac22f8a9a8eff405401d843b08ee11a47c9909f02565384397d0492179183e08294768bdb1d7484f447183a2072c85992cb202903ce92093108013002484f80f31f264dcc85b860f1fde127c85e82b308e2045c09785ed1fa911c6238909301e63e4c004909f008e23ba307c0f31f26002484f847121264dcc85b90a705624c8444d81230f763f543e3848d05b217a614790ba88e317a401f80f31f26002484f90a708e242f4307872f26e642da238c4711fde002424f909e8c33127c85e447188e213ce09190a688e30ac48538785216e11c430c936509e51866142828f1baa42ea238c009213e03cc7c9847100e21864072931e868f0a3408d80a9068d03ce07990930bd2429c0958c788d5f481c85340f380b6002484f80f3216e1abc95c9321217a127c7f746af80621ee48df825fa75e096c0efcfd5091a42ea079c03100b603cc0ef8fef056228a43b98771237e453c12d825f2176168c24693871fa9077e004909f093e429c0ef90bc81e7002484f84690bde186402d86af1fde127c85390bd0256117c95c90b30f7e03cc9878777202a020c81d46af8d5e42cc22f90a68d5f002484f84690c3200c4987903b1fe61c4c843461388aa429a004c9db00123e4c22490a68013276c0049093087a429a192d39703f71c1c85f400993b610ec4ef8613008e17bc21684c1064a045c853844521664ac496590bf202a00ec35787ab0f5e453c3bf81fb1fde04bc0358fd5051a02fc00492b30f210c964ef85ef13b610ec023842d0982429c22290b3242a0c9495892cb2076421c85f9015007604f40e0879093b7279c4ed8f9293cf429c01889e382564b5a4efd0b71b5e42dc22390a693b7276c6d790b68ec31d8479649dba6ba3fbc03589db1faa1d7409787f11dc6462c84949dba19242f4757909308ee4cdc01b825b238242ea477c07108d6027a0efc12b03be492447743398c0604ac23094e12742427c02c9323207507960f283391faa31c480a49d38dbe0bac1a849cf897221ba20fc41f2c691bd638c86f50e3d06de008800d036d27362019544938f3b645d149c58a2a47a24d6cc9f177a330c4d3c5991679267e1e9856f2cf526561508989a58a12524c2c95d1c65260e35b88792aa525fe3a2852b29d60dc437186770cfa259c38c41c3875a1f943f391450f32163c0e18208867b0ea419e489187d222423f4c36b0fd125de3a889ec92e314344cf429780ce0a5a4acc583138d254e2b489ac8447019c1114947877a279a49cc4531de92476228905c922b016c98e491186ba5282364d0490d91240e033939e91ff019c9c648fb80ce4b92477c05b257123ae021933491cb00444c148d387c22442466c479246d23261b58e10918f111c90c43a187260e82462c06726d523063a38a428be317c4b2348bb8cc64a6245bd57f27e9152e1f4854a867b0d6c19e48b18766457a457c3c72d2d2246b0088c68fd30fa446246c98c421b22385c87112fd1bc61cd943a8d370fb447f466d87de57ba182c067060918be1b5862e8c8f0ddcb4d423d847a1fa21d0c3a10c8d18ce3a286328ba30bac35a45cdac8a1f922e3d645175916fe3f28960855709e495a42299fea3aac8524025a1da162a00dc0d92a81004e4be8013077e08ec11b829d01c208ec11b83bf053a02cc11486571d6a22c449c40138b8e25f411d8237003608a4150913f078e26344c2802505a60364009890b046e22ec2e6866c804b004c48582370555006e2e3897d0de2195c11d82370ba21c2c2df890b0026006c4e68eb501660a741e180251309006e11d82370b7e006a2e8c5d1139e0b4c46045d1846e08ec2df889112160f0c4c285cd0ba10aae4e680258b9a00944e2401b879e242c1d681f70cae08e411b94bf098a21e444083590eda006cac7898505e60be43ed82ab055e433434d90ca8e172604169889c8dff0d6496f46f192fa19a450e45c78b8e25f2359c3f10749171e2e389a08cdb009445745d1802629140128a028b9b0eb471d45c7847208dc33489d28b7f0f1c466457b92a652e2161c23904760b14161866f1229143e74194ca868f00dc9079216843308e411d8218856f1434a44421987e22472012c219047208f401286e307da1acc1b8834e804b268c4c2890b043238e4b39856d004a0eb40fb8239047608f411b8e6b0e6e1b541a387e50fce45143cc91492c7616446df915f132252fc17b80b30a1e1f6c1b8828b069e0d4c71e90c5070e064414e82b70b1e30821a3d6731cd61b541d6823907f20d64b1d83530f4606442c7894284332614012890b04320fac1a3850f0af61b542cc890307a659cc7354599830e4cfa2bdc239047a0d3c1ab83590322229448181570a2a37fa287c7e70fd61e643f1933f1b7e02cc705851323fa23aa1a3c219130a242c3718de70e8a) (ReplayFast.packedGroup 6 0x4f343df4031800600ec85b92cb2166064443a8003007642dc965800920e64e6c03f819103e642cc84381d10bde0144234860f0f0e4dd4216801920fa42fc26085ad05e23a9c89d8184801300ec85b8009213e1e1c0294009800600ec85b92cb216610bc43a800920fa08e4001803b216e4b2c859844d006201fc028814523b201e484380291e82029c3b987750efa2054853806113ea12ba030c23918e23f547af939c807700ec83e8061213e00dc21d807f0006108c853806320e603cc12b807500f2421c7f789f52076231c91794e480c700ec83e80611b9a427a01dc1cd00c600ec0014063806e10ec843800300c63f5403e907d0c120cc448a90730eee4ecc041407d805a00dc21d8061213e01749e5907301e601d403c8fef207607142384063806e10ec00180ed00c6018603e806081db421c83e833120e608dc9d990bf0bb203b4801903b18e23fba031d09f210e018c079807902c5018e84f8063217a181c839803120923fbc16d90a681e7018484f8607047200dc21d80030bfa095c84380f31faa00b4092923081e7427c0798163a076071430380370876123485390bb268e261a079c00300a2051401481632166138c0ee80f282c701fc01b862b0a16120a041c853054e42fa031c05d214e1d6c98281de80c300dc853806308ce42cc313843b00c208e4001805103a2071c843903b028a076c1a0802904e646d4086949a80c700dc85384672166189c21d800300c207440e390872076076c1a0849b04e6417c8a5403780064dd485f8063006e3e4c0b1907300624e5c8df884d0105058e001937500c60d6431593a309c61c6a01bc16300060144037803720e617f49d1825502f6028201bc24f2166058c031800326ea42fc2ec8037237e213441d887d213d00de0019375217e0bec9cb8245006e3f5424685e8849f058c91b800282c741f4001816309c64e8c0e6c00920e5058e03183590c56000c9ba871a80c7000c8438063007641ca031c063210d03ce78f920080c7002483e80631f26058c0798711218503ce00190b301e640ec03c83412389058e0de883d06e24be484f40f388c6071c59a4063800637a4029c00920f900ee2fe8256805f231c7f7400380c6427c0e690b7214e111c0e690b7005e03cc95890bf0bb2018c84f86070c6200ec83985fd005e03cc91084c108ea000c7f7806b00a64054426878f04aa028404f933905e206f4097903b1faa04f401a816281e7018c017803b20e617f402980031fde073407990a7049e427c859901510ea09541788253227642dc859844b00d6097c04d92a3037a421c31a88510fb20d941fb82370e361b1c35b826b15422eec094855d22ae460c105426b90e241c212fd0b30132097c84381cf081e4a2c59d425f8132100c85f84cb197a25dc207424f839a42dc0178063213e42cc2258607007641cc2fe8053049e100c12990bf050a1764316884b243a13f481d92a3022e48ec154829904b7494c83e40f3839a00bc01d90730bfa014c9d180f3139a093e8e7825481e700ec83993a300c6427c0e690b3005e014c26c871b268a213a031c02f007641cc2fe8053046e000c7f781cd1d223a4c24f846b243e0c4c85e86270aca41f415980632622127427284bb0f8609ac38d40639d2617f4748921f0aca03ca017c03b20e6000c7f781cd216e40547488e931f2600bc031824f213e096c21d8463274642cc26e84d52621096e7c9907d00b642dc853812b010e1dc48a788310c31093e7c9806320fa073485b9015005e113c4f190a683bf175c0ef406380063fbc39781cd216e018c3bb885301074ef48534063839a42dc80a90a7005e118409594e10106022c84f903b03964c8c843403b80063fbc0e690b7202a00ec127825b2176018c42691bf275e12347ea40639f2642dc031825f213d018e7c990b704e2127c031425b9f26002483e90b70076096c8df884d04e24f14301872e84e31184853425f889e235a127d0b704be46fc426800920fa17748538f2d213e189c1894063a17a180c9e24003800641cc004907d039a42dc80a803b00c60aa415a90bd049e42ec9218f93023e073485b800320e6405401d825b0f661ddc004907d1452020c9d484632076427c76290b2849f000c83981cd216e177424683471fa9018e0318fd5091a42ec12d828f0f5e1f1c27982d880c717741a34003839a42dc80a8003000200d40178fd51f2609c42fe805301ca3a44037824f2a3242c484f90bb0c4242f4306830d10ca10ec98340038bfa014c07281cd216e3a440018f93056201bc12790b1213e188403190bd061a10ec994903f10023f5443095190c1a42ea186d0010e4e04da158c0031f26073485b8271a0fa0ac499087bb0f7e453c4308803109610c40e690b70626187c85690bc84d701c49a2825304aa5bfc647974106960c34a054003839a42dc80a811f08e2072c0df90872076000c83e93210f7e1ddc6e990a680070d04991807904d609c484f82a90c02113c001447188e210ec03090a688e34f643b8921d141641f443e8431a13e231c85341cda02a11c47f781cd213e11a49b98f93005e047c3c3907d001241cc029860f274601ec260903b037e04f404187730f1e4cbcb2641cda14e11c47f780630bde4054091877f0e0e10bc748843b08ee11cc7c990b3005e4b5c0e6907d010a1dcc3b891bf243a))) (q (ReplayFast.packedGroup 6 0x2611b802904fe0d2c9bd91dc800b04f402f87588007017c05482628003002485b80032126000422990a6800300047c98003212600cc01788530eee28a47f7884d2332001483e8239005a002485b85db214e11fc09581e7093e021c0458fd5217a016419c903b210e31c401b402f801218d485b40058006424c0008f930066002485b85db0d5d000600490b7000a41f430480032126176c3189003109a212c7f791990eba427c85392110002212430c4005805a002485b800321263a4403780050c02181c84f846f214e42cc018802f2176242483990b10bf642fc31b891c805f002485b90a70006424c31a884d2332079c7ea95191dc641ca002c0050006424c00490b70bb64382002c0032126002485b85db00723f5401f90732a3242ec318884b243a21348cc803d202a4ecc85f8005005a101c20b84c7230e42cc325846f217a427c8539049005d00b600490b70c6a000c849802d1f2600cc004925b216d00de0e59014805b00ec016907d00de4c0c80a8037213e002485b800321263f844269199032642fc38190c2807742cc00490b7006e427c3038003212621d427a9209202900de016887d20f900c600490b70006424c0208043008a3f5480a90730992266a016c02d213e429c00490b70006424c2ed8760805b00b48398009216e1824001909300623f5479290a68063002485b800321265bfc09790a70f0a3fba016c009216e015c426800321aa424a004c02d20fa073400490b30e2600c47c9800921664e0481d803b202a04f40019093007a00dc84381c10fee07ea01dc0311f2600248599381207611e401b802d20fa4e6c8438353208100260049015273600ea004c00900623e4c9b9909f006e00b483e80032126100c029400980623e4c016907d26e6427c01b8003212600ec80a800900a71fcc85f403b805a00c47c99373213e4f6c2f883c31d2613f481d87671d9e4d3c94f40378006424c20990b308a2429a018c03b005a41f402d8003212600cc01b80310f7e1ddc4018f43011242cc0e2903b25ce0172018c02d20fa016c0019093006600c43f887fb0ef23d0c04490b3038a40ec97385ec806300b483e8003212600cc018903b061e106a018c003212600c484f805320e64b9c8598ed3217e4ecc20c90148063014c8398237005a41f402d8003212600cc4168edf259a40ec154832700c620143bc80310112021c80a81bd022e013c0a2807d0f7a573203ec11f1fdd018e016825a80a700dc029877300af466402b405da4a6427a02bc0031dc6424a029c02d20fa000c849803700663d0c6dd90b320764b9c84f802d20fa4cdc19240378006184c84940318886394a016c057006e3e4c0019093005a405401e8e91214e115402e8053210e3684839806300ea4124a3b88fb217a00c402594e10276427c528846d03e9018e853803700ba014c7c9802d0006424c22a805702722a6c52880618a6207d202ed0a702563e4a029c0371f26476481d80590006424c22a8057005a405401e80850ee646640c9805280af00dc7c9802d202a072c0df908723b240ea01bc0371faa3a444629073214e0a3400190930252411402e40378082429c02b803700bb4dcc84f403780de10bc43a90b308f24e640508e91118a41cc016901503de00dc0fd40578006424c74888c520e601bc016901523b2421c9b9909f087a01740f0805680bb01040019093014211e402bd355216500de0019093087a1532016c61b0472000c7488e93005a3e4c466806f2aca010c9b990b323aa0fa443a814503b223ac767834500520e748a5827f0a8a14f41d280b1041a12649af9200805b429c00190931d2201fc0198455006e40ec02c802d20e64e6c11193b3210e01d485f81c513ea179404290d70ee500b601b903b214e00b401dc03b210d00b6001909308aa00cc030802c806f429c30d82390006424c748814523b201e4a0c908704460aa48398037213e4b9c85981d100ae3fbc6388f151fa9015e001909308aa00cc02b8121196a02247ea877100921e049808028806f3a4403c822320e6476484381450006424c8538455006601fc11c842f00ba32d40f28fd51fde27d40248037010e11f43b981dd105d01863d68dba80a71c2485f403b8e1e430a01bd0a702420394001909308aa01fc09c8a9a8063000c849845502563692016d0bf00131c048614003805a000c01890b7259642cc0048f9308ee13d443a4031806241cc016909f214e00dc4018853083900de018907300123e4c01b90a708ea42cc21d802d213e181c00184fd118e40ec7f788eb025e37247ea4031806e00b484f80091f2611d4859884f0bfa00247c98037087600b484f8607000601447488e93028a01b40ec8e13014e00c483e809b04a60954947811706960c241d2834901824cac7f782a925e500c60048f93006e000c0a281d9006242fc2ec806d087600b43db909e806313a43da402d80123e4c9b9846b006e42da004c03b216e00c481d8009213e01ec3074009800600ec85b800920e64e6c8438e9100a200c481d88ff20fa016c11892cb2166074411b81511d1e102422680531fde31c400a8fd5014e00b49e4875f09d61dcc3b884f70efa453c966832d0652050c8538127017a02fc1db82770709014e0049073007642dc748800300a200c481d88ff20fa4b2c859844d2736421c0e8951f023e) (q (ReplayFast.packedGroup 6 0x1d41a08569080a385406b915b1f5208440b280fb018625b41c28a3513ca07e41a140c382a2133c06140fb842a0e1c07d8225034e0c340f340fb81f603d401440c3881a25ac0618954880b01d423b856d080a07e42644405880a46bc75c84670812257c16a8948881305d4204446782ea2264204c2130422131a202c4051172439c23388aa880b1364202896b227608444dc82d509ba2852202c47709b215b489d90e704221014203840909c20d0c3608e691cf239bc74585f9277d13864ee84dd12a910162aa840505aa26ba26ec3e5024d136623b84cf83f215b4264c40b081a15548214477868222f41c284c912da07e423b8a350686439c4f2447786823ae48d78477143113261a090e7042227942338a3502ea084c263d4790712032c95681e700520e1c295953b044912761f7810d0449119e2ac8404870b15a41a085730aea29244b691df0422256408f4343880e103420585590d820d0a03ac07511a90dfe11d83eb0ace08940d6824f061a126211dc0fb292901d6263819700ea241c0cc891f07d6556a03ac49b0ada131c1bf8197033201d41c28407081a102c2aa83af208608ec2338e691cf207042718e1a870b06444af89f907d61ec21c1c49d10dd08ee206840b004a0e0c82140758782065c0c880752272159c1c2896a80eb06440cb8075078205fc024896b042a0f9403140758322065c0cc80751ff2251203ac19100ea08ecb4c896a80eb064400c807700ea13240c58a0f1401132620384092116138c84c44c789361024206856d0a0e1dac41b817c893b12ec08f449b8682267224cc083246511de16a89ba88eb0f041f2825e86ff0d041bf8477126a0d0423a88bd1b520f144a889e488eb15642608341080e1034233939308ea279440b815b09a111de1bf84770982119a23cc071215e487a233c341080e102473c8e6f08ce39a223bc55308ea20cc6e344698ea6251a1c2c3e500c63fea1bfc38506fe25e41a08a490ada15642068409080a11dc6e389f30daa20cc40f85070322066450483eb06d64e421bfc55906821034204837f12da15b42028dc712aa20cc40f850703220664464895a88cf119c299437f86fe379c36a8559080a11a423bc40d081214148ca8dc686ff1d242ac8405080e10341bf84d1103220d46e38469868211dc4f2437f8ab210141a0840d0812102c1bf89dd13ca0ebc2b689d5208620cc41f8383103e1fb4234437f88ee15b41bf89d488ef0d049c996b511790dfe2068409081620cc41f881f10161fb4283838306fe06440cc81c107f223244fc43419f7e1d547df83410ea2287a23ac40d081615cc40544738ab21342238d0e71d8e23d2236c5230c3911a628381c107f10d061a084318ea23efa20eca2b071d106e3a38fbe88070fcc093434192820d2451688fd068225cc703852304b6100a1a0ce070a160d02201ca3b0806147447e44198fda2292202c407081a3b643609224880724ec47e840314750d062ba8341080a41ea20bc16503f5104e1af89688807101c206855b02b244dcacf43f78cae1a821ced2890cae3b0c8fe436586ca1cb21c2c57503f2103420585111bee0e121c7c1f9081a102c29d87a9043d0e16410834086cb195c94443498a5a381a1a3c09902650d163d194ca8687133c4064341881a10240cb850686730b8c1b595e301164e42025c27907120ba414f9173009600a2198c9c717350cb68a288850a1d0ca6205840d0fbd0c9621085290aca4b3c9448493097612e404280cb051a18ec24243138a363b6406188810a721f8c46e430f80ee21da186c24f108a02c2184c5d927610bfe2be820d23e50b6e2b7857118d100562c08569023e0b6c1cb838f23e6005489c42db83fa217c2a742d98cd24632161c6db1b31092617f925104910ace09795768027004c6e742b1802625fa153c01313090a660098c70851b004c65142738026263a138c01313f909ae0098d8e84c7004c2e0425f8026372a12dc01309cd094e00986f2849f004c2a442458026171200ac013002908ee00986928473004c3854237802625ea118c01312e9088e00989668433004c897420d802625720fdc013124d079e009891283cb004c34d41df802623da0eec01311d1076e00987e883a3004c45441cd80261a2a0e3c013113d064e0098896830b004c438416380261d020a1c01310a9049e00987f48243004c3e1411f80261ef2086c013021903ce009863281db004c31740d180261892060c0130c0902fe00985e2817b004c2f040a7802616a2052c0130a95026e00985468117004c2a0408980264b82043c0130a49021600984fa8107004c270407f8026034203ec013068500a6009802880c714f48f9405d8d061a9a02dc7c12dea0c82009c05b00c6004c02e40639286018c02d898c80c72684009897d00c6242c16a82cf113a260410c89a305860e1c6d44063802625f44d083af07ea08e416789810432268c2bd82c306b20e1c1f488df2b15004e142801280b708ec11b80a500b60efc89d829f0166242c32b8eb480bb25f44c69721059e2274479898080b708ec11b92f7014901661e28da880af035c2b4858102062ed2029c0d72a2500fe2af85210b2d00c644291450aee00c410f403d87863f6201dd2470a9d00e62be89b0806f195c24b4033a28a2214b0d8031a85639fa017c3af0b5500b635386510d51) (ReplayFast.packedGroup 6 0x14646c246e98ae21dbc46c46c381361a92357c01908711a6e7f586a081b7036c01444d989761362349c14d2b911a2e1b5937c8ceb0ea44394651875e58eca5c411b8aba046a31bc5df00e9106641a883f2c76106231ac3e50b4f1d4ca2a403187d20dc401889d30b4e4f7ca8746338766082a0b1c6cb02c616ce13585b28b9316ec2e446178e32185c38f46318cae54ba317c17903dd18b63a295c48c570f1cb51407580ea4bc2202c7210b06273c20241fb824e109404b8484829f032429f81fb03ce053a313c3bf0c4b0de492c46218f9216d2290c581042215a400a93510a422ed219cc3c303fe0b8c0d483eb292e541c11b83388c3b4b54a49461b8292472a30cc67510c2181a309c5df0d8621b4301460f8e46474a306c65d00eb216c3034011802210b2002c0750009000e03a80028c1301d44e8400b80ea002a303c075101d16d603a85b48c0b01d43fc460380ea209a300c075108117f613d820c85ff0f1c17f45f9861e1a9a2f8c4d510dd17b6772942d233517a631c938a8bcb0efca2c42d9946e0efc334827905b2594435445e3800e4c422f0c6c70d9a06122eec3ef03fe19a41e18279218e4de49b1895701be026c8b08e008bb7195c248854f082a389a2ecc15929b1175e3f784bb024117161e282fe8b83157477f4013878e004a19fc3d5067d16fe07091fc8b671bb497d45afa32220a493180cb041a12722d6c3dd2d510fde4198835110a452439b872d0cde0fda2d5c835056b1e648a48e611b7e53c4a5f412d856a04b22d4c07507720f7c2aa858d23d620cc41a8885229239fc8d1872d0d56182c2ef8659108513ee3a284fa82371f7408d81292db5169e4428e7f0daa4514b0d819106a609949f082e90425168e8c088348b2f0f9c3a4945a89d30b8c730436786ce13a22bdc0e123190a5e8b9829d07fa0bac14b45678cd247e22afc7491fc915362b192fe8a971b542a4c5cb20f2234a17fc5631f3244e402483eb05fe02b493d45478e92504a2a0c3ef03520dc44e9826706a2012e053804a80c755f48ad946502e614fc06481e700c60e440a781fa86771e8c3d2878d0fa60cea29cc57f0a7114eeaae91fa8023004425f45398e7e1b740b1452586ee53ba290c0cb03cd143e18786a089fb0e743b244fba5261a0c36e873b014e08e427bc63f0d4113ae3cc84ea89eb59a4b3744f38e9e4682275c07507761574ac7820b027a00d49c4433787be07e48a28885066e1f6a274c3bd05c639840c744e78d6e1c6a272c55d0f2e21e4270c9e1297d13660b6960689370e2ca00440d86ea584a205c38727c1063e3d188891cfe586c36a81910b9501d626c849b0ada01d41dd849b0aae07dc206840b10161e5c419887922ae063c4cb44d980ea0eec24d855703ee103420584d90a7620243cf8881041602ccae7872c89b315b424d44cf8c821aa223bc6cf1ce9107e2bf8cab02c6107c39f447184461c5c31f964b00f9119e2958377214a3fd436785fd0e3202fc33b88bb1d55109e2c08103095110760c2819288130dbc8f04407875a06842ba8dfa880b10a4215826b071f0e0c25442178ae654d207dc3c701aa085a03ac49b01f601d449d43298d9e1ba203ac0fb00ea0ca428989288653101c2048329071e11ac734432988120e3c19480fb080e11ac04c8895212a03ec3a28753127e1014492440981f601d428689310c8a142c210847a871f03ec03a850b0a1a1844498432981f601d428a88ca8427032c06e802881f701d407d82130652145428688f4865315541c78515078224143a48e951fca50042b68329119e23843d19284871f101c1c78515120a144c47688fd0e8a03cc2139094871f3b1c2aa840d08160e3c4bc8905144627cc0fc857107a2202c2df438f8aaa0e3c0fc857106521e8c28a88e70b1e4a1427f88e10dc600021c7c515119d0e162b8855507a2211a109c07501f6269410983850aaa142c206840b0a1a15b42898a27071e21e44058e950e8a28ea1c7c3af0aaa101cb4a872b0cae1adc51d87450c8a42543508715084619dc05f4385881216242868a4084273ae41098513141a0c9450f421384260e9c0ba85550a161034205838503f215c41e8838f101606443f28f5b03dd0e162b681750aaa142c1c284210852144c518896501e628b21c2c407081a102c73484f11016260a07dc0750a26143428a8407083a03ec27084d911ea239c476842111fa1d4c84a40fb8a2a1434289841d01f611c489d838508ce22e416a89b888cf44ec2038e69084222cc16a89b2870b15bc2aa840d0816202c20287e511860e14459832508ed10762aa856f083a144c28a8407099e119c4b288cf01ae3ae4210889912be39a4202441d881a102c0fc93f3083913868c88963142a05d447344d9819603742b4850b03ce136451384091ff60de40b2828d03e5136675c821302ea28341c395792c0d03ee06b80fb11ea47f447640fb9f52035c2b480fa899f119ca3c88ce81f708440b280fa89930f041f288290b0200548a544c78866021220ec3df083911de28688b888cf14344b544098a1a2852202c3af07a615bc2aa840d0b5e169c2d9840b10161f7c43c888905a61cb439b82d50cea21749784015821200521c2c3d311562584449434387c21d4c8ce434187ce1d348ce430d8ea63f9203ac07512190856298848e818706940d5824e80eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f40af800283bf15fc082960e826338840ef409583ce025409845d387320b9c2e945cd8b9a0fe246ac0ff0051234e04781f283cf37e46f283930346069c0f3807f286504c66f281030346069c03f8130919f14ac78148cd87da5a22465c57f0e870fb48e6939128521d0a030c09900c1231e0b38177005123160c895709187595c6aa427b84f650ca11ac233046a1f6a3fac3df0fe923061dd83b9160122f61da83bb16091d8e125802880171d8c00545e79182179a45cc7d706c520164028b80916f1d4cb3348b38c7e026a455d1bd166121ce43992848ccf18fc33386a8903b1b0440e48a987763672453c32d0f2d227eb5c8b42913b476c44dc0e51bbd17562ea860491330d6c583489786b6101a44ac103026d1166887912708b23ee2449cb0916fa05845b1487586b21c62304c13d0c11214e1ac970e8bcf158c2f3480383fa0f1c35947e187a659cca3486510f46370a2f3c58307e61c8445b42498bce092213ec5552d2903462aa886c81831d14060403d86d60b8c0ff80d1007a09f4a8286c703c914de28a856f07b21b6c26885372da919f61ef88748b6b1adc26f44d19cb2066442944998fda1cba238c515096e21b441a881909a220dc3ca8833103e034c36a86d9272216d40c8880312e23c4c0e9437f9c5607a441a879913c1093e1ee80d30fc21b5c36c85fc81eb3e4473894291191033e0cc81971899030617183ed0dc653ac9e3836b0e7a19dc33e84710a661c72041c23b06fe03d4060849901060e24067824f041a5082443c26524ed21d636d8d9489bf0f0c0ff83eb06d60b8ca18961f063a541ca8283150116137a439c7a7111a1ce2438c6e3119239c4a1492fa90db15b46ec48698e1653e2433c67d00f903460ff803d06d603449ff4865879e2582430c7452139097e1e3825e867f066419f43578796543212fc3f30b06097a126c3bf280d034639083c3253e09ec1f682e303fe541c126824b01a2083497d8357114d217e13f863a9003205c4b046039862200462a45fd8ec6180a26fc5fd09bd217635b899090b749b4b35818a80270fac00944e986d613a242ac19703ad214e36d943890a31b6cb6a484f8cfe1a9a426c0910269211607f8844850704042048de327e20e2c141484b87be37b238ec71d06a20d3c31c941890930daca8447b99a46317c1d1c3db1bd9072627283af2a020cdc14494be81db03b41d181c883870eb42ab857107a2070c2c580250f72522224dc75307c651cc24d8842908b024409c468186b259145a1463b87d2493a14bc6810c7505fe1f481fd078e09e406a91730bee183c053809b2a5105b60bf816d01ee03f4014425387d207f41e3827901aa0a5c8d3404b80ce012a0e4c36b04a5070e1d68845038652e43cb81c91b59211e1c39180908b16441d681c3039e52e2421c1050d0e51b2404c19507ae2022420c19129b11e760fb879d290911063228440891f0dbc247483d8626312241dc51f1a5120c67308ba88f7b0eec3de47b58f6a147c28d8d248c7718ec35347f785a2340a3fac3dd16311ee60e0888684af0f1c12b469d8d3a1ee216cc75305b1101e1eb8406882f05c420b41c38aae070a181c36106051c2e38587f68fd30b4c3fa470b822e1fa2138d2bd04e119063338640862b0c54385440583fe10122b3c7530acd20be2868dc688cf1d14233482d8e46273a01cc56100711e0e288895088f30f443c1446b88d611e22cbc3bd0b2d0ace03582b284c70fa4131482787763912410c3d11bf510460de841084a70f0c1294817879e0f4c1e88c3e902b0f3c1e98ac48fb315543ec480f8aae0eb4012480d86c20ea4012480982ae5362402c2cf169920061d595568fff0d6415a47fb97a6036c5e847f98a3636da3fbcd210feb0b4467947f394fe348a3f8d14b072602c23f4cab30b730b5466942718b7209c23eec3b523ad1f661d78024809709e4025464f8a3e2bc2021c0450086193cab54257a9e6038412b44ed8aca10a427647d3a3ca5cea175c2fb21ed012e132804b05960e92025c2eb04ce012a3c4c2650f1117ae2f596408f93594415147c78cd64a223e1c1c51ecd1efea5f872d0f7b0ed45f341b983723d9c7c281cf1f191eee3d191450f3245244198f808f7316e47ef47b79a8e219a3dacb590a322d5a3d9d4a50d2d095e14e82570bef0a8c2fb829c88af118c22b8fa68f63348446c8c5c8f570eec3d547af906a1e643d6cbf91aee39745c047ab91123e5c44647a991ba464c72e47918d4e1a9431c80a68f1f0f0c8b347878cd655a23c2c6cd0c7e1c7a320c24d0c82467a3c1c3d3079a31523c0c2d3191d1dfe2ab855317e91df621580df09291de66bc8d452c662fea3bbd63b10691dd641a883f0fda19423b3c76715e91dce06f89948ee34514442953d29951dbe630851b16411d9e53c967715a51d8608f87088ebf0e1c14e47098e120334014475d9a6a29d452f815715991ace39082790d65013e15182a1009e0d2a3adc2d316b91d661698c3c86af41241ab474f87a620cca7f883e8e9b1c649eb87568e832b8c76c8ac886af0b8c1ab466b8cd6198c03e47098e1200a2397c3d312c11c9e3818711063d1c2e03395728c87520449c9115220909b61e983dd04d918f631e864300f90c4e0ad83128e130d2c058470790f222048a287e30709036e1d488688193032406d46f39b16) (q (ReplayFast.packedGroup 6 0x1e64724824f027e0822188c2850b0a142c0f685150a1a0c441ba875314be1914adb871e89ab0f742c081ff0cfe12a408784a30ada0edc2ab8feb0d9e13542d9850b1c1652441fb875314b516ce2c081ff073a20ac2d2c007070513562b685570a2a37040f483f70cae00848e8928924d112268a48e490e56177c3064311876e155c285831109120ef41ba87530f3a53143c282dd0d6e4f720e7c4ad291d018e26a81cf1a16018c0d384d5039e018c2d2805717a1169603185a5075a018c26a81cf16a234341e985b90cde109a26ac063034e13522d2c583020656fa26ac4d52d6a018a26ac4d5039e018c1e78057020616042548be9160a19bc4a344d5839e018c1e781030b0212a433784d50b4a2db47b28d508b4b0eb42ab85b923d214345b344d58b02040c25284a90c3e0eb40ff867f120e251200dc0d90cd25b9c00d44958f3245242d94425aa1220d20e7c063034e073a209c0992bf50d1e6998e591a2d09c61e18718839f018c1a381cf00b22eb20e7c34700c6073c13886930b060fcc08184a511de10bc0c884131b8220cc40f89711a59104e33c8b5912e2465470542719ba2073e0e784d50cf2104c1f581030b0209c425288e111de12a430f8e0d035a4c3c34b82450ca61254a1984250419104e0818581095219bc2d285570825135636785650aae0fd40ff85850206160413884a5105a23a447084a92b76187c37580b30b4a1ecc3ab811d09aa21d238bc65703d119e628a8882839f07fc08185812b6611bc337867f039d11be08195b30cf217842c084a507d60b8c1b588ef132606b40d78645048a1e7c38d871708de00823cfc0bd2976022a0e7c5570b4a073c8f48b5f123e34620e7c5a50f6a10ec3cf81cf110714345ac41cf875a073c2dc896912a919fe33f882d030a021421495ba8f3f16941d685570b221e643cf87e711060fe446b8b531a22146c1b28d1291af0d7c5964413a3d22d7c68c84131a5d0d1e03196b5068d1a4e1f987210aca235c3494955923e35a21a3c063068e252606c8894904715542868513161a0d94585434780c6208c0d3c1030b0237940d181a7094a0914254834726b5208e031805900c6208c4a44951859e2f324a4c103079e56cc33782cf179e2c044a3c555138925162c08103079e0fd4254866f059e20142dc8d02924f0e745a34823859e0f3c59581032b6619bc1d78c810b73155c2b791e92a6a24640e792808b67278413e4525a2920d9226fc6db1cb2208c6f54177a3be0fcc1bb8177024e08dca6485250d8e16ca031c4df124e018c64144039cb21b6c4448def0f3204a49bb40638b720ce4031893f0806323a49fcc9106ee24fa4a1c3c3056a222441a8e59062e344249fc3c3190a2eb472c82b5111116e649f85b9158524feb638dd1154a0ddc562893f1cd6396436a90ab157124fe44284e521ce29aa493c92705a62a5249dc6df2c95249e169892715411c661bb852b0d9e191ca07871f0e320b9cb16492785a6137cb5f8403124e2a8a49ac39d15e1249e26f837700c615541e18927105e143441a80d3056a1b5436d90ab14dd249e26f8437153905de1f981770a711d0e1bb852b0d9e191ca0787190e3e0b9c31c86ea880703cc0bbc52502ee100a21bc58106ee07fc0bd8ff52a5a14ac3678565105613bc41694ef00ce1d841c1931b086e08e238acaf51cb22b62332c6450a4e1b3c2b2842125121c5423d865f0cca086226fc9270e8624d4b2c893b16a229545af893f106a45244c886b709be5b0a49fc5551c5620bc2898b5916ae3b1c1ce8b0292770b4c52b893f106a45244c886b7127524fe4178a5f0d9e24ee26f89288e87249c49d89431586342c1b5893f0b061b8c3a149438aaa0b4c568886d106a452455985b5132124ee49d8a931276249cb2c83af0aaa24fc4e18d0d07a621b428a883503d25b548f4914905aa1b6436b864b0c6e264249fc55510da145441a914904fa264435b85df09be24fc1e98c90927f155453e82d52daa47a44d486d90dae192c03a493b924e0b4c54a855507ea21b441a914913221adc26f8c76926b1d6c5304927924e32141698a9692630b3c5544927924e247c5964927923e249a494c2d32575249e1698a50924b0b4c531491f8aaa285c3f5c7eb0fc621b248ec51f1be124561698a5692270b545a0490d85a62b422e4c0d90cd2262400d41318ad2035c02985c902610bbe0ff872107e647fc6f391df05de4b02485d4d727c10a0e1f28753050509ce13988f3048924261ef857703f21cdc4e0888905121e32483d6bb105a19aa482c56523a249c42494903a866235409948ff8a560dc40f848fd87d24f8247bc45111ed0bbe05782ee88af1d144c580bf25251146228845708b11146228845d08be3eaa225cfb91f9e112c7d748f7a79e3eda47ac10503a20b1a3bdc09902750016002877a83d74eac0f540278d0e009a479c2e902d25082475d5d1114908ee1678c8c844b0fac11d822511d604da477c103044923b664d82df194d16b62d6888891af0fcc081822511ae06bc475c1ad04890a1e14387da84e3040c2c0827091d3040c2c0849704e312a413884a491cf04042c08e33095206bc0d684a5048a4d6c8238493084a0a9a470c3eb0206160411284a9035e06b4252824504e2125a46fc42b09251a4e2c081ff020608942a786932635235e202849283cf) (ReplayFast.packedGroup 6 0x143468e40d183fe5314a488d210d6e142c2c085b2808b3744690403d802a011401e8d0a808b011401e801502ce2d7426483bd01a220cc41a8885175a13a41a341678b2e0112068cdc117b5011601e801500c6348201ecdd1007a5ab401e801500c6341c5aa805917aa348c2b787a90dd6347201ec015007a11a455b8b511a1a15bc2648bd10a2a14dca488d050bca331a01ec01500c6321a00ac03d2d6a005201ec0152d5a00f40318d43008a069c00a4045802a5ab400a803d00c635142b78b630dd6015c69f87a917c1005601e8a95008a005401e806301a2059c6a183bf0e9250720b3cdd101a300540228063007a03444a58d4281a3011400a803d00c650546a2913b17c218dc28685a51a7d0116022803d15290116022801500c600f406885471a8503466e88045807a32742c08015008a0f943a9803d229647cc0d184dd021242a42568c970a621914146949e808b00f40318d45007a018c66c856f002a14845f09493291e1e6425688351a7a0e744178d3e802b00f40318015008a2d8cad68b6a808b011401e8015227605dc06888350f32160c8fb87d50dc219ac5d7958f1b7e02cc0b3841082ef00f403180151ba2350a022c015007a018c022817714ae2a9c2aa8a6d1b820a9641a823d8f3245242704177807a018c00a817716d601142aa886d106a1e648a48be724363d946df94bf19ba02cc32b816682ef374400a40458abe011200ac03d002a05dc89d8b6b15a214546ab863717cd07768d19157178105de01e806302ee13240ee423787ca234200ac063007a05dc45b8063007a05dc11b836f03ba0f942c0914b23e606dc00a423780c600f40bb875327ca0772113c58123b61b2425141dd965e2ebc639879f193d05de5648b63008a350c28a8d450c6e5b845f0404595920b4466c403d808a0fcc6fc81dd008a05dc01e41dd808a00f41b988691ba2011201ec0452d6a00f20eccbf91eca35da0e3cce50b9e356a01ec0450b2e00f20b3c4052c2d025e6df94bf016618c201ec04500c6025c6e881672582160c01e872103fe477c0db856d070616143bf81ed0f5e162a0b3c58307e6025c438948d29e605ac08f81432b92129204bcdd110d101160e381a70089024e72c8d5e808b071c8bc81c700c601146bf886906721eb42ab8d5f0db6034c02dc50d0a2635dc1948d70808b018c0e387ad008a016c1e18377086e35e42cd88350f3239846df839905ce0b940598669054a1e3c20e405b8fe62ba2022c063038e1eb42c08377008a0f0c19c843700b62b8c56a86db1cb2222444591490ed6455c6f586b703225324113823d046e0c7a02dc43706720f0c1bb805b004218dc28685130786356c6b78e590126025c444876105ca398202dc74306ee18dc28685131ade1994ae2404587ba0ddc0fb80630f662aac1db8277066a00842c0915315aa396444491490f1a1b4c16e86b700b601140938387063e059c0ec81dc866b2aac19a850d0a262b8c1948ae0866b09dc1db858107ba0ddc0fb915315aa1b6c72c8889111645243c6876b297e195c2878ae3096e37ac282819106560cd4217822721d2417c25147b38b020f741bb81ff05a21ecc677852b0d9e16ce33f85b309511ece2b785570a1a1eacb6a8e590daa42ac67247ada2f2439c5fd8a712e6a2fe419c8beb1cb2222c3b586db0b0210dc5fa84b70a1a37ac2828191085e47cc25185e106ee0e441c3864717ea37ac0c8961f063e059c0ee446f8a1a08162898d6e838f018c10281c72d5a11bc02c8b0888df01645fc805908de1e163758bf488df016428a8bfb0ade12dc268846f17d5071e10280630f0a1eb4584948d038e00642c081dd002a579a3d6c7850f5a1ecc28a83dd0aaa47a433787b488e30f7428a855523d219c406986d70d6e1af4a18815108e11ed6a4680152b651ece2aa858107ba145429b80d323d22fac36a866f07d6091c8ed84a28f5b1e145fd8d7f15d25b843f9478586ea450238fd1490f320eec6df958f0e5a02cc0a8865714b91a5e72c8b6e840b08142ab80630d2e0f7438f84690dd61e123cfc515027d1c7e34b83dd0aae5ab438f87858b0a109c33781ed23d11c7e1ee856f0aae159421388e90cde02cc1dd8c148dd707fc2c0867f084d1a5e34b846919651a5eb568d7e8ccb191436385e12662131c350450f8b0207fc33f86652b66143c998463787ba155c8f480d30ce219cc36b856f2922093e2b785570b1620d48a491e903ee0eec0f4872b1c9218da102c063049e0814662469386225c6a102c6930ade155c102848901a6162c36d88350f321eb41de869709d22dda34bc7991cba13a46b3469389820f742b7855703ee194c8f480d30b1619c433986d7106a45241dd81e90e56392430946538a2a144c306c39d170d122628a850d1719093e2ab8063049e12241dd860d1c1620d43cc91491b7e1cb4059865723a2194c2348b828ca73d9465f448987ba155c0fb83bb0c1a382c8f480d303d220d433886730dae1222306c5850a2a1434289860d0b4a11a40f645a58cd216040ff867f073a1df42d284a88c1b249c5a4424f8ada093c26a971b29222bd47b28a6289ab0edc2ab85650622382c41a879922920a5401bc72d016600da188c5150a260e745c4424f84ee0f7426a8311027f0f7413b83b70aae07dc70591e901a607a44198835107e19c436d865b0fb6))) (q (ReplayFast.packedGroup 6 0x4c43bd878f0a2615b43b78ec70f3e2dc41ce8b068f3f0f0c1d79143250a068458987a30ffe20823b7c0c30cb21bfc3a1802d0c82450c3cf4641859e2d3a016c131002a030c32c86ff0e861dec2c280c10e8a06d43b785130f5a40f40d084ff16e200043228641005a02fa3d6c015018604c432c86ff0e8616140608745036a40f40d0879f859e2d0a3bdc77b0f1e143459b478f8aaa0f3c4718b3c8ef715b42c280c10e8a15541d7876f0a1614342898b73170a4a140d086450f4620848a483592bc2554a3b7c555079e522416781a109f62d0a3a1c6590e3b005458a46ff8cb22cca364d5af01a119e65b791431705196609880c3002a181432c83cf0a2a15b433c8ec7096203c45ca46798cb20f3c28a856d0aaa21b441a8799096244ec33c80f1174519e6acf8b948cb318142aa886d106a196433c8c591b36199233cc56d0f5244ec5cf46598aaa21b441a8c270cb23b1c332c2bd173d19662aa886d106a45241dc872d0cae468c35b88190a2a15b42c28c590f5212dc5cf83c50ad218c42d5836b28620544aaf84908c6303043a281b5019e40f2098c0c3002a04c43188b3a8c6f18345c646318c6244ec30283cf0aaa21b415a8ba68c6315541d18c5c8c132c7c9428b6e8263030c00a8131100a18162aa83a28b9f0b3c58b45b396e6450c5c745ab989a169629b8c5e8a1f309c62c85cf173d13ae09c8137011e0912266c55514f511a635286a70c72021221bc5710b1620cc1969726883b0eec2b894c32912162c8c980d0856b0f0c1d78835107e1bfc15a40f1901e0d6407844118e8a5704341857f25261cec07f84a30dba3fac1b942bd8f3245246df82bd297d0ffe1dd87ba86e7021435043478ad2014c06b942e866703643bd801a85cb1dbc28c851f164507ae2ab85531745060643c8881228a1db410f88c52b1d04c662e82cf185d030e6418045808a00540618131282a30f46998555077a06040f5826d89d2063a0f5d1431a2d06068a183bd03d609b40c08bd905c6191a136ceb91e12344a0f5d14307be1434a4496d503221b542e582e4834712b41ce8d26833f3c0c04c8151108207ca098c597018701141bb801501860f0c0cf81a303d604c41998e1904da0d1c17186471a5e2f6408e82b511121e8c1b1ce7f069713fc2c7434787860ddc2c28d1917a6344c15a852b0d9e250c444954f0e9909b600a80450186067c0d1881703d60ccc70c8377064e06042b883c3056a22243d187e70b1e09b4b87433382620f0ca7d893f05c6191c5ec811b157d09b61998735192104c61bb81310a1a20bc171811d106a45244c886b71e0e2eb20f5c015181d068e1e18c3703463474367940f1911068e1e1882f191220d427494fb17a9067e06184fb191d04c61e885550a1a52240d08c8481530f5c2b885550b165224a618835033e1e6427580a91b7d03c61e185ab02f9030e02282290346011400a813104da15c41bb8c7701e2333c69791431a260b8c0618bd909ca451444293e10b1e39fc1c384ff09d220d40be40c385c60f140b99465018607aa078c11707a20ebc2b881f90aaa0d1c66a850d096e522ca4481e91b3247a4821805f0c961b6405580f0868f01140de833587a20ebc2b881f90aaa143441787d9291220cc41a81a1033a45241b1899104fa1f5c35c8289099909b6691826d07be5b0466589c90ae207e42aa850d105e12dc0f496d5298620cc405865b0cb21b5c36c80ab0c41079e2aa857107be07e428684b703d25b54a6190430cb6196436b86d901ce18820d1c015008a04c461b8c21187e205c0d182291871068e2b783af002a25342aa8045037a14340f48d990fb2196c32c86d70db21b6c30288b8826308a40d181e707a215541bb813106720cd464543398e8a0b8c46486e307da064438e850b29110cd61e885550a1a20bca44883503421e648a48cc904fa2784172d0e717a504c60f383d10aaa34b4098850d2e1a23220f3c1e704db08a468e41e79a421d144178833228a4a1407a8d0e834730dc0d18c3908ce30f20d1cc210aaa20bc41a8799229209f487389e11731066e2ab83d10ae220cc41a91450f32163c110859103ce4dda0c0cbdd22862f4a098c50d2912068468b411d87860f442b885550b16203c3ff883481a3017c304820880c715c48a296190b1e088408e8db10336018a022c131008a2d4400a8c331a16155442580d0826300540228c331a0e0f446ed8b50808b011400a818102622c642cb8b5f0ea60ef48a1940116a5060600a8045181e04c43a98375077a15546f683cb07fd04c65ae8597187a14542aa95490ae215542c58833228a34cc1ef96d52c361b540c885cb1a2d018e01a8002808b2cb400a8045181e05dc2c280630aaa030409841778aaa275a031ca2f1a1d011600a8045181e34840e18bda808b00540318045030230f40bb851b1a5905de2b885550b1620d48a4813104fa059e32b80528263212c6914063802a01140c0855500c619e42b8858b1066451409888c90322163c6904131aa92345a031c3c5204a05aca4681fd186e247c61a88c91fb239c43718079069604c2022d13b10d100f608d8b02802b00f40d3803d002a018c0228d07282a342a068d5ad1a1901168bc90e715762f542ab80451a4615bc1dd80d119960ce4687826d0db639646cb88890f5612b48a48d1d06ca346a068d49101a2) (q (ReplayFast.packedGroup 6 0xc2c18a91ad22ee09a447d8308814b46045cf4059878609e406c80b102620a8c2fb85b90051013e00483c305e200b403f840d009e0aac0768515014a016423c8dda814b0024178802d009e145407682ab081a01fc2d5891f03b23152027c00905e200b420685850eae548c2c282f1005a10343ab807f009e065c0da903c809f01fc02740598aaa15c4aa4858b0b462faa004c05905e200b403380c10012076c763837500b2002406081db0d9e01fc178802d146e3b1c2858281063a03f41718263096610a405286df2c9103f633c851301f90c762898b2085031b3c210839d09662bf41319143160d029604d82e306d6098c05280850742195213fcb4905aa297a0edc0c10b0a103a07ecb4716e2072458540c180b20bc401680c100cf1d1403340c185e200b403f8059146e15b4004827f1d8e155426080fd03b6030213fc05905e200b413f83f10d0a0c7213fc2f1005a01fc02c8a370ada00242aa8b1503b62e3c5c18335169d076e2c58835229220cc8a282f1005a0f7cb6a961b0daa06443458679075e09f44c885df038707e42c58833228a20d41ef91e92daa532cb0d8e490c96182c36b85010c0e410c055848681fb230458b8b2906fe2bf207bc0b121ca035c11880fd109903062aa8b8312022c4c1e8841c80cf0fc4342873d23da1b84042828109ee02fa004c515001205dc004857103860164178802d0aaa55242c58833103e0dcc0608ec721ca4ba41e281fd1ac235e41b5854907d2019c13f8197046237ac13286d5048d03061b980090ae215542c5883522921e64aa481c300b20bc401680c101ee513c0ed40f78aaa162c41a82bd17f5030602c858501ee03045fd87a91af10dce6ee800883b7155467284e117d5002602c82f1005a4ba42c2807f00b2070c004837303b643940b58ec7291a1554634886d00fe30c41e281fd0aaa0bc40168833106a20fc40f91490fda468c30186b707d20b8c1b5806704fe143c01441db8012016403f82f1005a076c9748ba909aa30c21b9c63118bd076e03f82f1005a4ba40ed431d8e8a1cf485a91ed0dc21bec1b941db97523d946344009838601fc0ed8c0d00fe43940b5948d078a07f42aa856f0b1620fc3f6883522920bc401691a30d6e0df41e987d91b32285c8f483590daa19bc60983e905c6019c8e6831d2bfe00221bec07f21ca3b1c1e281fd0ade162c419881f05e200b462c837d189a0fa4171836b00ce09fc118850f84ca49e41238191117d0df603f87310b49076e0e185550ade162c41a879900fe0764332850e83b315542b7858b106a45243cc807f07a6366413e899123d2182c32586ab172a278412741c380b20bc451b802c832b182c8a491570d5645241dd94bf22ae39243ed85df0c9617f202cc19503860df45c08b4d05aa0164530419583860df4872816b02a23b1c0ec948d078a07f4178802d0aaa065465483e905c60dac96981db00ce09fc014826524f239c412381910daa4a5c66241958b0a06540f6954886fb07640e1945306fa15545308b4d0a962e3474f924b16ee2e1c2cac1a1095a16522a5c3b911f220bc0f3883317264514a3d865286fb07640e1807f0a2a065c2aa884b1bda21b4aa4837d106620d4654881f22923a7ca3d872b1b161adc6f5854b1ce9076603f8c1c838701fc178802d0d2e070c5938b4d16222e0427291450b1e06440ec8b931192194a0ecc4e503921b345bb41c38d2e1c7c2aa81c313ae2fe20e1c5550386076436785151b82552441a86ff1abd1c7e03f86970ada15545d38c5d0f52247c6e08c6718a620d436786ff86d61c7a366c3e905c624f2361d14509c91a5e178840d005906562b8819506be14546cf4659a28635fa0e3cc0722862fba07bc1c717d502c613f80f7018e02c22dcc0fd0ba5019e171863b00ce0c722a4c2630d9a1b1c0ed83a1010a026c32a44b38aca56242598490899f0f4c2dc44b38972021223bd62b106910fe224912087fb0b5463f430989660c240e087c2861340e481b90311ee20c2480243ef968639645a743998d2e2e0a14bc297010a133c361426d876e155c10441cd87320b9c0e682c482df04041f781ff04f20f0c21f80d926c60ff2098c2790786536a03fc2f1045600b60169409002a030c016807f0b2e04c40b7945304d90dd61888b1284db0ef45938b9304da2c420b7c4770aaa0dd4593816f1622144c1ce85488ca74a145bb45499712450c5b844779d8e15541bac4710a1a05bc59341318b2e0dd4593813107c20b8c2a48797106620bc5c684771d3e0544ac78b1082632c9c09891450aaa20cc0b7882f0a2611c432c8653162119669258b868a9345149f092c914c511c62d98b2282df0f6ca4481a116ed04c694288d914b103fe36385e108d103e62b280ff01f2091446f802880ff030c302802d002a030c1de807f28b251ec17183750a2a0ef409884771d3e15242aa86d510da034c4188834826351ec17183e106ea0ef42aa886d106a39840988ba705c60dd4a8283e1077a07f4a79950701161522098cc6718de21b441a914912de30bc23891a280ff00b400a85972812013e629853718dd00b637f86590262030c3a1877b0d9e00b42aa82d30f1e144c3b7836b1d3e1eb41e1943102a205bc59e84a1114e5a54ac78657149a2c2c422807f009d1eb628982cf168e0e74580476f8186196437f8743005a) (ReplayFast.packedGroup 6 0x1d3c65441418a1a450c67340f78a1a33fa033cdb519e9018e2ab811b07a2018c119833680cb18f438d405f845600242aa805f00ca30ac5cb9461184e076c9748c310ade0f4c3d58737288a182c286856f172e1eac39b83bb0b1607a441a864b229203dc35c824e80cb017c004806700ca2f245e79461178a0ebc1bb882f10661d3cb228bc280cb019c2b8805f00ca155415482f1001206f42c283bb05120fd41e881410a16063c15289b719fe09a436a83770616144c67b42a585e200240de82a90aaa019402f8067051214340a0418f85e200240de82a90aaa019402f80670512063c0a042898ae20024a308cf519de1eac1ff8e7f2c361b540c8837726fa4a14672423d9cfe081636a830a80cf017c032806703be29a2033c05f00ca155415482f1001206f4033814103be063a0cdc3bb0f324524ab08208831f1434557414187a20eec2b881f90b16522ca4488350f3239240cd80d080cf017c004806728c202a62868cee80cf0eec2b8805f00ca15542c588350f324524104872b02a21adc0ef88a1155602a473a8aa880bf08ac0a08b950282019c2aa818f040a017c11e817c80bf00241bb83b7045620d43cc9149052a37cc07b872d0166054435b865700bd08f62b5944c840b063c1db814100ce01942aa822b25d20dfc547418f8282019c2aa822b031e08f441a8e2b18dd063e115814100ca077c546414180ce15541788009037a07e42b8858b106620d48a29149040a063c1dc91a30e5a177ca3082a507a21f642c782890fb61ab40a0832b05c222e2152c6570ae20a940e18bfa854b1a143a286a480bf575c190400b8ae2162c41a883303f25224a618e490fb6017c005418f8aaa019c0c742638ae2162c41a87992292092e4f0872c840b019c2aa82f1001206f40c78c0528c20cd45fc418f8ae20a942c540678456063c03381cd8a1a2e8a033c1cd031e142c11580090b0a1434a308c5900ce0b6c63483d309ca221439a82050a263182102c6d506ee31a4a30874d0a921b6c62741cd84c6063e0c7850d176d063e032818f039a28dc00483770a161554286824b040a13948a288850b1e0c5451585131b050c562b883d109ca221451b800906ee161418586d51cfe32fa102ca3705e200241bb83b70ae2142c0de85851af228441ef82690daa0814185c0990e9a0604a234269a52e3c343648e7e84972b8c57a84e50392092c56c41cda5d2063e03281cd031e00241bb850d1aee362c27281c90496359a0e6d4610011063e0ef850d15e501962aa81cd031e09a40328a37061603045e2430b8ae2162c41a91490f3220cc0fc811b0776364467782090e561cb405a86bd09860c16405864d0cba1f2c42b406584d207342b88555031e162c419914500120c141858bcf07be5b54b0d86d5032201940d08bc2861715c42c58833228a4a149718ca8860b09a40e685710aaa063c2c58835106600241bb811b060a0c2c171917107d24f8467a430b8ae2162c4199145250a33a2182c1cd023609a42b88555031e162c4199145250a515c9718ce484d307342b8818f29220b541348305146e2fec5fa892306130ee40f3430584d207342b88555031e162c16a949110664514004837717f24a141f18ca905c64f846054269839a15c42aa818f0b160b54a488833228a09a451b944f250a2faa134c3f1039a15c40c782d529222fe41de9404831f07340c782690a1a2f22134c11b04d21434a2b8cee84d3046c2868cef19fe450c1b38ce6831f063c1348a370587143460242698a1a0b545fa418f839a09a4a2b81cd04d228dc2aa94850f3220d43cb9145250a166c6c5818f1acd09a62aa94850f2e1e6408d826907e25434140c50d1aed09a641a811b00120ddc8a292850b36356c6bc824b85c623f20e6c117039a28dc12582638456095e2868c66839b045c0e6424b8456092c5cb8ba7146e0b545cf424b8456073451b824b292215bca2b8c6e849728dc0edc22b185d0766310949c839b08ac7e84131ac36000ca6540fd9c1620bc5e440f7a2ae468c5cb40c185aa2eaa058c1a11041029635b972880ff0b8cacc88c700b3080c42f40218b0a00843ab400980120bc401680ed00b200241e182f1005a09e4a05800905e200b402c94370b0a1a5c3ab800905e200b402c827901b201fc6cd856901ee095c45785330c2d01fe00482f1005a01641e1827901b20a8c32b8697009e01fc593867916ee2bfc59e83ad2a0209f202cc00905e200b4076807f05e200b4004840d009e02c443080591d8e1554238850d105e20cc8a2860901824a145984059801202c4178802d10c2103402783c300fe029407e8131160e016452c4131809e002405882f1005a218403f83c3081a029407e856d0f3d03f62aa8b29149e2c742018afc81832ca41618b1c81630bc40168009081a013c03f913b164e2e04530811b162102963048b0923021e8a02cc11b0cf1013e00482f1005a013c28a8721078601fc02c82e322c63a5c73d88c91ce2221c393405985e200b4004804f00b244ec05240598e420fc48b083c301b2016490286b2814b01fc00481b50a2a0bc4016840d009e1c841f89161078609e405880b301be17fc34880a5032e38fc81e903526c61be438187110f0d02962aa886d106a1e640529377123e2e72058c3f1078609e490282a30bee0a7435993630cd60c142e981cd0496)))) (q (q (ReplayFast.packedGroup 6 0x52fc39588a90bbe12d418241fb82860b740bc80e303fe07ec2568367178d07ee0108bc101c603045e283b50a560de43a981fb014a2f1a128c2511c61050e0a1941502f107ee29583e503f502962aa856d0a261bd4052858682870b740bc814306e6038c0ff94c5073a0c2a1b9c4ad01c60b540ff8bf306cf1604416867f0946131c9444339aa5600520a1c0e305ba15b4a47855505aa16344198835110a452411491a303520fac35b88f30532050a16ec179034e0b745349415034e2ad40108aa701c607d40d483eb0a560dc4479862f02850cbe18b8abc83eb0e740fa831515ad07d610281f5062e2b8216ec179282a069c07182dd14e20cae1ce8ae1062b0b8418b42dd8042038c0d3817905ba1604a959153002a08141678ab886171adc00382990b0219fc1c742dd8aaa159453c8ad305ba0c2618b893485bb14ac41a81f511522b7c2a2915283eb20cc41f88850fda396406d8ae882f308ac0718565034e14ac434837909ba05e4215832f03e90b5e24e816903dd0a660bc842b0ff9071e29580990c21038e290856d05ae31ec0d381c705ae0b7418583f30b060c2405c94910a160c541bc874923e6452c7eb80ad01c60a6402081f4862b37446bb430b8a8e2b8a16ec22b05ae071c16e8dd119f90b761678dd11a59071e18482d7061608ac00a81c705ba0f9418a83e50b0247cc0c895b10656339c16f8e5924ca58ec444432b8ade524ca4794910f2e12b428588851cb2358c0fd8d66862b33fc2b6948f292212b42858d8b03f6360a16ec0150766155c6bc8d1d19de15b41ee827729261e743cb82dd05be22146ad873503520fac1b8904c838f08ac00a830903ee0b5c0d38abf038e2aba185c2d706160c5416a82d3199d0c5618582d7034e2afc1678aae86170b5c010830b062a0b5466e8205294e339a18ac2d519fd0c2e16b81a700422bd45668205294e2b62184c2d7176d0bbe010882f106620d444287992c660bbc72c8ac705aa335a177d63315a6391c67142d784560a9600a824f9c4a20ba119c3cf07a62f72114cbfb1cb22faa102ce59227a036a0fdc64503f5071ead88af515b216b438a419f87921d14177419d8a1a0b5a0a0c2cf175503f64a88bda817703e425440a9840212ec487405f8342137a010c14101fa02ec178805f008a02a40108015059e104462e4141817602a401082f10012017c00a8045028208a428682cf18b105061788009059e317c09f90e7173d03f605d802105e2017c00a96d6817702a401082f100be00540228009282a165c114825721ce2e9c09f8c6e81530084178805f002a12c401082f100be00540049415185d008600490e70aaa0bc402f8045001202a401080bb01fa14340a08229059e2fd20a0c2f100be1434289804500120ddc2b683bb04520f6c0de82b722ae1adc1678d6f0c5a35da07ec0bb004202a4178805f008a0f6c2b694890b1606444648315059e104415240f795d654fc57940bb80124a9c010c0a905e2017c0228009037a03dc07e8327028202ec2868021059e00241148bf480430bc402f850d0a2601141ed856d001206f41dd82b722ae1adc167800904520ddc6bb8d6f2b8a026401040bb8ada0b3c05d8bfb077203460f4865b038502ee2b6858b106a45243cc883307b652240ce94c301d609dc1dd8d9101a202ec8ab86b90015063e1ed9489033a530c075830b01a5050607b80a905e2017c0228009028208a428682d1059e2b8a0a0ca7b086d03f6178805f008a02a407b80fd0a1a002411482cf049d03f61ed948903420b3c6b0813f17d503de054800900be03dc07e850b0a261434a0a83bd05e20024171864700be01140a08c0505e200241de82e30c8e017c02283db06ee15b41b3819f1b0505065798309180903f61f082e3077a0bc402283db00120ddc2b68a7b2912162c0c88833106a172c50793e101fa13a453c40fd9ee61bdc4698ffe81ef0024a0a82f100be03dc28685130a1602a40048377008a08a41ed856d0012071c1848d81033e2bca07bc009282a0bc402f804507b6063a054c2f100be01141ed800906ee0504054833918fd02a60a082f100be01141ed800906ee15b407e82330a26143405483af0452142c0de858501ee33dc1958bc9136e081413440a98466050407e8009045202a2119c14101fa0bc402f804507b600241bb856d0b1608cc4718810846720d441982e3178a33d420584e881fb0b8c0048377077a191c11980fd105e03dc1b38bc884670f841de82e3106620d49f084e9179d0506178805f008a0f6c00483770ada06f40a0823308ce1d14ad683730a2614340548cf717920ebcae282b710b90dce1ed94c301ca5702119c2f100be011400482330452143467e423387b652240d08ce882830bc402f804500120dcc033822907b6050411988e319d50dce004941505e2017c022800904520f6c1198ce8849f093c6ad4141828203da195c0a9155e046c5e440d18776034218ac3db0ada29eca4481a112625be2185c6d700150c2630e92c885c30af441a42b790f222048a2876d043e03468a281f9044208d406842a5906645149428d5e80bf0024114805e8513093c6ad89f715aa0c246b0424f87ae450c0d082b71af108ce8a181a101ee52220edc3d1031f52240d08ca880bf017c873800880470f441d585710b1600940c780231065063e1d585710b16) (q (ReplayFast.packedGroup 6 0xe3e0718003006e018c07582ef2b82520c574802115920edc2ab9677027a2b8c19ec39d15c10bbeae09483150a5244a4784ad18ae14341ce8c5881d700dc6798063006e000c075857115ce5244a4784ad03eb35c4286839d1aed03ae01b80e318b9018e5d98037806e018c08d80ea832b30849718c2480c703ac01b8557000600841c795c100c62ad45538287032a2abc9bb80b323fa0cf4556406380c631da0cac5710f2e1e648a28885106a163c1e28e6a80c7008454a85712b820fcc0ca806306b2092c4da41958d0e129c163887d0fde57040fa819507d2526a031c06309ca59141778ad887e75704551438f80062a82075c003018f038c7e840378182299c001c003006e03ac063434b85be577494241c790f207ec0f440c7871e038c0018037018e0d2ca4181c7077a0f961ef8557057a22243d188351cfe087c1e2c4ff0b150ef618a8d72871f038c0018037018e0d2ca41802117c22f145fd83b1038e155409e8bf286972e7c0e38263862a315a09ec51301a103ae34196810fde14ac3a284570c7e52a435040c7806e570401b800301d604f406381c7075a155c07188170aca098c1a588a726ee02cc24b865709421cb21a5c4c1077a06f4010834b0a260e3a1dec2cf19f50e3e2b8838e8697155c6a589ef0a261072131c0e3102e098c1de8d2884c7030c1de8ccd0696098a1dec0c3067b1dd418b40c7806e000c19e8099084214a48fe9289090a11f406386990fde065219ec0eb027a038c40b80210fba0cf41de83c5059e2f1a1e2c5130aaa238a1dec571177e2f5c289855501a10cf65e782cf17b904f6075813c84e7038cb66413d81c612c2075c037000604e409b808f04e6210a002c0eb000900de09e8003067a00dc1d0c51306ff0e746b842dd8a2635cc8a18d58806f000c16e833d0aae15c42c5883522921e6401085650fba00dc6c8413187be08d4098436386e206ac0f8433d827a2fe216ec0e3027a3172125c3ad049504f65dd813d0006144c1ce8cb88497208427f88ea847b0b3c5cc41c98a26318a09ec0d30aaa04f20cac5292c0e10d4043413d8ae2162c41a883f0fda0f141f240d381c63072001c1c9195a14340e482dd0ae21dfc010858b106a1e648a480031a7e2fd467783b30495000e0e4823d05ba15c43bf858b106a1e64419888503f2008409e963319b209b41db81550006030c13b83db2b821de4a3480d3066e0652001c02103920b742b8877f0b1620d43cc883301c6000c0ef8d44827b00845f095c1027a2fea16ec0e300420e8211ec1c901c635dc286877f00420e846bb85710b1620d43cc802117f258cc6a141fba28a22140f5ca2b2c3507260fd81eb067a0b740e4823d18f60a1eb1987991b8908f62ab83d100423374ae08ce3047a030c28688e2847b008466e95c119c60eb41e882870a32336c04c894f06b2008467185710b0a1eac11e4287875a155c1e885710042203c2c5835910661d3cb228cd683930b740e4828704c60d8c2724063859e018a1a5c5712ce6139439a91450695018e1d680db00c61f92143d6772b8232fa131c3ad0aae0f442b881f9101e162c41988350f32082410582f3050d072616e802104c657046a88367039213940348d3684c714341d6855704c502c61ad80b086cf0b3c06142dd85ba2f242a9802117825704286837e85bb2edc41782dd075620cc41f83bd0fda52e406d835906cd0d8e8a2888506c50cf60f58bbb03f60cf42868cbc87cb008464e433d875a155c1e88571101e52242c58359032220d43cc9341041109661f891e3059a1b5412c833c83d7038c010830503d607341f2967718560fcc1678c3887e7009c128c687094e21f432280992c2a1a8c246813483d7038cae081eb04a10f962868c44860b038c1be8305079359dc63343c58ca22eea14ac099027107ee0fd95c1052a1dfc28580e300420e842b8858b106a1e641e283c92c6635da1e4c0211a850f1614a8bf887432e7c1b9cc432cee316214ac1fb0a160a541b995c107410ef641a883f22921fb406d82cf1db22fbca278bd887430f442b88bbb071f155c40787770b150dce0fd82952b82038c28583051c1620d43cc963318310c160718ba6852b142c14a8571060a0b760108bae852b038c01095c1189107ee28580e300420b743bf94830b1620cc41a88850f321de400181fb28d219bc09e83b30c6602ccb40818f8e2e125a09ecdb717e9000e8a2877f022e00846218d3f17c233644ec94cb2c3609b414a83b7027a057c0018277066e063a16ec50b05ba07ac2b883730a160b740f5855506ff0f442b883a90b160094419835906b60d9a0f5c0e303d60dfc1c78e2b0eee26d21c7d67718d10dfe0718b9485bb142c07182510ae20b74182c55706090b761e8857100422f8c5e08be90aa627541d5874f11c6009416e883286e7155c2c588350f320dca182c58b106a1e64182437d804231221b9ca210c650d9e5de81410b8e2ec2182ca2126ed0b7606183592c8a2f7a128c021182107ee5cf963318b1038e071814302c707fc2c1882d07e6058c1f98299024d05e616f835b24c9050e290817901c6008416e814303f60c14256833906ce0de43a9825086cf0e74676952b05a63332182c179282a0c12185d6171d4e209a182c1fb0aae15b416e858d106a45243cc883303ee050c0718565004214ac3ee8d91016a) (ReplayFast.packedGroup 6 0x3e0338833228a00c42b680692b8203940074069800600c40338835229202e4071802118860ec412785550e56316435b86bb02ea0c943a2852b09e2315c753851321c640a4120824880cf20cc8a280310172038c0638c5d250a1ec49718d5e806300c4419811500c602e40348aab000620bc6fa8cef064a33b2018c1150172038c0348c2719ea0f7c0318aab2906000c8a2888506460884b0d9469199603940c8866f0ee2129c0188066822b01a405c8cf280d30084071800300c602e4a418069022a065410882190aaa0c94131852b02ea15a40fe858b05ba07ec11e887907721b4c39686b70cae13bc8e88545042619fc251807106c5098e6b98555045f12b42c64219800602e4034802101c6018c08a8195105e520c10885690b0a15546bc82890b1a162c1b884ad0a1635bc4a996a703f621e436986b70e9a086436a95d31a39086632283710e9a02f434691f10115084662185550b1a12b462b832503b7093c62c4195822a520c4198835228a22140ca81db03f20c8ca65961b1cfe51a4073860b0aa2155428087de83b720d48a48833110a15a462185551db2468c62c86b702ea14ac19284ef09e2315c25a85450972105421484ad1fda0dc40ed842f030a128a0edc5131072201c419881f0a0a4d242324195906a45244199145022a520c2b48c5f1a8a0c8c2aa8ed92346348c6bc86b702ea14ac27784f1053212e4214809b0bad0456a418a8515d2155408a88791102451444287e305dd04562aa8ac907621d04192813d15c101a608a80c701c602e4a418021032a350c6bf83b10aaa16342c584ad0a1635c405c855500c6000c071882f228635dc6af817506ca581c8fe9327251221e42a286cb231201a45764195822a031c07180b9290600844198835228a45241918d7f1a86286c2d483b10aaa3b642568d7706ca35c208ac0e318ba02e610c800303b605d405c8569032a0b4c1318114832b076c1178219098202e400180e30aaa06542b6817d0b1a144c13e8210832b02e4071822f0042308c10c883f0fda0b4c06d8194845f098c10c800303b605d405c8569066a0b4c08ac22f064a15c429585550e0e26442c686b7095a13bc14c811519990cd60718c310ade15542c684ad185e09f61928c2884c720fc3f68835229220cc10c806301c6098c7e8421980c602e454841db81c602e40ed8219066a15c4010855505a6163425683850f46452463f827d0cae0d9c76c8c7a86cf030c66d83578c8a4d0a1a3c02119c10cd64178c2a8433076c05c80e3106620d441f91490fda0864131c3af0aaa1cac13e8657228a15c41e8822100420ebc09194b90172000c2b484911d4e3634833422f817231fa10cc835229200846118ed91855076e05c8063155e20bc0108e25154d02e616a80b8818f018c55040b9818e000c0318219037a08bc54e80b90e8a0c942bf95c10d064a4c25180771c5d02e603180c70432000c2aa81bd045e2a7429580e30172144c0ed92e310d1086606385710756018c00180e30432098c2958555027a02e41928a9a817305d45779289264e581c8fe89530be646242a280b884c7018c06381bd153a08be12783348433018c55142118afe15a42568c6718c605d40549289264e47f4b0282130d12080e21a84a28337243c97495c10e8a5a7c3589292818f018c06341158d0e175a075c3d3004902e62eb8aec80c7000c6d4838b1f52059410880d71c2a50cc481828d068d003e1ab82208007100c07580630006038c010836704c6003c2b280b90afe1a0c25180770336570c08a91d11c42080c32f821929cd066e341857f094601dc2b280a923424c540908623085610e424984910a52380c32f822e8173100c071800300c603ac1b3802104c6003c07282bd0f46532c1ce83bc801f00843ee80e50336102c3a292e9001e5a7cae183f3031a02e2131c373073a098a1b3c40301d6018c00180e5020a0d9c2b8840d0aca03e4054827304420af43d1440d80421034208840a881b039401087dd033502e67eb901702c202e20cdc55703ee00841ef94cb29861e8c8a28799229236440cd963319de59a4aed872c8337066c69f440b9af259dc6a2440381d6018c00180e3004233cc62e8d430ae259dc6bb840315ce523c256837e8807159407c823d015219646af43f38ae234fc06183ff29a509ce1ef83db1a4502e657180b919dd050606196331a3903ae5d9806384e6018c0a0811b01d62a42139c14100c615c400180e507a21b0c11041418282038c606414181c65b4c075c063000603ac2b880e507a208843d191450fca0504328802118e503ae075827286cf038c07584b0855f59dc61c423d834a23ca0a0c557092903ae082800280c7018c07580c114d103ae16a8a6680c7000c072802100c615c41e882210f4645148a487e501d608f497482af02821fec1588ed917b10abe0108367178108f62b880e507a208843d3888d228a1f943d1914903f20084082823d17822f3c5df83a9148e51a4157878d0aaa0bd4395423d859e2eb207eced917dd03ae001810501f9018e0718b970006041411e40378dba11a2001c063006e038c07595c12906000c6138cf5004233642ab967719de0f1615e838f91121e8c41a82ef83d6162a001c0e3006e03acae0948300c6155c00182ef071e5214a48948f0f2e12b48a288850a1a07ac6b9839d1af1))) (q (ReplayFast.packedGroup 6 0x1284071859122ae132c0304211818659dc696420387a215c40ce8557000616343ba82b51939072600181ab00361304b5d865707a206741d685710aae07dc0de94bf098a21e415b8227228a1f6c11082ad191d00961e883ad0ae2155c0128359042101962bf852b00c9003e071800f0fc103e606196771a5d02562bf80d90aca5aec0548e210cc603e405f84a90d1e09ac483839b2c91006e001819b000602540ce81c900363164001837306ee1094417401b800602540e480d923fa006c62e41c9800602540e48333040615b40ce8245044608740ce420380060724199819d012a15b412283c918ce318c62485190405091615780c28393067400180d9012a47f4b5d801b0cae15b42ab969511021f8c0e4817c84830f0c323422785e60bd49fc4223833a000c6248203073a095a10ed677073a319a10cc66f133d08561d988352ce220fa108c55703ba2314a4442098eea05f2101c3cf01e1079e2b7855704dd071e1dd8268837715b462f8c4b102e03c200dc6692d76006a0cec003033a06ae33496bb0665069606288d4833b000c89d8bba80cb0dc437188cd0d121a3c1118ffd00c9066e06c933c80ff0da403f419587d251d20c6c57309a1002e2c0800a82eb156ca3f415faa56089a0aac50b08a102a62b280a8828b0f441394115877e3f9a07bc0c31a11034e14280d2809f06f4027402d85e200b2022c2f100890316062827a81c70f3c47140b987aa0cea005c1ff0705000e07b80e30006002c06980b9073a56b467c40b9817203dc071800b01a60e742b88557078a33ea07bc0e3062a002a071c00b00063ae406994151799034e00580d3073a000c1bc800b01a602e475c80e301ee54fc10a86b70d8a1b54ad687530aaa468c43c9145110a236473f829717b903de00183790016034c2948eb9022a03dc60541158042000c0058eb901722f9c1d880d30aaa4a241b28657038d038e071800300163ae453340f787ce1d2420f40e380060de400580d30a52026446781f302d210848fe847d00f60912069c003282a000c00580d307ce0de429587490c2e1b2c29c40d38172034c65c83b70aae15c409e8cc481a7000c0058eb9177502e605c80d2819703e4275406990f252fa005c003282a002c67e80690173505400140698016093c1a34049a28a140cb0d400b8016000c010837900d20f042c480e300921d4ca00908927c641d42aa83b9197e326417d872b194a586443c40498092038c005800300d216241e083790aaa28e46c580b90ad2464406584ad227236040b28531051a084c0f991430356359a071c00b01c63062024c00b00922a72034c00b0092000c071802101ee04542b8814500d2524ca478797095a451446c8753298a36f435b86572a7e58e46924069828a155403495ad180d01a61dc892d0ea60de405c84ad17fa01a4ae241458ae23014a4994910f2e45140fd88d91b16515c69641158aaa31145d18c67292653143cc86b72b5a20d4a9f82db0b1a12b40a240f795122bcc56683b10aaa03dcad6876681ef2bcc2b88379027a2bac07b8069842a1adc36a81ba8017002c03480032a7e14c43a9802106f219143db85fb0d6e154c1fa81bd07721cac43f881b0aa6143425b91012266438c97e84d280d305540018069009200842c481150772093c4f481e71aad0456001811500422b420aac00300d205d408ac3c10ad244e40a8819c816f0de41f188d080d302dc034824f0ae200845f3850d292101a60108049016e2b441d88a770a1a01a205bc0e300423124b3b8ba680d3154c0b081dc80bf02dc5cd400b8a1a000c02480e30042002c1e080690b4e1d4c31283e127c6017c1bc8553096e0454417908920ea20d417d82f92b4d04562c48553018620bc53d8833189655ec620405f8b12093c5408ad300be2b1a034c00b000616240108c9d00d236dc6c2406981c6000c024800b0042327408a84ad00d104562c4855306321da205bca811d36312a005c049022a154c07180210ada20bc4198835228a1e648a4818d076e5244b19826d04162a04565815502be04f405b9285297e455c35c8767158e0a2ca27800b07b6030a0c6c82f106a452402480e300420cc4127882f10664514942855314da245c5ef83b914f6079c061944f17d1045612781948093000ca0a800328a6084410183b10336000c0718021058659dc2aa850b009201862898d80809302642b88379022a01840f98151032206940c6804904121e5c8a2892f0439084607182570335080e010819b0a1a353a0eec57108ee162a0ddc7c50e55066e0019453000650540018305032a151c1d885710aaa066cb3b858b106a4524395872d1b161afc0e1419b980a15c46d941958006151c18285710aaa00841dc858b106a45240ee872d1aae070c35e8d4e82eb038c1be414584ba2e8208ac37900c214c404c96bd03e605140dd40eb849e35da05cc5710dd216a2034ce250a69019e2b780ea80c72bcc1698d2c8063319c1278c48801f07ec3f24003801e02e42aa80631556008466c80e3184e00c4001824f19de019c19282b119da16546724067817233cc007c0030062019c00780b900c6038c0348325022a37d44d5950c822b15b45708555018f144c2c540698ad207f40cd4067801e00c405c8063000615a44178ae71bea35dc2bf80a91ae205d48fe93272512084c36591890405) (q (ReplayFast.packedGroup 6 0x45149428ca88193145442a4017824e059420b811f002e0322093c62b024e0e441e3820f029e44e208fc58102e2059420b811f0fe1089628a87d3044908ce1f1868708025ac4234838b0b864e2a109c6451f8e108429384d908f601c410991fc845f0b4460642278f3218ca112c56d045d08860fc834a843f0ecc178823f258a566c3e79486834332a45d38e0f17cd04163438027020a120205cd285034207e41d4835b05be02e2104c1ed16fa080e25b881c8177241405480ba8337009c082825082df4a24600414186c20f3c3ec4135822a04d400a8141011a2daa0a0c16f004104d6b5a80e380ae023408a96ad1702093c21385810206129430f866f022a038c719930f026a267c1ce8b8e826b38cc0c896ad161a080c2b288e681c7093c046856d022a05041e78b11133e08545c7837502f90236071819b04121554046804f25d2030c1d18c10811b038c0cd8209009e14542b685550b1620cc8a2808d28a6087c62185bd1a890236071819b041214542b685550b1620d48a4879910664514027821f04422fa462587a91b7e52fc78785c91aa202cc32b80e519c656ec09a829301190886071819b041214542b685550b1620d48a48799009e14dc4258c4317363104a5f85e513c2308a10fc5150ada15542c58833228a013c83d8c108413066c19c408d9d4e02320cdc411076a038c2aa85150ada162c41a91490e5a195c029819a83d714542b6858b107e1fb440087b883370ed42aa80e30a2a15b42c5883522921cac35b872d0cae16643c182f1022a16140cd813f0ea61aa4352863f135a19bc28a856d0b1620cc442853710961ccc4128b9d17461b545cc8ffd013504fe2cc813f033f14542b6858b107e1fb42cc884b0e5e2e7a0cdd6ad0aaa038c28a856d0b1620fc3f685990f0654ac0cd8bfb046625820cdc72f0f0904fe5fd87a11751038e08a800901c6066c09f95ad16d904fe08a80e328a615540cd8009160a22f42b6813f05b20a0c5a08b1b027a03445b2850d073a2d9a09fc11501c6514c004819b117a2c142aa856d0e3a030c8a18b6107c217941b7945916820e2409f813d27c214340f5419b81c656b4071849b022a038ca29824f0412066c5898b8f06220b84705419b822a00240719453049e17241da8555033e03440fd879710f21cb44f0819a833f038ca2981151602067c5a44209822a00240719453049e1d4c2e482090ada2bf45948b1916462c5c3fa821d0e6e19bc15e892b106a0c74705421d83ee222444284f484135ab407141eb96ca21e41b28b6681c704540718009165d038e20880e28203045458c83cf0439038e08081150ada038c5c18b1f0aaa0ed41278b7d03d65b845a2813d01a22dec0fd887906c907ae08a80e31612093c5be8101163e2e0c0cfc56d07c9038e080811503d6038c59e8555075204542b68167033e04f406881fb0fca21e4b8796951322195c17a8909166a19bc49940d18aaa15b4068419f855604545954167822a2c52071c11501c62d7cb70864081c7093c2aa8115033e038c5ac84a102ce5a52071c55507520454b7082090942038c16783650a262d1a104c1152da22cfa0cfc1151632067c2e741eb820215b408a824f03d62ca45898b8f062208220f5c56d07a6087410f82152ce605f40f596370495087e08a8afe843b093c2b6811515fa2c8c10a817d073a0c720f7c115059e2c020cfc115001217220cdc115104505065af899f1605040602b81150012066c2848101057e378c09c8137044a14f40c88041016603640a082032d4e02341478eb4833707bc08a80090336067a0f7c115129208740f78b83059e2d7a0f7c949043a045410f8b0916aa07dcb5c81ee843f252410e82cf022a5ae40c0421d822a2d145a78205113d080e5848b1302f22c1a0f7cb6f0b5a0e620f3d14316ed07960fd964506b2019a011d14303f6019c0118680833b093c5be419b8e8a199c079418196aa2d7c1028b5282832d3c5a2817916850456001819d000a0efc1bc83fb07220e4c1e580d9053a0a8c08a85710282595409b80e5296e08820a0d425000504560018005077e0de41fd839301b20a8c32b8547282a507c08a819d297e21e44428c6f00d33964629402583de07cc0478086800b000c0cd8004803709e42b885570b1a20d442381e6800b009400d8571033a155c00180d3022e01a40d580050502162a01ac0c32cee3472002c3bb0ae207dc4198835228a1e640a0958f1b7e0f6c01a8235043e0014110406980060364012819d003647f40d580952d76195c6bf852b0ae2155c034818105ba162a034c57100c201a20e4d145110a00cca65889d28d101861b8806083030f7c4198835228a2214110946901ca19bcb4087ef115101861ef9145110a00cc110946910fa226a012c0030336006c0e48061033a14c404c80250876000c0d585710aae034c08b8203095e204c42c886b0a1a0f441d681bd03020adc8ab96950bbe16c20c0c531013206ac06c83d12ce6225c6b383710302455cb4a86b70d7e195c978865d092e4dc4a3486490a7e108c6c5808b0ba20792030c1c9000606ac06c801b07a206742b88061043a15fc11383ff0442039425284a9026a1a3c0478438844f000c0d5819d037a360451c822387a2155c28983170eea107210ecd8b0de659dc08e8d5680c3067400d8003035607241088557114e) (ReplayFast.packedGroup 6 0x45143cc9149106620bc6fa8097228602a432390a505c636aa054c00911b24514419882f0f461e648a48df5012e450c01083c31ace0b4c2748d771e12301204bc009004200146c58d8502f6366c29484212c0e025c605407f806601140048021000a2bec8a18add05c601fc1208af280ff001457d8049905e0cb44194033815201fc08083df0186450c68b80e71a5a15546f68b5d06e214ac1268bdb034615541ef85711b2e1634419883503f60124019963b23b643e2073c3df0ae207e42a9850d096e5b54a6191e920861b640738550823f030c5aa83131a390476061824f17b1040603f80f5800a34ca03fc555015223643d3888d01ea51a40748f0d0f4629ec37484ad00fe040428a8170820319c433980d3049a1b5c8a481011a921ef41b24101a2920f6c0fc83b50e561efc724807480ff29ec46c87a7111a51a4338867301d23c348a288330f46452403f882f0a2a2e3203fc0d3105e1b5c6a78a39076a01fa07ac0a911b2451441980051aae03d42ab85531816362c1268b93123a36142df87f681eb23643d18799000a29ec37484ad1b0a03ac8fe80b30a2a18cc5c9824d181503ae002850d1b1502a65618ad10152450c2aa83b5049e212c0b88add15e6000c1b891af14ee003c57383e10162144c05dc39d15dd02c61ed857103f2162c41294c310660ae4485400f8aaa003a054c00515f501fe395872d00eb1afc03a40598e8a03d201ec12714ad001601b8005001200f4390802107e2458402c827923424c5434a83770dc21bb437b94c902420b348db956503e501661e1836900b201fc171902b2b321d8a002c00503be00f2002c0a9000a00f4058800316d605dcb088c488163001456880a9007a02c45f3811b27a63122058c03d10064c54971814729e502a6002814f1a8500f60028015007a04540168c49007a0454016800501861814031c11516d5016e16a8c22807b00f40278062807b001401e801502ca0014061803d05a60014061803d00b6018c016913b14ee0474286851315e60ca45774063807a001448680c280b700840018914807b00140618015029e00f408a802d188618145b1403d800a053c01e804f1a8500f60028015029e155462e80050186053c01e8a7b1702016c6a1403d829e2b9a002c037000a166401e96b5000a1664031822b000a018c05d814f23be1c8405485650016101424980df10d102a61898c0480c700142cc803d800a00f405d87a1174d00f60028599029e02ec5fc4005807a3744002822b0079001601e96b500c600143ad800514c1018e002814f1701001601e8dd1007a00140314095879a0852002c163012a053c0028003049e4f4c57982d30421025612780bb02c63012031c03d029e058c075403d806e00f40ef8115023e02ec127810100c61dd418b863680c7077c08a80bb161a2c0c04a81ee807b047c05d803d25c6018c593856d075202c4583811b14b1018e01e931523421bb497186950afe047c178800304f2018c0188c53053202a4090825880c700f498a86dd0dc21b54971811f01760bc4031811b0341018e2b683a90162000c12780bb14de2b6445687c704462b5a01ec11f0176018c5938a6105a600f2031c06302cb1d645464065873a318a031c0bb00c60b4c08d8bda80c715b41d480b1049e05943ba831700c62b740328aee82cb02ec53b411f806e053c08f81151701047e0a780bb049e15fc08f83f123424c5434a92e30daa1bb40b28b1f18b2000c14c80a904f20484ad1416597f205946af411f829e02ec0758c5d0aaa2fe45738d21074229ea05dc11f0822047cb5a811f01ae02ec0b6411f823e374489d811f029e584443440e18aaa15b41d483610a2a21b4a7980e10fb220d40a883810f9a4524180872d047e5a1a08fc037023e44ec1228a8d05aa30ba122c003023e1e84122416d823e0bc4127913b0062000c3d08b8c823f047c06b816d017715fc04a8411017505b60a7811f022a16140f685550ada0bc42c58835229215a406b81fd00a605b432b91552049088652d831315c5047e08f8dd10442053cb08825f10d108860a7811f1ba203aa00bc0170005047e0a7856d023e0934128931525d24b8c36a8b8104423172128c14f006e2e045738c5d1a421454266424da35e000a125d13b0005047e0a7855505e216142b68249049607b42c58833228a093497492e3023e00c2126c14f0f6200de3a280368497053c00196e101d509261278ae2831705240c5424594c20b545a6416d8926186c48740fb81f605b4129414fa8ae053a110c53b1951053e0a781bd005a088400a80c30aaa56b41d18c4884430914b568220848b053c12280150aaa56b42cc886d10661f442c184c90e92558c3ea86d517b60cfc6544245829e06f401682210186145409384cd182108860a7855510da20cc3e887492b5a0f9c1228c3d0afe51f439f822119510916436947d023d088636a833e82e315545b58a61076a05c20a7c24d029d05c65b58b27049e1ba446c8b8d095a1e8c2928b86829f053c2af80032b5a2d740a780150006008445e95ad169a2c440b896ad14c105c60fb82772b5a524c3cb93eb0e92558c5bb414f8e9251f400180212b5a05c45b580032b5a2c9c00195ad169a0ed41ed95ad029d05c60018b5c82cb4a14b1b9426829f09dc1108b76824f181454040378d0600dc949411f9066))))) (q (q (q (ReplayFast.packedGroup 6 0x377408a802d025a023426083bb0aaa0f6c0fc811500d2003c8a48e49083a0d942898b64801f0eec2aa8115228601a40078b7722922e041f0836f06ca02c42898b86825b023408a802d16d60454093d6771719018e01a80311bba0454016808d00c60ed42aa811500d22c44063d1492836014a01ac031011a00d2052c0051b1500d62aa8031074600d202fc0051aad00d608a8005172500ce06b91fc806300c40198c0e806300cc052802d006200d40638b95024e00140968b150b32145402f8c22825b1d4c2b380a31f2a2c540408c16824f049c2b78555149e2a0499f87a90f322a2441a839d0b16147c5434127800a2a3c5948c4b267e0c4c3cc8c69106a0e7448e8c64818f1554052802d0066031c093812d05a603e2096ca4f1502369c5424127805a00145948c4b18be205c71140c7806a00cc0638a6481f32c7c2cc8c42814b00d40198031000a000c05280f9024e19a4096866923a20de43a986a904e2593cac0412d818e0b4c15e9289106a37d462b4127806200cc01a80a501f20f742aa800314ca049c54285670bca2a1c541851310a1049e001866907ba15b40938a81251203c42898a86824f0f7410a831725122a1a07cc3dd0aaa000c054866901f20efc2b385e50ea610041c982a3016604046df87970f32221441a8e591bea20bc6b14101839a21445ce40f98ada031c1698c59105e1eac41a8e590091031e1698b9e809301245cf8849189902a62b68a65151220bc12787ab106a2a0472c83c309d22a0a052c003006a00cc0188005151e2ea41dd80a918d214ac1698c5f06f2159c3a980a518c902a60018033000a20bc286824f106a06ec62583792a1100d6019803500625b84117404983b6310a01ecb23049e2c6a01ac033000a2a3c01a8a4f005a2a0418c80310a6e1454541814106862a1201ac0330062001454783dd006a09345444035800600145478555078e20bc286824f106a5b5454091490db605cc1bb9415150650c442e8a84806700cc01e80350092155404b806910960af45814097818600145ee859916bd0126019803d006a012405488d90f4e22342b883db0e6e19c40748f0d0c161e8c8a4802d03f21b5c2aa8a7b109613e445e87df012e208a054c0050aaa29ec1d18374809300f401a80330152012205ac14114e102a62aa884b00d20af452640498aaa00b40028a6314f22b4c1da815703ba0e743274035807a00cc01880490152030c01a83df0aaa0ed40348045229237d41b282bd17ad00d6001800517ba00d41dd85670a561d4c1bc8d29014b12b405240a98092000c01e80330ae207e401883db11b203a43d191450f4e20cc4468df50152450c78687370db21b5c338855505a629ec27c87df012e19a49448bed0bca2fca04bd1490f320eec6df9157297e392404b40a991b245144198df50f46000c0028669057a05ba030c6692511012601e8555000600cc01880490cd24a2403082bd00d315c41c74061a28615542b88a6f14e6031c03088328093000c0028a790cd2001415e9289106a0c5c578403d806600c401e824d0092030c2b8806907be084c2aa83b51bda2d5c09e8b3e80d300146484049adc200c2022c3b50ae207e44198835110a07ec11a91490e6e1cd40f4872b0db21b5c32586bf0c3100f60198031227600f4109860511b245144198df500060b445a3403da276000c0108033006200f41098765008a18140018a53076a0342022c0050c0a298a01ac00517ba046c6914033806200cc02480690186011403f80a917b2046c01a80b5000606245ac81570ea6405a05ac3bf2286516468940a981860a1c08e407f800a03e45ee4069809200cc2aa803114f61434034802d11b21e8c3cc8555000a16141d185b3161a2d9c1699493041217945a440698aaa29ec37484ad11b21e8c3cc80690f4e22342b883db0e6e19bc28580030cd23bbc03f4097816a177c310407f85a6450c0748f0d0daa23643d1914917ea356c6b791570c8a0dc42734069800a301c6c1811b292635e42b38cfe809300cc02480c3157e59dc5354049806601a42aa8031009229d403f802d14be1664566407f94ea22d40de800322862b641b885e515c6003c11184a11322071c57586b72c150126019804900d315c4002876715ea29e401083c307fe20bc942883509d22b7a019c03300d20f7c03f85550496039c6f68b5880ff00c40198069049601fc0748f0d0daa23643d3888d1cb215541698a7b07462df42858fe3091e2dca03fc8d9228a20cc4174069800a01a4061824f1a5d01a6002824b0aaa5c6c53d4033806200cc125806901862afc3fc8a5480d30f7cb708003004215546f6803d049e297a019c00515ea092c0168a6306262b4a018c03300fe30f40188069174e025c0168b270b32312204bc5550aca001463783dd0ade25bc001852b00ca16346cb8097106a1b6c624884918a501962568064812f0eec2aa83dd0ade16348f58d97106a19cc33886d70f324524454820b22ae12d405a86bf03b101a62aa800518de30f41ee896f049a00b45938c4910da14541da883510722094b6a81e922921e2c33986710dae195c39592890d7e318c30084ad0102215c09682910cb900c6019800518de15bc63380970006092c5d3882f00621eac41a83c309d201a204bc02d107a2c9a03fca8d006700cc01080090786011403f88d90f46) (q (ReplayFast.packedGroup 6 0x141898d2e8027003c00b80570b02002c00a800514aa00c45ac847516aa060400996c280630a94007402d801e00c4016800b002a16645ed40d38016003c00a8599023900b6018802d001e005426480d301ea2444385800f0992002c00a801301c2343a07ac00f006213240de802d0ade002c00a85150aaa047c1e9880c81a7003c00280310992015c016856f0016005455d881501630d8428a87d88063002c5ae800f0062002c4a5800502862d7203ac00b001e0054581828716b100c60058b5d005a00c403a800f0016005405883d3040a2f6c68b8215010e0c5c69340b180163482049c00502862cfc16a8b5480eb002c00780151a5a0a1c5ed40318016003c00b8b5c805b03d4005c0310a2a024c005800f0aaa160401683dd0ade00542c591e9106a19bc8a484a90946043c2aa83b50e5a195c3a9869a801700c428a800b144a00b2005c031001e024c264802d001615bc00a88350f324cfc49b855505a201d2049c00f0b0200c4016801503fe024c06985650a2a02c4093c67f09520ed438b8126816315bc058817c81a700c4049802d001e00542aa886d016b20d441f87990fda4cfc397831317e902c641a883f0f321fb499f80d2812700c428a802d0ade05f40188569001e1604005802d07ba15bc00a81ff106620fc44287ed0e6e1cbc33780b5105a024c25484a3024e021421980b0824f1244944842b0289024e04980130fd102d605a802d0ade0f7441988850e6e19bc0078581094612a408780150aaa20d48a483b50e5a195c97640b5805a003c00a8031107e1fb43978033862635da005c00f0062002c26496ad0aaa00cc2c0802d07ba15bc00a85990a2a21b48f488350ea60c4c1da866f22920fdc53a933109520d94187400b806600c401683dd0ade003c00a800b016a109c375866f12322224446888f0f321f8c3f6933f11ba1cbc5fa40b5801600c4016856f001e00542cc85150169002e2aa800f0b0200cc01881ff002a00b42b783dd00ae1454093867f09525b842b4886d107e1fb43978aab04260ec40f480070cae002c06e8496824f06f41108555101900ce018800f002a00cc26496ad0b3229da019c031001e00542cc8033001e00c401683dd002a29dc213866f1232223c3f680d38e5e2fe2019c00f0062015c01680150aaa21b441f849915cd00c60698031001e07fc09387530b0220b433f84688063049c019812901a600b400780150062155c3a983dd0ade0a1c0968b4929220874a62850b1fc6110439a412d91e215bc142856700ea37d45c240318066003c0188015049e2c32093c033025200c4016856f001e0054093855511f22c440968835274a01d2096cdf50c19049e0938b108253034c018802d0ade003c00a96ad0aaa00cc5268129057a20d427e858a82532934b3b8a5e8067034c019800e81a704b41698031025a034c0078015161259dc5be82bd106a37d41ce8b7a81a704b41698031025a000c0078581005a00540ff8129028e1554069856f17f2286c03a8df506fd04a6018812d005a15540078015049e034c1ee856f17ea284403a858d028222243cc81291b7d05062c087370e6a396433786d51ab6128c8ed814080eb0ed41ee8833106a22148a487370e6a1cac39686730ce21b5c03a414183524d9a096c00f002a0014071800f002a00b4018812d07ba293452d9677042a36e409ec4fd14bd04b60078581002a07fc001812d027a05040a3c6690cfe4a243be95b3028b001c0054141822a003c00a8003027a14ac016820515ba525c0d48371047a043c3178760827b0454001802d001e0054102856f049e15542c083dd116a29d456c899f2ce608541f581a906e219bc33986710e6a163418b89d3094622ec36b84af15d610cc40985d500f904b608a8a7106560922043d497035208f40878109010e0a3447f4035822a29c41438ae28063003c2648031001e005c01a82d30ad216040ff8b81018719fc10995b30163001c00580dd11bd00d60078015049e00c400b82d316f900c601884c9001d00c60078057002e296c007801700ae00b400a824f14be081452c8013125100b6002802d001e16040188015076a0c4c2aa81ff0b3221b4603883522921cb432b9289000e21bc25d8c0b0cfe4744add804d032500c600784c9006200d40078015076a155401681ff0b0219fcad9886d106a4524109872d000e195c00580dd23a100d60078015005a0c4c2aa80051af21fac4324031805a003c00a80050ada14540a08d7e805b00c4002802d001e00541788585135900c600780310067252c0014031801e00540168031079e0b4c08a82f1000a1d9c53c8215061100c600780150006093c016800517f635e40188669000a4a241de4031800a35fa016c00f002a0014016824d0062038c0028924806300142648b82805b003c00a80050496093c5c7400f801e00c408a802d0162003c0188033006a02342cc8ba68067003c0188115005a00cc058c08d189100ce01880350066018e1da80530cae14540f44035801e059c0184033801e00c408a802d000a312c59485550b3207aca298ba8801f00c400780330aaa0f7c6f68115011a2d72019c00f018600c408a800516be15541da83131a5e00cc5ee815703ba0e7441d4033800a003c0618031022a2d7c1898d2f0ae2514c0a28d2306c21f6428f80331a51003e018803500c6) (ReplayFast.packedGroup 6 0x155402d8b0880c70054031800b000609e4033856f001e0fa41b8807507a601fc2aa817d1b3247a441986d50cde59140ca940d05922e54041c1070a8101fe0078bba80eb0054033852b06e2002c2b7800f0aaa162c4199645173e06a431782d680cf017c0338005134d019e00a805f00c7382c41a83710a5658ec841405f801e00145de405b801e002c115819e809300f45844023800a15b42cc8a6329222d3a00ac00b0aaa008c00a856f0b1620cc41a883f110a1e643f6804907664cfc31996331cb202cc5b9800303d258ec32b88a5231a356a024c00f0aaa00542b7858b106a452441988850046396407e402d801e02d45844023801e155400580150ade162c41a883f0f321fb401683b3267e18cca4396330166008c3ae81e92c76486c32b88a51692463444940238aaa00542b7858b005a008c20c8003001e155400a856f0b1620d401683b32292002c19381e922ae177c0e194a70091014e0ff83e904f20efc8c683a501be0334174810d0f1200a2027c3bf0b46382a022c361113100f61d4800f00ce0d8457f402d801e093c5db402380160db40014015801e00145de8287197d003e0078515001e008c06b9453002a15a4027913b23ae063c007804f002a001464f402380620054007804f182200b4005800f00460054027803d1bba00141558052807b003c6ee804500460054007804f000a351401e851f0426352a01ec015001e013c00280230782155401e4045805a002c007802305560054027804500b60114016800b001e008c1558015009e3774002805385aa338a022c00f002a013c608800f00463774002800f002a013c6a28d510782154c28d803daa92516469d402d8aaa0054007804f000a2b4c4258a8080470054007804f00be0114007804f189200560058053007a00b4005801501ae47f40824015802a003c01183d30ade02c2011c00b000a00b41558023002a30c416a8a8e807b002c016952b005a008c00a83a9001e0d840de8555007a15bc1e9953500ce19bc17286452e123d3a01ec0050079014ea95802d801e00b40318052805b0014007801507ea0d8401680530b0a1d5c03a80831f5252b48444075804600146374053801e00541b0856d0a2a014c1e987d880a7003c00a800515f6038416a8d02807b0c4c634402d801e00b42b7801507a602c2016c00f06260292011c00f0f420056016803d00a6005400785550046002c28a891110da20dc3ca8c13078215a47fd82371052498c0a883592b521272016c03d00a600540078313004600b429b830d189d014e00a80459bba003a01ec023068600b60078515005a003c00a8911195100ce1b785550ade162cb228832805b002c0078023002a15bc2aa858b106a45241da81e90cae15ec41991450b7a00b403f8c1c805b0dbc1da85550e561adc00783130782002c1f18569009e06f46338ffb27ca20a49f18a3d0dee216a011c00f0a2a002c011952b001e00b4011801500160aac01983b503d215542b7858b106a452439582130cae15a4027884b18ae12b424890a321523a9c271871105d6419a019c3b50626002c67780d12a563162016c00f0a2a0ed400a81e90cae014c54c4023801e145400a856f001e002c1da81e90cae15542c580231066207c488884b18ba07f4944800702261604719960d10de20b40c884b50a0e10bc25581d1085254bc06e82a71abd008e019800e802b002c0118921000a002c0078023062635e40468ae9076a15544368835106e084c8a487951ae61cac04080152a56317a00ac515032e00540644023800a331200ac2fd03a5003e005800f04960024043801500462d8c155891280470054043802304960024005809316c254ac8a18b1a802b003c1258023002a00b42aa800b010e0aac01e84ad040a093c03a8b72807b15bc2c682d5107e19d45a1402d808a003c2568087049600b404b830d0079025e1278015008a003c25680870046092c00291430b6601d61098b70808b1554011856f0b1a20cc4428555002a021c011824b00160aa40028e5907320c3458e83df008900f601e821316410056007824b002a01d404b402d810e092c016821316f5025e043834304962cca049c343010d00560058015010f092c59d407f878216ba01ec009007901d616a8b2a809708ac58d40318456002a011c24b000a2cf200bc3d31b2e1b6c6094015878e07f4085868704f20fa4307918504ce012c053829e801f003c08a8135011a2c9c007808d002a15a408a80d70016008c01881e701f60ebc8fe8b870a26155400b4031801e005408a800928a62d8c2aa83b5018e01a2011c00f011a00542b4811528a615540168ecb075e008c5c6402d801206745b140178016005c7154023801620bc00bc02310650056002800f022a004e0468b92801f092c528400b805a005c0de8013001e1604005801503fe145404b80d30aca049a00bc017005a003c2c081ff006219fc416875308d100c600b802d001e160400581ff0062051c0494031801e04d400b8013001600540028abb14d6295456283d3040a2ae40438215065d005e009802d00ea505400980170ada00b4007800b002a04741438d1d07a60814b398d13288a06a41b886d502be0d4a00bc00b00fd004e016800f0b0207fc2b480c3001e004c2648017001600542aa811f07520d84018851500cd00c6005800f002a))) (q (ReplayFast.packedGroup 6 0x2ca308005250a2b7c08d8d60800700540468031005a15bc00180330aae008c00a801310961454a48801a800700b401880330ade008c00180130b0a2d04a4981cf1b7a1e645b28657106a4a2400e8b668063004c007801500062c142aa800b005a212ca958b9a805b008c0018013001e00145698be916da338c0c394928047008c00180130062013c016850d0a262d9c1ce8b648063003c0098023002a002c2aa8003000a2fa4582884b0a6e19a45cd8bdf12ae014a011c0310776155c0fb80230006004c019803507a600f47b285151b82133c6cc81e9106620d432586d90dae08d48a4861322ad00f608d80130096002a01ac0310006004c5b18f651b820b8469f403380262a5200dc3391845000e00580030c4e00c400a800b000600cc01a91b10026006c08d8c108037000c009800b0552310c00d80e7095a34fc1ce8d3c806b00c40098035106620bc18b8acd073a2b2a01ac013006600c42ab8ac907a60eec2b680150016000c13c88851cb2511448c8ac70daa19bc1f4837103ca0654164940d01062a02019c031002a002c0018013000a2b4c6a2811b2362312a018c013001e2eba016c515009d008e00780050026002c5698be91a8a046c1158c4a802b3274009c015011a004c28a8023002a004c016839d0a2604545c3402d804659dc00a81151719008e0098515002a0454007808d162100560098015004600b40189677001614542898033006a01141ce8b4705aa36f401e8b7a808b002c2c28b4904fe36f40f6803d8cae1d4cb1c40358a2a155c0058035073a0af48d88069063900d62c28fe30c8a159c838821903d900ce28985150c1a1222018c02d00260054b3b8515027900b6011801500260ed4007800b0a2a2c44411887903f654ac57e4023802a004c01180050d25008e00780050a2a2c4a00ac003002a0de4031401580260054011856d0016000c13c802d0cd200c41e9899f2ce61cd433786d511761a943b990710c7218fc38087c92c9a01f41c382a105da17fa018c0030016004c289856d00620e741f291b118ad00c6001866900160d5c237402d805a155c289850d0ada002c01883d3040a046c10a858d00660e7403294a71ac900ce6b394a718cd00c628981f4805b144c2868003001e002c01683bf283e590c543839d015100b6001802d07a608144cf96730cde39ac45d86d5006219a483886a50c7218fc322870100fa2bac7fe8ad6806302ec579402d801e0cf401a40238006002c3138023002a004c289800b00060014016839d1ae6046c63291b11b0900b6011801500261434001800b000a35e408d8c69236203aa011c0150026144c0078005126a1d9a00ac0130a26000c00580150046189c001800f001600b4018806117e608145f6823d0cd21a1c3be88908063003c5ff83b5006208146548555001e002ca5383650e0e2e9a018c00f17f100b6001800f14e6018453b40238a261434001800f17fa003c0058c050c8a19a49a140158a261434001800f000a30046038061000a003c6054013801600540168013004615bc01881f70aae0ecc2c58833106a1e6499f86332c6602cc01983d905be47a43ed866f04ea246c0244033822a00140718b1c8063008c009802d002a00c40198537001e5ab45ce4031802a04540168023007a15bc1ec8537001e00c4584403d8ade003c5f583d3006301143ec4013805a005400985551096045c01883df0ae20454007800b160e15542c591e929860ed4419874f0cde039419b8b0904ea4fba018c57103f2002c1548557076607742c5815d02a620cc41a8031044d004e0168015022a003c01e8557076607740ab8012807b001458989fb17e100b600a811700160aa4011856f005a07dc2ab83b30b1620cc41a8799267e18cca439633016605740a98031007a5ab4024c115164615940c7403d80160aa408b81f70aae0ecc41988350f3218cca43815d02a600c499f8115000a038c20c8b1e80634514098402d802a00b401896ad001e02345d34033822a003c00280e315f900c6005802d0066008a016c031002a00b42b2800b11ce003c0028555027d00c60118015022a003c2aa8048805b008c2b78015022a155401e802d0b15008e00a80230aae00c4009c115000a004a018d33f0f323b22011c015000a003c0468c0a802b005402d8067004615bc01885570b1620cc41a88850f324cfc03a804f000a39641f7949314b101d62b785570b1620d43cc933f10662214002963b136a0e62018c01500b6008c2aa856f0b1620cc4428067001e3964583884b00622e72011c01500b6019c03a802300ce003c0028b1317e229e41ae83b50aaa0014007886d033220d441b822522921e54600872b20de075203ac01500b6019c03a80050b32382c5bc8095170501d6007800516262fc448f8bfa80cf019c2ab8e0b106a1e64a4391492c7622c48ab86b705ee14ac10f906880cf019c2b6800f0aaa162c41988851cb22ec2033c56d0006003c005800517e215542c58833107e22143f680db0c4e08a202dc01500b601d42ab83b306de019c2b7858b106a1e6431980b3009e07a432b830a8047008c027c04f001501d602d800b00fe1d4c1194063a2f6002a02dc0670ade018c02d85570b1610642ab856f0b1620d48a483b5001607a48ab86bf038608ac07c405b80c6019c02d85550079016e0338063001e) (q (ReplayFast.packedGroup 6 0x64e0c9822b032b1e046584193a54a063e00294150456038a059c3fd1961008e16a82d3007a31ec6458bb70ea2549c65f8023016659e20c3c7a3228a54243f2885281df3aac0779519233506060408068803f19ec00f4025805a0094948808c806b116c01a417d88aa00d20bcc453006905de28b803482e7113c01a4171889200d20b7c447006905b623080348013045c004416b87be173200fc01f0dcd05761b0835f192503c64558b32816f35dc64e967717f102c605880e11b4602da066c0cd02b9018e078806282d3147401a41678e8e1a720b2d34f048e0d3c1c487c882c7004c0054161840204a2040c081006904960928f5c826301d424f86a680db01b40984017802e121401a408f811e495a07dc03501f621dc716415fab5a0012092c12b024a3f720aec09306b6029a087c483021e00d203ac47f00ea00d20adcdd10009046e3aa811a82af198433b86a482ab0dec7c241538cd21aa201ac03519721d447df8034829f14440ac95b92b39052e29186cf0c2d051e29f959281f703ec0a3901d08c2407a0a3c45b08aa409a08fd1db06a60d3c03d814b036503de0338021036200f2043c049010e029c0b080c6809303dc08f8048828b004c3d08066828712449d1930a82830ebc1dc807e827f04fc04b83ad009104fe1d483b3009d046e3a98004822b0f5c0fc87db04ea086a089c0cb1cb200c2083c013020d043e08781150226046c7d8413d800e04a209ac1330eaa5ac2099c409000904c610380a0825b0bb40d941298ac2150a029cc9d02ae014a066c35f06c20332093c12700660f74018412787a60f3c012411f82b2029208ec2d100c5041e04b8107009d046e08a84471f790456087811308ba11147d9411388c2117c21f410f88963f3c231844d223901d603a86431272272a07dcf691eda114c7b740d5aafa0f0c06a820f02d6069409983c3018a3b2c107823100e2471a03ac64300ea115421e8fb280eb3eac224910880a732740ad8c04803b01d470380750a1614bc2968523169a33e467e810f185e03ec0298075022605440ad801d1939044e2ba8197096e03ec029811319e641ec3d2876b0a0e1e543d1881903a6110c239411380ea1d541e0854d2802340c33e8ce881f701d407d83d107be0f6c6798d0309e6334a087c0750a4633f42978b4d0a16043c02984c919e6044c2f38d02822712dc71a818d193a1714654410f80ea15842978b4d0a4633f40ac958f0f36206c2ad857d03fe14b42858e4f000e176a029cbcd0862014a086c01300cd042e12182cb073e0e340158657053e53b2083d677018504062f785f50d5103f60d5800481f715d40cb85d88007000ca2f40f98006230a07bc003180503d600188ec81e3000c11d40ed80064fb2075c0032d6d03a6001966281cf000caaa40e38006565a070c003164903760018b4a81b7000c61d40d380062d6a068c0031a2903360018d388197000c6ae40c9800635b2063c0031715030e0018d748177000c6c440b780062e9205ac00318a102c60018c468157000c62d40a980062dfa053c00316d102960018d4c812f000c6a0409580063552049c00316e902360018b90810f000c5874083800630b203fc00319e101d60018d0080d3000c59c40678006326a032c0031919018e0018c7c80bf000c60d405b8006329a029c0031795013e0018bf68097000c604404980062f92022c003198500f60018cba806b000c65b40338006347a018c0031af900b60018c6c804b000c698402387a6098200fc7230e4a01f200ec56321a5006e0078003128233042088003003e25040d380231aaa2f946a98c470666337c00e801b09ca0dc415481c880472504010801f00062504b3b8cba8043000c5dc401f800625040d38cc10006330c001852b0042032c2b2801f047a12ec0b484ef09da1b140c284690e0a00940c88179194d0086065823d003b000c62391431a71006e2b981f70aba13948a288852c36532c73f94690db2140440580ab0aa1005e47b8155002e116422a9112802f1184b8e4015802a000c668401580062b9455882cf158100264a08009016e0024007800500160b5400182ab18f9003e0018cae801325040018009001e03dc560801380064e4a007c0030012004c007801521ce18d46a940158006162400a939300062a2c56d914315f1005600194151aa5004e784800f8012439c0018acf05a63502004c5211282000c004933b1282002e0018a9e8013002ca28800880170024a0a800315ca347c89d95c6801325040018c6b0006002468f8eb90b1234ac6988ed910f2221472c8f091a29002600180091d7235ea004c003001603a489d886900123b6443c914526963c246b5400b80062bda004c0031b0d00166608003801608ac001802100160f0c009801b002a00148c088891cb2304a002c01500060084004800b28c2003c08a8005003615540098b9d173e29941ec8017020212b40308ba0802b000c010800b001e006c2aa80130786450c03491811761001600980030042002400594610b0a15b41e180050eae005400e802307a603c438c82568047005400180090016518462e401d802a003c5d34015802a004c8a18ca88037000c01080ed001500560058003004209e40049461078600142c287571d2e3a6431d40138006002c01083c3000a017c8c087a301da307c0018009022a) (ReplayFast.packedGroup 6 0x2ec6d3801f004100ae00d803700560c0c046402b801638d4b3b802105aa02b406e401b809e002a004c163001600240108037005602ec06180a51b4e006a015c10d2cee0082004c02b0016002401c80a88057002c004913b00fd006e02780c68007000c27d87452526537402e943507220e1c37e86ef2bb1000e00187450106418c047873b0871000eaac8003068200ac6e881b501da0dec81640039ba21cc400d803f2b5a000c07681b50091006ea0a801a80930624024900480af219c3c8401f80ae007a056d6e10009007e264825b003e002a053c6a30009028e1c393f680ef035c03b409b9f0e05e47c740979ede05bc7b54095812e02540be81791f45025e8798fa1006a43f204acf9d02da43d2031d05902fa415a019c063001d0096019802480cb5ae40054033ad7200148d8800b05a60192012c003004203ac0128033012e002c07e80d9267a04dc03280e50aba026c59e8e230129026e01094cb114e1e8cac782bd010d025e0168093807201a2019c0eb016203f4019402580be0084001816301b24cf409b80e502c603f40c394cb0049000e001809325c61b8c1b888ca8127000c00d8003006700b40054003a5c61cc402580970042024c01980030aba388c03340338aba00cc0554097acb20012019c0a90066434404b409380b20012041c92b052a127c2094081ad5a002a03fc00b05aa020c0a280dc8057033401580a880ef15842bc920d08da0152025cb3d083600fe59e803f01ba012c0af80d3059e02a201fcb3d00ee00fc07080d300fe0e1c1c983e707da02a404980b9014e058ca05800480ff54340024077967a374420d800480ab124c7109221027500fe0028861011900e6007814500bd00ae06680cb06ba025a011c35d00b5007e115818f01c606542be8039003e064c08b8751004600fcaa8401f822e007c0718c7705a6005c17f8bad031e00e472e851104061e6c641881b0b6a05d200fc0e3002e045c63b857d032a0fac3a8801f045a19a44df81530e2651dc37d8164803f038c0ca818f0072008c00b811718ee0bfc5d983bb003d008e9468080803f045c63b81950cd2063c01c8017032206bc0d6814f03261df48e8820d015a1c2200bc055002e039c00f90810056008a00bc349002d015602780f71c0d007e08b804f003d00e6b648b3280573f3409182b31fd1007e0b1837a802f015403f8017022e007c0c0816302a9008e840812b1f09007e00f80b3032a09e42b0866d140a048200fc07f0222007c24f87510bf1007ea1f811700fe007c63b81110ea2026c01c80550046049424681310d321682011c07f02221c8c3a886570056045c63b8055002e0dec17386c700ee1a9c03a80af058212349b1830711b60e9c0118cad1666328471b8bb280470b5401180c118ea38dc59540778e261bf40a386b48073045c00f8c770ea258e200fc07f0222015400b801f06f61d440a9830f0071007e3a8801e807341fc84081711f09007e7d6866f02a6185403f8111002e199c03b8081014600e46c9801e8073045c0bb808100fe044402a80390192066465040c99eea1c4c7be40a382ee0204337805500fe045c1698d93003e32140cc81d70f264514442907b0e72324407996de803f0b0400f407796665b24598874b0bba2cf44398b1480ab005c0518b33002e027c03b8359022e015429180cf0191026e23488b30135033e3a885610af203fc37880cf18ee03bc343953327fe1f042f440cf878619a40a140c9802e0204051807f0166065413c866d036a033c7b8405580aa028c00b8077195a05a4650808106b201fc0cc8f7d036a06dc2be89bf016644ec90081b880ab005c04f86cf014601dc1ac8ca100aa562425a8545137e05dc0a58747031a32ca02ac07706b201fc0dc808109b6364c09e403980720152051c017013e01dc16a82d301462cb459d8b2b16621d2c2ee8b3d22862c52051c07700fe02041af8ca90ea23e5204fc0f102ba03c4650835d1929026e09886a70202026a03fc117002e028a03bc04f01cd005e00b804f01ee4a2a00bc01701ee01dc08c807f25f24dbc087407f80fe0654059827901ee005c03b8119013e0b141c88387053a03248cd804e81934b149d1818302f60ddc18f409f893e043c2f593ba80ef01fc0ca80b3002e013c08b809f00ee032416092028193045c059819504f2559c06494f6813f01bc04f80c9808e466a03bc279058e0b14b7d875e802f045c06480f900fe013c07b856100ee037c02680b30922167c34f801680ef045c06480f9009e03dc083801900ee0472090ccc51952450c60e411d8242167c2d08167021d041e07c80ad0052001c0b08149029a12f425d81f1020e0c3c21c80170b6e0042083c59f0e1e043a07cc04129ed032602781170222010404f8071248901fe952804e80c30474032404f800a5054016c0e3005a013c00292e9008a0dc408b8163001204fc0c7805f00ce00840b596450aba1e5c43c955305fa563a027c005022e0024027818f015600b41b880f725d2041c01896450f2e21e4272958f22ae01fc0a886b700c20a6498c402d805a063c06580ab228600c4025d2e9000900b608b818f02c6002400292e9021a00b4102805a805b03e4025802d080e032207bc52f022e058c004850b0a5603dc01e86c100cd03de08b816301ed064e65682d31915063e0c99441031d)))) (q (q (ReplayFast.packedGroup 5 0x3bac00140338b26000a018c523000500be2bc8002805b1d44001402b8afa000a014c59d0005009e2b18002804b158400140238a5e000a00bce070005005600a8071002d005600180071c0e00548cd8017025e4d6c775402180ee000a00bc0030ac2124c0979244802b000c2b08579002a4914097829b0be2015200ac0030af201c423580890be1004e7728002801f14b4001400b8a9e135c0c54009a52a000a002d45d00070014009800b0046509401180130016172401180150026002c004801700061d140ab8667017e5c0402b40098046004c005836b0086009c04c8091001e008c1b582e32a0a004c00580c5005200240c285e10dbe0bb2004c64500460dac171950507860024053866101160d4c3149277299a01f2007c0130016009c0488015001e016401183c30012561c91c958d01ca0354010802509d202ac1a28030804f008c009800b06d6010c171950501fa008c004806d014201bc1a986e50dbe08e2011c015001e00ca00ad5ad08125024009800b28a6505403480210012017c02d80450056019a007c0130016003c1ab8104801f004c00588430026002c0cd944f001e011400a802304ca099c1f486570012009c39486b7017a021409689d2804f002443c964500bd003e09a800e802b0dac1b883590026002c09a8657004e00540bf8021010e393a00ac141001e00541fc87e722925a542ac803c804f008c133893b0109008e00980270015007e36f9682802f005c034800900be016c007802f0089005e0028013001603f442180328013004c00580172d5a002200dc0470035005e0118377002d0026011801f00420eec0ad822b024e0d64016800907f21f9c01b8b3d12d20af405d40378026002c011801f0042056c1ac83bb005a002408185812a06085a004c009022500b6011801f00420eec0ad822b024e0d64444888f0f321fb4ac783f90152056415e80c28047002400f8021002e45040ad822b00b6011472c88892a1200ca00bc0170026002c2e48004802f08ac01980810027001400b8013116e004c11580608027001400b9415000a005c01180130ea6199c01b4023805a00840098069021a0ecc002801700c20f8c2e087970ea65ac4011805f00b603d408a402d800a005c3a9887b2276018200bc017005a0024049401580720f441e783cd002a3784a2780b4807303ac00480e8806f001433496650ee60954051402b8aee202200dc04d0275005606d80d1001304cc002952b0036005400286eb0011006e002800907d619a42c090dd23e604243be820c8013001403281170812002c086802b0036002400f80c3004207b4101402b8036002401580c7006e) (q (ReplayFast.packedGroup 4 0xe2009c013003e38140df81cb02e2414200fc01300b638140e08f7f02de3de2009c0570092408c0b890268007000c24580292672004c388804e8027001c0188003091600a40098025005e00fc039803a802700a4020802b0062000c0118007091600e4019803f0026010c039810b2092081c45183eb003e491a01dc04d085a3a1c2dd803a800700c401480450005012602b805502da4082022cec52542078c01b9247004a178a015c02b005200c401181b7285a004a015c0290062013421685bb248e001c02292eb00560122022c1ff009101060149339006204ec026842d0b76491c09c800700e63a1c022402980620174020807526a64c3c950807b10fa00bc9da83550b6e491c47a805f004649dc07d80612a361c44014884f00a62cea030d3b5023e0e5c022405f808201749da8048808301740f092a90082225415d405da3de00c403a9353254221f41aa9247000e0112024c023036900d60248063006a05b482a404f80be013c02e81711f81017e896911f02e63eea02ec16f009d016e7d08f9f02de3e8a014c027005101660098045009a10b42dd85b70d5e12fa02bc0971ed901560b9816f1ed9013e892816d1f6901267bd8f7702f23dfa001c5a1000501160948002808717b4001403fa48a000a01ec999000500e67df8002806f) (ReplayFast.packedGroup 3 0x2c0098b3a8013000c0138863097e4baa002c0050001000e026805112c500060118009001e003401c870d0dee000c000801b0a06425c84d816d1f12011cab6803e803740c481b816f206500260128009001e00c400d942d22a24e8c8c780070022007c011802d00662cec00e89bd25d61b441908c9d00a65a4405b4011805608041ca839b03fe008c01781b300f200441a7402f872a0e6c1a880118dee3a5a006c00f004621f4006839b072a3b741a6802a801b00c40078011001a50b40038058802300c4007802508724d6c2e185b7006e00442f1402b801e00c49d18023257e0e341cd831b003e027c732401f8236))) (q (ReplayFast.packedGroup 2 0xf432b866f13822c52001c00300690016002807100d600fa002c0230002003c002801524d1001601280010925000e04a81c501363e2a000c001004200c40078001000610b42dd80070022008c002802d0066002400c809d00860034007803100065c7c8a880230022001c21685bb0012239400c80270076) (q (ReplayFast.packedGroup 1 0x3e52001c0010e221c4c00790a9217205bc850400180021c3401c4001801e0004002801f004600c4014800300962cec5998b37005a1aa435383af0ab2) (ReplayFast.packedGroup 0 0x2e00043888713001e00c400190a9217205e40b6909508d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38674 : (runProg 6 (evenMask 217) (s38674,get4 s38674 0) p38674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h43 h56 h62 h64 h80 h84 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u107 := (R u43 Z2189 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s38674 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R (R Z7151 u64 64) u104 104),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4487,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5156,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,Z6134,Z2575,Z2575⟩⟩,⟨⟨Z159,Z3878,(R (R (R Z7436 u16 16) u80 80) u104 104),Z159⟩,⟨(R u93 Z1083 93),Z4771,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1868,(R (R Z5326 u20 20) u84 84),Z1868,Z1868⟩,⟨Z2820,(R (R Z6328 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z334,Z4117,(R Z7717 u64 64),Z334⟩,⟨Z1328,Z4906,Z1328,Z1328⟩,⟨(R u43 Z2205 43),(R Z5499 u56 56),(R u43 Z2205 43),(R u43 Z2205 43)⟩,⟨(R u124 Z3089 124),(R Z6540 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z504,(R (R Z4258 u20 20) u84 84),Z504,Z504⟩,⟨(R u29 Z1473 29),(R Z5008 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5770 u56 56),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3382,(R Z6778 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7257 u104 104),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),(R Z4540 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 Z1749 102),Z5208,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2614 113),Z6178,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3989,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z191 u84 84)⟩,⟨(R Z1144 u88 88),(R (R (R Z4795 u20 20) u56 56) u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2023 103),(R (R Z5352 u20 20) u84 84),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2887 u104 104),Z6360,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z360,Z4144,Z7776,Z360⟩,⟨Z1357,Z4927,Z1357,Z1357⟩,⟨Z2279,(R Z5538 u56 56),Z2279,Z2279⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6580,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4298 u20 20) u56 56) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1497 93),Z5063,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5990,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3460,(R Z6831 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,Z7309,(R u65 Z62 65)⟩,⟨Z900,Z4671,Z900,Z900⟩,⟨Z1821,Z5235,Z1821,Z1821⟩,⟨Z2666,(R (R Z6236 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R Z272 u38 38),(R Z4034 u56 56),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z272 u38 38)⟩,⟨Z1194,Z4821,Z1194,Z1194⟩,⟨Z2136,(R (R (R Z5408 u20 20) u56 56) u84 84),Z2136,Z2136⟩,⟨(R u62 Z2965 62),(R Z6398 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4188,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,Z4953,Z1394,Z1394⟩,⟨(R u109 Z2316 109),Z5603,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3261,(R (R Z6626 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z568,Z4368,Z568,Z568⟩,⟨(R u93 Z1529 93),Z5089,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),Z6036,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,(R Z6873 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R (R Z7400 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),(R Z4747 u56 56),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,Z5270,Z1837,Z1837⟩,⟨Z2764,(R (R Z6298 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z293 102),Z4075,Z7546,(R u102 Z293 102)⟩,⟨Z1278,Z4849,Z1278,Z1278⟩,⟨Z2176,(R Z5439 u56 56),Z2176,Z2176⟩,⟨(R u124 Z3030 124),(R Z6445 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z478,Z4212,Z478,Z478⟩,⟨Z1425,Z4979,Z1425,Z1425⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5662,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3321,(R Z6730 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z600,Z4432,Z600,Z600⟩,⟨(R u93 Z1580 93),Z5116,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z6076,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3596,(R Z7021 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R (R Z7188 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z694 u16 16),Z4511,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z6142,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3882,(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z165 u20 20)⟩,⟨(R u24 Z1099 24),Z4777,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u102 Z1967 102),(R (R Z5330 u20 20) u84 84),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u103 Z2827 103),(R (R Z6336 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4124,Z7735,(R u103 Z341 103)⟩,⟨Z1341,Z4910,Z1341,Z1341⟩,⟨(R u43 Z2212 43),Z5516,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3093 124),Z6548,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z508,(R (R Z4266 u20 20) u84 84),Z508,Z508⟩,⟨(R u93 Z1485 93),Z5020,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2457 u16 16),Z5846,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3390,(R (R Z6784 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R Z7277 u64 64),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4564,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1755 102),Z5212,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2626,Z6192,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3996,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z195 1)⟩,⟨Z1148,Z4801,Z1148,Z1148⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R (R Z5359 u20 20) u56 56) u84 84),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6368,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z369 24),Z4151,(R Z7801 u104 104),(R u24 Z369 24)⟩,⟨Z1362,Z4936,Z1362,Z1362⟩,⟨Z2283,Z5550,Z2283,Z2283⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6592,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z544,Z4313,Z544,Z544⟩,⟨(R u29 Z1501 29),Z5072,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2494 49),(R Z5998 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3467,Z6841,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,Z7316,(R u65 Z66 65)⟩,⟨(R Z907 u20 20),Z4707,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1825,(R Z5243 u56 56),Z1825,Z1825⟩,⟨Z2681,Z6244,Z2681,Z2681⟩⟩,⟨⟨Z281,Z4050,Z7495,Z281⟩,⟨(R Z1198 u88 88),Z4827,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,Z5419,Z2151,Z2151⟩,⟨Z2982,Z6416,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z441 65),Z4195,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,Z4959,Z1403,Z1403⟩,⟨(R u109 Z2321 109),(R Z5613 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3297 124),Z6644,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z575,Z4377,Z575,Z575⟩,⟨(R Z1552 u126 126),Z5095,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2515 113),Z6046,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3555,(R (R Z6917 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R Z7404 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z981,Z4753,Z981,Z981⟩,⟨Z1847,Z5297,Z1847,Z1847⟩,⟨(R u102 Z2776 102),(R (R Z6309 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z308,Z4080,(R Z7587 u64 64),Z308⟩,⟨(R u93 Z1292 93),Z4858,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,(R Z5450 u56 56),Z2182,Z2182⟩,⟨Z3043,Z6500,Z3043,Z3043⟩⟩,⟨⟨Z489,Z4226,Z489,Z489⟩,⟨Z1442,Z4986,Z1442,Z1442⟩,⟨(R u109 (R u102 Z2364 102) 109),Z5692,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3331,Z6754,Z3331,Z3331⟩⟩,⟨⟨Z611,(R Z4453 u56 56),Z611,Z611⟩,⟨(R u93 Z1590 93),Z5126,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z6088,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3616,(R (R Z7071 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R (R Z7195 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z4525,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5195 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z6154,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z174,Z3974,(R (R Z7447 u16 16) u80 80),Z174⟩,⟨(R u24 Z1111 24),(R (R Z4784 u20 20) u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R Z5339 u20 20) u84 84),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2831,(R (R Z6342 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u103 Z345 103),Z4132,(R (R Z7747 u64 64) u104 104),(R u103 Z345 103)⟩,⟨Z1347,(R Z4917 u56 56),Z1347,Z1347⟩,⟨(R u43 Z2246 43),Z5522,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3097 124),Z6560,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z512,(R (R Z4274 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1489 93),Z5050,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5958,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3417,(R (R Z6790 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R (R Z7298 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4587,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),Z5221,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6200,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z244 u101 101),Z4010,(R (R Z7471 u16 16) u80 80),(R Z244 u101 101)⟩,⟨(R u24 Z1154 24),Z4808,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R (R Z5369 u20 20) u56 56) u84 84),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u113 Z2933 113),Z6380,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4163,(R (R Z7816 u64 64) u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1369,(R (R Z4940 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u124 Z2288 124),Z5580,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3211,(R Z6606 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z559,Z4328,Z559,Z559⟩,⟨(R u29 Z1505 29),(R (R Z5076 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2499 49),Z6008,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3493,Z6849,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3797,Z7344,(R u65 Z70 65)⟩,⟨(R Z931 u84 84),(R (R Z4735 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1829,Z5253,Z1829,Z1829⟩,⟨(R u113 Z2708 113),(R Z6262 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z4056,Z7524,Z285⟩,⟨(R u24 Z1204 24),(R Z4834 u56 56),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2158,Z5426,Z2158,Z2158⟩,⟨Z2992,Z6424,Z2992,Z2992⟩⟩,⟨⟨Z459,Z4200,Z459,Z459⟩,⟨Z1409,Z4966,Z1409,Z1409⟩,⟨Z2329,Z5637,Z2329,Z2329⟩,⟨(R u124 Z3307 124),Z6660,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z585,(R Z4408 u56 56),Z585,Z585⟩,⟨(R u29 Z1556 29),Z5102,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),Z6058,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3572,(R (R Z6939 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R (R Z7408 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z986 u84 84),Z4757,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1854,(R (R Z5313 u20 20) u84 84),Z1854,Z1854⟩,⟨Z2802,(R (R Z6314 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R Z323 u39 39),Z4093,(R Z7617 u64 64),(R Z323 u39 39)⟩,⟨Z1307,Z4867,Z1307,Z1307⟩,⟨Z2186,Z5459,Z2186,Z2186⟩,⟨(R u124 Z3081 124),Z6508,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z496,(R Z4238 u56 56),Z496,Z496⟩,⟨(R u124 Z1449 124),Z4992,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2386 45),(R Z5713 u56 56),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R (R Z6764 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z615,Z4466,Z615,Z615⟩,⟨(R u93 Z1594 93),Z5137,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),Z6096,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,Z7082,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R Z7240 u104 104),(R u65 Z25 65)⟩,⟨Z724,Z4535,Z724,Z724⟩,⟨(R Z1734 u38 38),(R (R Z5201 u20 20) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2604 113),Z6170,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z185,Z3983,(R (R Z7454 u16 16) u80 80),Z185⟩,⟨Z1139,(R (R Z4788 u20 20) u84 84),Z1139,Z1139⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z5345 u20 20) u84 84),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2867,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z354,Z4138,(R Z7753 u64 64),Z354⟩,⟨Z1353,Z4923,Z1353,Z1353⟩,⟨Z2253,Z5531,Z2253,Z2253⟩,⟨(R u124 Z3101 124),(R Z6570 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4288 u20 20) u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1493 93),Z5059,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5976,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3452,Z6809,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R (R Z7304 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4657 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1815 u107 107),Z5228,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u124 Z2659 124),Z6216,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z261,Z4023,(R (R (R Z7478 u16 16) u64 64) u80 80),Z261⟩,⟨Z1164,Z4814,Z1164,Z1164⟩,⟨(R u109 Z2115 109),(R (R (R Z5378 u20 20) u56 56) u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2952 62),Z6390,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4174 u56 56),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1380,(R (R Z4947 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u45 Z2302 45),Z5593,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3237 u61 61),(R Z6616 u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z563 u107 107),Z4343,(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5083 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2507 113),Z6020,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,(R Z6857 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R Z7371 u104 104),(R u1 Z90 1)⟩,⟨Z936,Z4739,Z936,Z936⟩,⟨Z1833,Z5261,Z1833,Z1833⟩,⟨(R u62 Z2743 62),Z6278,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u102 Z289 102),Z4062,(R Z7530 u64 64),(R u102 Z289 102)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z4842,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2170,Z5432,Z2170,Z2170⟩,⟨(R u43 Z3016 43),Z6434,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z472,Z4206,Z472,Z472⟩,⟨Z1413,Z4972,Z1413,Z1413⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5653,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3317,Z6704,Z3317,Z3317⟩⟩,⟨⟨Z593,Z4425,Z593,Z593⟩,⟨(R u29 Z1566 29),Z5108,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3585,Z6949,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R (R Z7416 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4767,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,(R (R Z5317 u20 20) u84 84),Z1864,Z1864⟩,⟨(R u103 Z2816 103),(R (R Z6321 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4105 u56 56),Z7698,(R u103 Z330 103)⟩,⟨Z1321,Z4897,Z1321,Z1321⟩,⟨(R u43 Z2192 43),(R Z5469 u56 56),(R u43 Z2192 43),(R u43 Z2192 43)⟩,⟨(R u124 Z3085 124),Z6528,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z500,Z4251,Z500,Z500⟩,⟨(R u124 Z1458 124),Z5001,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5737,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3359,Z6770,Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4471,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5144 u56 56),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6114,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,Z7088,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7157 u64 64),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4498 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5173,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6136,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3879,(R (R Z7437 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z1091,Z4772,Z1091,Z1091⟩,⟨(R Z1869 u104 104),(R (R Z5327 u20 20) u84 84),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2821 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z335 103),Z4118,(R Z7731 u64 64),(R u103 Z335 103)⟩,⟨Z1330,Z4907,Z1330,Z1330⟩,⟨(R u43 Z2209 43),(R Z5505 u56 56),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u124 Z3090 124),Z6542,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z505,(R (R Z4260 u20 20) u84 84),Z505,Z505⟩,⟨(R u29 Z1475 29),Z5011,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2424 109),Z5773,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3384,(R (R Z6779 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7259,(R u65 Z30 65)⟩,⟨Z767,Z4551,Z767,Z767⟩,⟨(R u102 Z1750 102),Z5209,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2615 113),Z6180,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3990,(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z192 u84 84)⟩,⟨(R Z1145 u88 88),(R (R Z4798 u20 20) u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R Z5353 u20 20) u84 84),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6362,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z363 24),Z4145,(R Z7781 u64 64),(R u24 Z363 24)⟩,⟨Z1358,Z4930,Z1358,Z1358⟩,⟨(R u124 Z2280 124),Z5541,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6584,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z539,(R (R Z4310 u20 20) u84 84),Z539,Z539⟩,⟨(R u93 Z1498 93),Z5066,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),Z5992,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,Z6833,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,Z7310,(R u65 Z63 65)⟩,⟨(R Z904 u20 20),Z4672,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1822,Z5236,Z1822,Z1822⟩,⟨(R u124 Z2668 124),Z6238,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z275,(R Z4035 u56 56),(R (R (R Z7488 u16 16) u64 64) u80 80),Z275⟩,⟨(R Z1195 u88 88),(R Z4822 u56 56),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2146,(R (R Z5411 u20 20) u84 84),Z2146,Z2146⟩,⟨(R Z2970 u60 60),Z6408,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z429,(R (R Z4190 u20 20) u84 84),Z429,Z429⟩,⟨Z1395,Z4954,Z1395,Z1395⟩,⟨(R u109 Z2317 109),(R Z5604 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,Z6630,Z3263,Z3263⟩⟩,⟨⟨Z569,Z4369,Z569,Z569⟩,⟨(R u93 Z1531 93),Z5090,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z6038,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,(R Z6877 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R (R Z7401 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z962,Z4750,Z962,Z962⟩,⟨Z1838,(R Z5273 u56 56),Z1838,Z1838⟩,⟨(R u102 Z2770 102),(R (R Z6300 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z294,Z4076,(R Z7551 u64 64),Z294⟩,⟨(R u93 Z1281 93),Z4852,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,Z5442,Z2177,Z2177⟩,⟨(R u124 Z3032 124),(R Z6446 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z483,Z4213,Z483,Z483⟩,⟨(R (R Z1437 u20 20) u60 60),Z4980,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2359 109),Z5665,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3323,(R (R Z6733 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z601,Z4442,Z601,Z601⟩,⟨(R u93 Z1581 93),Z5120,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z6078,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,Z7039,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R (R Z7191 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z695 u16 16),Z4512,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5189 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6146,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3883,(R (R Z7444 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z1105,Z4779,Z1105,Z1105⟩,⟨(R u102 Z1968 102),(R (R Z5333 u20 20) u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2828,(R (R Z6337 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4126 u20 20) u84 84),(R Z7740 u64 64),(R u103 Z342 103)⟩,⟨Z1342,Z4911,Z1342,Z1342⟩,⟨Z2242,(R Z5517 u56 56),Z2242,Z2242⟩,⟨(R u124 Z3094 124),Z6552,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z509,(R (R Z4268 u20 20) u84 84),Z509,Z509⟩,⟨(R u93 Z1486 93),Z5037,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5849 u56 56),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R (R Z7293 u16 16) u80 80),Z35⟩,⟨(R Z774 u80 80),Z4572,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1756 102),Z5215,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2628,Z6194,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z207 1),Z3999,(R (R Z7468 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u24 Z1149 24),Z4802,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z5363 u20 20) u84 84),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u49 Z2895 49),Z6374,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4152,(R (R Z7802 u64 64) u104 104),(R u24 Z372 24)⟩,⟨Z1363,(R (R Z4937 u20 20) u84 84),Z1363,Z1363⟩,⟨(R u124 Z2284 124),Z5567,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6596,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,Z4314,Z546,Z546⟩,⟨(R u29 Z1502 29),(R (R Z5073 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),(R Z6000 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3488,Z6842,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,Z7318,(R u65 Z67 65)⟩,⟨Z926,(R Z4718 u56 56),Z926,Z926⟩,⟨Z1826,Z5246,Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z6254,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4051,Z7497,(R u102 Z282 102)⟩,⟨(R Z1199 u88 88),Z4828,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,Z5420,Z2152,Z2152⟩,⟨(R u124 Z2986 124),(R Z6418 u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,Z4961,Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z5616,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3298,Z6648,Z3298,Z3298⟩⟩,⟨⟨Z579,Z4380,Z579,Z579⟩,⟨Z1553,Z5097,Z1553,Z1553⟩,⟨(R u113 Z2516 113),Z6048,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3559,(R (R Z6932 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3843,(R (R Z7405 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z983 u84 84),Z4754,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1848,(R Z5303 u56 56),Z1848,Z1848⟩,⟨(R u102 Z2779 102),(R (R Z6310 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z314,Z4082,Z7590,Z314⟩,⟨(R u93 Z1293 93),Z4861,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2183,Z5453,Z2183,Z2183⟩,⟨(R Z3051 u107 107),(R Z6502 u104 104),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z491,Z4227,Z491,Z491⟩,⟨(R u124 Z1443 124),(R Z4987 u56 56),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2382,(R Z5698 u56 56),Z2382,Z2382⟩,⟨Z3333,Z6755,Z3333,Z3333⟩⟩,⟨⟨(R Z612 u80 80),(R Z4454 u56 56),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1591 93),Z5127,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),Z6090,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3618,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R (R Z7199 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4526,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5196 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z6156,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z176,Z3975,(R (R Z7451 u16 16) u80 80),Z176⟩,⟨Z1114,(R (R Z4785 u20 20) u84 84),Z1114,Z1114⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R Z5340 u20 20) u84 84),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z6344 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4134,Z7748,(R u103 Z346 103)⟩,⟨Z1348,Z4920,Z1348,Z1348⟩,⟨(R u43 Z2247 43),Z5525,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3098 124),Z6562,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4276 u20 20) u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1490 93),(R Z5053 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2467,(R (R Z5970 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3432,(R (R Z6791 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4588,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1797 103),Z5222,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6202 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z247,Z4011,(R (R Z7472 u16 16) u80 80),Z247⟩,⟨(R u24 Z1155 24),(R Z4809 u56 56),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z5372 u20 20) u84 84),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u113 Z2934 113),Z6384,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4164,(R Z7822 u64 64),(R (R Z401 u80 80) u104 104)⟩,⟨Z1370,(R (R Z4941 u20 20) u84 84),Z1370,Z1370⟩,⟨(R Z2290 u107 107),(R Z5583 u56 56),(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6608 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z560 u107 107),Z4331,(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u29 Z1506 29),(R (R Z5077 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2500 49),Z6012,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3495,Z6850,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7345 u104 104),(R u65 Z71 65)⟩,⟨(R Z932 u84 84),Z4736,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1830,(R Z5254 u56 56),Z1830,Z1830⟩,⟨(R u113 Z2720 113),(R Z6264 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4058 u20 20) u84 84),Z7525,(R u102 Z286 102)⟩,⟨(R u24 Z1209 24),Z4837,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2159,(R Z5427 u56 56),Z2159,Z2159⟩,⟨(R Z2997 u126 126),Z6426,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z465,Z4202,Z465,Z465⟩,⟨Z1410,Z4967,Z1410,Z1410⟩,⟨(R u45 Z2330 45),(R Z5643 u56 56),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3308 124),Z6676,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4418,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1557 29),Z5103,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),Z6060,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,(R (R Z6941 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R (R Z7409 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z988,Z4758,Z988,Z988⟩,⟨Z1858,(R (R Z5314 u20 20) u84 84),Z1858,Z1858⟩,⟨Z2805,(R (R Z6316 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R Z325 u39 39),Z4094,(R Z7689 u104 104),(R Z325 u39 39)⟩,⟨Z1310,(R Z4885 u56 56),Z1310,Z1310⟩,⟨Z2187,(R Z5460 u56 56),Z2187,Z2187⟩,⟨(R u124 Z3082 124),Z6516,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z497,(R Z4239 u56 56),Z497,Z497⟩,⟨Z1451,Z4995,Z1451,Z1451⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5716,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3352,Z6766,Z3352,Z3352⟩⟩,⟨⟨(R Z616 u80 80),Z4467,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1595 93),Z5138,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2553 113),Z6106,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,Z7084,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,Z7248,(R u65 Z26 65)⟩,⟨(R Z745 u16 16),(R Z4537 u56 56),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1735 u38 38),(R (R Z5203 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2605 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3984,(R (R Z7455 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1140,(R (R Z4789 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u103 Z2020 103),(R (R Z5347 u20 20) u84 84),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2868,Z6350,Z2868,Z2868⟩⟩,⟨⟨(R u24 Z356 24),Z4140,(R Z7769 u104 104),(R u24 Z356 24)⟩,⟨Z1354,Z4924,Z1354,Z1354⟩,⟨Z2255,Z5532,Z2255,Z2255⟩,⟨(R u124 Z3102 124),(R Z6572 u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z524,(R (R Z4294 u20 20) u84 84),Z524,Z524⟩,⟨(R u93 Z1494 93),Z5060,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2484 u80 80),Z5978,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3454,(R Z6817 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R (R Z7305 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4659 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z5230,Z1818,Z1818⟩,⟨Z2660,Z6224,Z2660,Z2660⟩⟩,⟨⟨Z264,Z4030,(R (R Z7481 u16 16) u80 80),Z264⟩,⟨Z1167,Z4815,Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R (R Z5398 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2953 62),Z6392,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4175 u56 56),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1381,(R (R (R Z4948 u20 20) u56 56) u84 84),Z1381,Z1381⟩,⟨(R (R u45 Z2312 45) u61 61),Z5597,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3258,(R Z6620 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z564 u107 107),Z4351,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5084 u20 20) u56 56) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2508 113),Z6024,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,(R (R Z6862 u64 64) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R (R Z7376 u64 64) u104 104),(R u1 Z91 1)⟩,⟨(R Z957 u20 20),Z4740,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1834,Z5263,Z1834,Z1834⟩,⟨(R u62 Z2752 62),Z6284,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z290,Z4066,Z7532,Z290⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),Z4844,(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨Z2171,Z5433,Z2171,Z2171⟩,⟨(R u43 Z3018 43),Z6436,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z475,Z4207,Z475,Z475⟩,⟨Z1414,Z4974,Z1414,Z1414⟩,⟨(R u45 Z2336 45),Z5656,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,(R (R Z6716 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z594,Z4426,Z594,Z594⟩,⟨(R u29 Z1567 29),(R Z5111 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6070 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,Z6953,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R (R Z7419 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R (R Z4768 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1865 u104 104),(R (R Z5320 u20 20) u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2817,(R (R Z6322 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z331,(R Z4106 u56 56),(R Z7705 u104 104),Z331⟩,⟨Z1322,(R Z4900 u56 56),Z1322,Z1322⟩,⟨(R u43 Z2197 43),Z5472,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨(R u124 Z3086 124),Z6534,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z501,Z4252,Z501,Z501⟩,⟨(R Z1460 u84 84),Z5002,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2411 109),(R Z5743 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3372,(R Z6771 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4472,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5147,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6118,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,Z7089,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R (R Z7173 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z671,(R Z4500 u56 56),Z671,Z671⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5174 u56 56),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z6138 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z163,Z3880,(R (R Z7439 u16 16) u80 80),Z163⟩,⟨Z1095,Z4773,Z1095,Z1095⟩,⟨(R Z1870 u104 104),(R (R Z5328 u20 20) u84 84),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2822,(R (R Z6332 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z336 103),Z4119,(R Z7733 u104 104),(R u103 Z336 103)⟩,⟨Z1335,Z4908,Z1335,Z1335⟩,⟨(R u43 Z2210 43),Z5509,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z3091 124),Z6544,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z506,(R (R Z4262 u20 20) u84 84),Z506,Z506⟩,⟨(R (R u29 Z1483 29) u61 61),Z5014,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,(R Z5785 u56 56),Z2435,Z2435⟩,⟨Z3385,(R (R Z6782 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7265 u104 104),(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4552,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1751 102),Z5210,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2616 113),Z6182,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3992,(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z193 u84 84)⟩,⟨Z1146,Z4799,Z1146,Z1146⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R Z5356 u20 20) u84 84),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6364,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z365 24),Z4147,(R Z7786 u64 64),(R u24 Z365 24)⟩,⟨Z1359,Z4932,Z1359,Z1359⟩,⟨Z2281,Z5544,Z2281,Z2281⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6586,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,(R (R Z4311 u20 20) u84 84),Z541,Z541⟩,⟨(R u93 Z1499 93),Z5068,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2491 49),Z5994,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3463,Z6839,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3769,Z7311,(R u65 Z64 65)⟩,⟨(R Z905 u20 20),(R Z4694 u56 56),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1823,Z5240,Z1823,Z1823⟩,⟨(R u124 Z2671 124),Z6240,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z276,(R Z4036 u56 56),Z7490,Z276⟩,⟨(R Z1196 u88 88),Z4825,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2149,(R (R (R Z5414 u20 20) u56 56) u84 84),Z2149,Z2149⟩,⟨(R u124 Z2975 124),Z6410,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4191 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z4955,Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z5607,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3295 124),Z6636,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z573,Z4374,Z573,Z573⟩,⟨(R u93 Z1532 93),Z5091,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,(R Z6880 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3824,(R (R Z7402 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z979,Z4751,Z979,Z979⟩,⟨Z1839,Z5276,Z1839,Z1839⟩,⟨(R u102 Z2772 102),(R (R Z6306 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z300,Z4078,Z7553,Z300⟩,⟨(R u93 Z1286 93),Z4854,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2179,Z5443,Z2179,Z2179⟩,⟨(R u124 Z3034 124),Z6494,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z486,Z4215,Z486,Z486⟩,⟨(R (R Z1439 u20 20) u60 60),Z4981,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z5668 u56 56),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3326,(R Z6747 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z605,Z4451,Z605,Z605⟩,⟨(R u93 Z1582 93),Z5122,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),Z6080,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,Z7054,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R (R Z7193 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z714,Z4515,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5193 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z6148,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3885,(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z167 u20 20)⟩,⟨(R u24 Z1107 24),(R Z4780 u56 56),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1969 102),(R (R Z5335 u20 20) u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u103 Z2829 103),(R (R Z6340 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z343,(R (R Z4127 u20 20) u84 84),(R Z7741 u104 104),Z343⟩,⟨Z1344,Z4914,Z1344,Z1344⟩,⟨(R u43 Z2243 43),Z5520,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3095 124),Z6554,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z510,(R (R Z4270 u20 20) u84 84),Z510,Z510⟩,⟨(R u93 Z1487 93),(R Z5038 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5954,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3408,(R (R Z6786 u16 16) u80 80),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R (R Z7296 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z776,(R Z4575 u56 56),Z776,Z776⟩,⟨Z1762,Z5217,Z1762,Z1762⟩,⟨(R (R Z2649 u56 56) u60 60),Z6196,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4001,(R (R Z7469 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u24 Z1151 24),Z4803,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2048,(R (R Z5366 u20 20) u84 84),Z2048,Z2048⟩,⟨(R u49 Z2902 49),Z6376,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4161,(R (R Z7807 u64 64) u104 104),(R Z375 u16 16)⟩,⟨Z1365,(R (R Z4938 u20 20) u84 84),Z1365,Z1365⟩,⟨(R u124 Z2285 124),(R Z5568 u56 56),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6602 u104 104),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z550,Z4316,Z550,Z550⟩,⟨(R u29 Z1503 29),(R (R Z5074 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2496 49),Z6004,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3489,(R Z6847 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,Z7323,(R u65 Z68 65)⟩,⟨Z927,Z4733,Z927,Z927⟩,⟨Z1827,Z5247,Z1827,Z1827⟩,⟨(R u49 Z2687 49),Z6256,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4052,(R Z7500 u64 64),(R u102 Z283 102)⟩,⟨Z1200,Z4831,Z1200,Z1200⟩,⟨Z2156,Z5421,Z2156,Z2156⟩,⟨(R u124 Z2987 124),(R Z6420 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4197,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z4962 u56 56),Z1407,Z1407⟩,⟨(R u109 Z2324 109),Z5633,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3299,Z6656,Z3299,Z3299⟩⟩,⟨⟨Z580,Z4402,Z580,Z580⟩,⟨(R u29 Z1554 29),(R Z5098 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z6050,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R (R Z6935 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R (R Z7406 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z984 u84 84),Z4755,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1852,Z5306,Z1852,Z1852⟩,⟨(R Z2782 u126 126),(R (R Z6312 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z321,Z4083,(R Z7605 u104 104),Z321⟩,⟨(R u93 Z1299 93),Z4863,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2184,Z5454,Z2184,Z2184⟩,⟨(R u124 Z3079 124),(R Z6504 u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z492,Z4235,Z492,Z492⟩,⟨Z1445,Z4990,Z1445,Z1445⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5701,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3337,(R Z6756 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z613 u80 80),(R Z4456 u56 56),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1592 93),Z5128,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),Z6092,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,(R (R Z7075 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R (R Z7200 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),Z4527,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,(R (R Z5197 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z6162,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,Z3979,(R (R (R Z7452 u16 16) u64 64) u80 80),Z178⟩,⟨Z1127,(R (R Z4786 u20 20) u84 84),Z1127,Z1127⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z5341 u20 20) u84 84),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u103 Z2833 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z347,Z4136,Z7749,Z347⟩,⟨Z1350,(R (R Z4921 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u43 Z2249 43),Z5527,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3099 124),(R Z6566 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z518,(R (R Z4286 u20 20) u84 84),Z518,Z518⟩,⟨(R u93 Z1491 93),(R (R Z5057 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2473,(R (R Z5972 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3434,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R (R Z7300 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4655,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1798 103),Z5223,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6204 u104 104),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z249,Z4021,(R (R (R Z7473 u16 16) u64 64) u80 80),Z249⟩,⟨(R u24 Z1158 24),Z4812,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2083,(R (R Z5375 u20 20) u84 84),Z2083,Z2083⟩,⟨Z2942,Z6386,Z2942,Z2942⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4171,(R Z7829 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨Z1374,(R (R Z4942 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u45 Z2297 45),Z5588,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6612 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z561 u107 107),Z4332,(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5078 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2505 49),Z6014,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,(R Z6855 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R Z7354 u104 104),Z88⟩,⟨(R Z933 u84 84),Z4737,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1831,Z5257,Z1831,Z1831⟩,⟨(R Z2731 u101 101),Z6266,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z287,(R (R Z4059 u20 20) u84 84),Z7527,Z287⟩,⟨(R u24 Z1215 24),Z4838,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2164,Z5430,Z2164,Z2164⟩,⟨Z2999,Z6428,Z2999,Z2999⟩⟩,⟨⟨Z466,Z4203,Z466,Z466⟩,⟨Z1411,Z4968,Z1411,Z1411⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5646,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3309 124),Z6680,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4420,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1564 29),Z5104,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6062,Z2522,Z2522⟩,⟨Z3581,(R (R Z6944 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z1042,Z4761,Z1042,Z1042⟩,⟨Z1859,(R (R Z5315 u20 20) u84 84),Z1859,Z1859⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z328,Z4095,Z7691,Z328⟩,⟨Z1311,Z4888,Z1311,Z1311⟩,⟨Z2188,Z5463,Z2188,Z2188⟩,⟨(R u124 Z3083 124),Z6520,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z498,(R Z4240 u56 56),Z498,Z498⟩,⟨(R u124 Z1452 124),Z4997,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5733,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3353,Z6768,Z3353,Z3353⟩⟩,⟨⟨(R Z617 u80 80),Z4468,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1606,Z5141,Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,Z7085,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7249 u104 104),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R Z4538 u56 56),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1736,(R (R (R Z5204 u20 20) u56 56) u84 84),Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z189,(R (R Z3986 u20 20) u84 84),(R (R Z7458 u16 16) u80 80),Z189⟩,⟨(R Z1142 u88 88),(R (R Z4792 u20 20) u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2021 103),(R (R (R Z5348 u20 20) u56 56) u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2871,Z6352,Z2871,Z2871⟩⟩,⟨⟨Z357,Z4142,(R Z7770 u104 104),Z357⟩,⟨Z1355,Z4925,Z1355,Z1355⟩,⟨Z2257,Z5535,Z2257,Z2257⟩,⟨(R u124 Z3103 124),Z6576,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4295 u20 20) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1495 93),Z5061,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5980,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3456,Z6829,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4660 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,(R Z5231 u56 56),Z1819,Z1819⟩,⟨(R u124 Z2662 124),Z6228,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z269 u38 38),Z4031,(R (R Z7484 u16 16) u80 80),(R Z269 u38 38)⟩,⟨Z1190,Z4816,Z1190,Z1190⟩,⟨(R u109 Z2128 109),(R (R (R Z5399 u20 20) u56 56) u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2963 62),Z6396,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4176 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,(R (R Z4951 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u109 Z2313 109),Z5598,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,(R Z6622 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z565,(R Z4354 u56 56),Z565,Z565⟩,⟨(R u93 Z1527 93),(R (R Z5087 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),Z6030,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3503,Z6863,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R Z7382 u64 64),(R u1 Z92 1)⟩,⟨(R Z958 u20 20),Z4741,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1835,(R Z5264 u56 56),Z1835,Z1835⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z6294 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z291 102),Z4070,Z7533,(R u102 Z291 102)⟩,⟨Z1254,(R Z4845 u56 56),Z1254,Z1254⟩,⟨Z2173,Z5436,Z2173,Z2173⟩,⟨(R u124 Z3026 124),Z6438,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z476,Z4208,Z476,Z476⟩,⟨Z1416,(R Z4975 u56 56),Z1416,Z1416⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5658,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3319,Z6720,Z3319,Z3319⟩⟩,⟨⟨Z595,Z4427,Z595,Z595⟩,⟨(R u29 Z1568 29),Z5114,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6072 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,(R Z6984 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R (R Z7421 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z4769,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1866 u104 104),(R (R Z5322 u20 20) u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2818,(R (R Z6324 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z332,(R Z4107 u56 56),(R Z7706 u104 104),Z332⟩,⟨Z1323,Z4904,Z1323,Z1323⟩,⟨(R u43 Z2198 43),(R Z5490 u56 56),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u124 Z3087 124),Z6536,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z502,(R (R Z4254 u20 20) u84 84),Z502,Z502⟩,⟨(R u29 Z1468 29),Z5005,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),Z5746,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3373,Z6772,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4476,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1654 u88 88),Z5150,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),Z6120,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,Z7092,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R Z7180 u104 104),(R u1 Z8 1)⟩,⟨(R Z692 u16 16),Z4510,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5177,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6140 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3881,(R (R Z7442 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R u24 Z1098 24),Z4774,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5329 u20 20) u84 84),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2823 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z340,Z4123,Z7734,Z340⟩,⟨Z1336,Z4909,Z1336,Z1336⟩,⟨(R u43 Z2211 43),Z5510,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u124 Z3092 124),Z6546,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z507,(R (R Z4264 u20 20) u84 84),Z507,Z507⟩,⟨(R u93 Z1484 93),(R Z5017 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2456 u64 64),(R Z5843 u56 56),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3388,(R (R Z6783 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7266 u104 104),(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4563,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1752,Z5211,Z1752,Z1752⟩,⟨(R u113 Z2617 113),Z6184,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3994,(R (R (R Z7466 u16 16) u80 80) u104 104),Z194⟩,⟨(R Z1147 u88 88),Z4800,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z5358 u20 20) u84 84),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6366,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z366,Z4148,(R Z7797 u104 104),Z366⟩,⟨Z1360,(R Z4933 u56 56),Z1360,Z1360⟩,⟨(R u124 Z2282 124),(R Z5547 u56 56),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6588,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4312 u20 20) u84 84),Z543,Z543⟩,⟨Z1500,(R Z5069 u56 56),Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z5996,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3465,(R Z6840 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,Z7314,(R u65 Z65 65)⟩,⟨(R Z906 u20 20),(R Z4696 u56 56),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1824,Z5242,Z1824,Z1824⟩,⟨(R Z2677 u84 84),Z6242,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u102 Z277 102),Z4048,Z7491,(R u102 Z277 102)⟩,⟨(R Z1197 u88 88),Z4826,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,Z5418,Z2150,Z2150⟩,⟨(R u124 Z2976 124),Z6414,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,Z4956,Z1402,Z1402⟩,⟨(R u109 Z2320 109),Z5610,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3296 124),Z6640,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z574,Z4376,Z574,Z574⟩,⟨(R u93 Z1534 93),Z5092,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,(R (R Z6886 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z103 1)⟩,⟨Z980,(R (R Z4752 u20 20) u84 84),Z980,Z980⟩,⟨Z1846,(R Z5294 u56 56),Z1846,Z1846⟩,⟨Z2773,(R (R Z6308 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z302,Z4079,Z7555,Z302⟩,⟨(R u93 Z1287 93),(R Z4855 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,Z5447,Z2180,Z2180⟩,⟨Z3038,Z6496,Z3038,Z3038⟩⟩,⟨⟨Z488,Z4216,Z488,Z488⟩,⟨Z1440,Z4984,Z1440,Z1440⟩,⟨(R u109 Z2362 109),(R Z5689 u56 56),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3328,(R (R Z6749 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z606,Z4452,Z606,Z606⟩,⟨(R u93 Z1583 93),(R Z5123 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),Z6086,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,(R (R Z7068 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4516,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5194 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z6152,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z172,Z3886,(R (R Z7446 u16 16) u80 80),Z172⟩,⟨(R u24 Z1108 24),Z4783,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1970 102),(R (R (R Z5336 u20 20) u56 56) u84 84),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u103 Z2830 103),(R (R Z6341 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4128 u20 20) u84 84),(R Z7742 u104 104),(R u103 Z344 103)⟩,⟨Z1345,Z4916,Z1345,Z1345⟩,⟨(R u43 Z2244 43),Z5521,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3096 124),Z6558,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z511,(R (R Z4272 u20 20) u84 84),Z511,Z511⟩,⟨(R u93 Z1488 93),Z5041,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5956,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3413,(R (R Z6787 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R (R Z7297 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4576 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,(R Z5218 u56 56),Z1765,Z1765⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6198,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4002,(R (R Z7470 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u24 Z1152 24),Z4806,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z5368 u20 20) u84 84),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u113 Z2921 113),Z6378,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,Z4162,(R (R Z7814 u64 64) u104 104),Z380⟩,⟨Z1368,(R (R Z4939 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u124 Z2287 124),Z5571,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6604 u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z555,Z4319,Z555,Z555⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5075 u20 20) u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2497 49),Z6006,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3491,(R Z6848 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R Z7331 u64 64),(R u65 Z69 65)⟩,⟨(R Z930 u84 84),Z4734,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1828,Z5251,Z1828,Z1828⟩,⟨(R u49 Z2693 49),Z6260,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z284,Z4055,Z7522,Z284⟩,⟨(R u24 Z1203 24),Z4833,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2157,Z5424,Z2157,Z2157⟩,⟨(R u124 Z2988 124),Z6422,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z455,Z4198,Z455,Z455⟩,⟨Z1408,Z4965,Z1408,Z1408⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z5634 u56 56),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3300,Z6658,Z3300,Z3300⟩⟩,⟨⟨Z581,(R Z4406 u56 56),Z581,Z581⟩,⟨(R u29 Z1555 29),Z5101,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z6052,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R (R Z7407 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z985 u84 84),Z4756,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1853,(R Z5309 u56 56),Z1853,Z1853⟩,⟨Z2787,(R (R Z6313 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z322 u39 39),Z4084,(R (R Z7611 u64 64) u104 104),(R Z322 u39 39)⟩,⟨Z1304,(R Z4864 u56 56),Z1304,Z1304⟩,⟨Z2185,Z5457,Z2185,Z2185⟩,⟨(R u124 Z3080 124),Z6506,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z495,(R Z4237 u56 56),Z495,Z495⟩,⟨(R u124 Z1446 124),Z4991,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2385 45),Z5710,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,Z6758,Z3339,Z3339⟩⟩,⟨⟨(R Z614 u80 80),Z4465,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1593 93),Z5131,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),Z6094,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,(R (R Z7080 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z722,Z4528,Z722,Z722⟩,⟨(R Z1733 u38 38),(R (R Z5198 u20 20) u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2603 113),Z6164,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z182,Z3980,(R (R (R Z7453 u16 16) u80 80) u104 104),Z182⟩,⟨Z1128,(R (R Z4787 u20 20) u84 84),Z1128,Z1128⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R Z5342 u20 20) u84 84),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2835,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z353,Z4137,Z7750,Z353⟩,⟨Z1352,Z4922,Z1352,Z1352⟩,⟨(R u43 Z2251 43),(R Z5528 u56 56),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3100 124),(R Z6568 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4287 u20 20) u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1492 93),Z5058,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2482 u104 104),Z5974,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3451,(R Z6805 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R (R Z7301 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4656,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1810 103),Z5224,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6208,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z255,Z4022,(R (R Z7477 u16 16) u80 80),Z255⟩,⟨Z1161,Z4813,Z1161,Z1161⟩,⟨(R u45 (R u43 Z2084 43) 45),(R (R Z5377 u20 20) u84 84),(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,⟨Z2946,Z6388,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4173 u56 56),(R Z7831 u64 64),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1376,(R (R Z4945 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u45 Z2298 45),Z5591,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6614 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z562 u107 107),Z4341,(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u29 Z1508 29),(R (R Z5081 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z6016,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,(R Z6856 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,Z7356,(R u1 Z89 1)⟩,⟨Z934,Z4738,Z934,Z934⟩,⟨Z1832,Z5258,Z1832,Z1832⟩,⟨Z2734,Z6276,Z2734,Z2734⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4060 u20 20) u84 84),Z7529,(R u102 Z288 102)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z4839,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2166,Z5431,Z2166,Z2166⟩,⟨(R u43 Z3011 43),Z6432,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z471,Z4204,Z471,Z471⟩,⟨Z1412,Z4969,Z1412,Z1412⟩,⟨(R u45 Z2333 45),(R Z5649 u56 56),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3314 u126 126),Z6696,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4422,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1565 29),Z5105,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z6066,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3582,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),(R Z4764 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R Z5316 u20 20) u84 84),Z1860,Z1860⟩,⟨Z2815,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z329,Z4104,(R Z7696 u64 64),Z329⟩,⟨Z1317,(R Z4894 u56 56),Z1317,Z1317⟩,⟨(R u43 Z2191 43),Z5466,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u124 Z3084 124),Z6524,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z499,Z4250,Z499,Z499⟩,⟨(R u124 Z1455 124),(R Z4998 u56 56),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2398 45),(R Z5734 u56 56),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3357,Z6769,Z3357,Z3357⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4469,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u24 Z1617 24),Z5143,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2555 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3637,Z7086,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,Z7251,(R u65 Z28 65)⟩,⟨(R Z747 u16 16),(R Z4539 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1737 u38 38),(R (R Z5207 u20 20) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2613 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z3988 u20 20) u84 84),(R (R Z7459 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R Z1143 u88 88),(R (R Z4794 u20 20) u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z5351 u20 20) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2877,Z6358,Z2877,Z2877⟩⟩,⟨⟨(R u24 Z359 24),Z4143,(R (R Z7775 u64 64) u104 104),(R u24 Z359 24)⟩,⟨Z1356,Z4926,Z1356,Z1356⟩,⟨Z2260,Z5537,Z2260,Z2260⟩,⟨(R u124 Z3104 124),Z6578,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z529,(R (R Z4296 u20 20) u84 84),Z529,Z529⟩,⟨(R u93 Z1496 93),Z5062,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5988,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3458,Z6830,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,Z7307,(R u1 Z45 1)⟩,⟨Z883,Z4670,Z883,Z883⟩,⟨Z1820,Z5234,Z1820,Z1820⟩,⟨(R u124 Z2665 124),(R (R Z6234 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z270 u38 38),Z4032,(R (R Z7486 u16 16) u80 80),(R Z270 u38 38)⟩,⟨Z1193,Z4819,Z1193,Z1193⟩,⟨(R Z2133 u107 107),(R (R Z5402 u20 20) u84 84),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u62 Z2964 62),(R Z6397 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4187,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1383,Z4952,Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z5601,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,(R Z6624 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z567,Z4366,Z567,Z567⟩,⟨(R u93 Z1528 93),Z5088,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),Z6034,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,(R Z6868 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R (R Z7398 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z959 u20 20),Z4744,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1836,Z5267,Z1836,Z1836⟩,⟨(R u102 Z2763 102),(R (R Z6296 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u102 Z292 102),Z4074,(R Z7538 u64 64),(R u102 Z292 102)⟩,⟨(R u29 Z1255 29),Z4848,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2175,Z5438,Z2175,Z2175⟩,⟨(R u124 Z3029 124),Z6442,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z477,Z4211,Z477,Z477⟩,⟨Z1419,Z4978,Z1419,Z1419⟩,⟨(R u109 Z2356 109),(R Z5659 u56 56),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3320,Z6729,Z3320,Z3320⟩⟩,⟨⟨Z599,Z4430,Z599,Z599⟩,⟨(R u29 Z1569 29),Z5115,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),Z6074,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3595,(R (R Z7015 u64 64) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3876,(R (R Z7435 u16 16) u80 80),Z141⟩,⟨(R u93 Z1082 93),Z4770,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u104 104),(R (R (R Z5323 u20 20) u56 56) u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2819 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4108 u56 56),(R (R Z7711 u64 64) u104 104),(R u103 Z333 103)⟩,⟨Z1327,(R (R Z4905 u20 20) u84 84),Z1327,Z1327⟩,⟨(R u43 Z2199 43),Z5493,(R u43 Z2199 43),(R u43 Z2199 43)⟩,⟨(R u124 Z3088 124),(R Z6538 u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z503,(R (R Z4256 u20 20) u84 84),Z503,Z503⟩,⟨(R u29 Z1471 29),Z5007,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5749 u56 56),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3375,Z6773,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4486,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1655 u80 80),(R Z5153 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,Z6130,Z2574,Z2574⟩,⟨Z3644,Z7093,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38674 ok38674)
