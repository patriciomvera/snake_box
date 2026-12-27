import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s33212 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440913) (lf 8560027923010472411158) (lf 90117)) (node (lf 8707655931444491223180) (lf 116553870327875) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035937878814244998) (lf 963869283820683316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258149) (lf 1130533264412213352) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3391821) (lf 9076626836764408348708) (lf 11476787339)) (node (lf 12282405043) (lf 1135006070465789968) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 1135012667536048192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 1071946880395362340) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3383707) (lf 8781478938181588418608) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9150404802561591132190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 137998239858702) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 5534662810227242549260) (lf 2007157) (lf 2007157))) (node (node (lf 6778363941) (lf 864786796906020910) (lf 1071971067906162768) (lf 6778363941)) (node (lf 4362592311) (lf 9150539918246993887276) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 1130538756467507222) (lf 8389402717) (lf 8389402717)) (node (lf 8120901689) (lf 6789194530728616263694) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1335435) (lf 3211559) (lf 7305739397988488773654) (lf 1335435)) (node (lf 97318524477583) (lf 1117010363385823267) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 9298059833138968330294) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 882782501905924108) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13758734477) (lf 3539287) (lf 8560226089090658467876) (lf 13758734477)) (node (lf 134702591025331) (lf 1008916274136809488) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412361) (lf 9298276015816687157320) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930598572) (lf 936845488643768368) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 963857191810515078) (lf 112155286593552) (lf 1071953475720118320) (lf 963857191810515078)) (node (lf 532537) (lf 9150503881753393463326) (lf 532537) (lf 532537)) (node (lf 103367511432038389123694614) (lf 138005219180662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028053) (lf 7674584201973245181964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 127005338427527) (lf 98966986162228) (lf 9076861061328427384936) (lf 127005338427527)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 1130534359494672422) (lf 6510338127) (lf 6510338127)) (node (lf 8389566573) (lf 8560181040999756775438) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 8781695096670051434518) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 136352529055856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 9298276005921082507318) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 1044913188003184654) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 3539297) (lf 7305703377987562766374) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 1008922871206674448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553310987325458780586000) (lf 116555749425230) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040935598) (lf 891820487486259268) (lf 16040935598) (lf 16040935598))) (node (node (lf 1548429) (lf 136350381572112) (lf 9002947957855609290808) (lf 1548429)) (node (lf 417835) (lf 1116979577060458526) (lf 417835) (lf 417835)) (node (lf 5973401685) (lf 1130500273023090702) (lf 5973401685) (lf 5973401685)) (node (lf 8121147447) (lf 9076734909961325903884) (lf 8121147447) (lf 8121147447))) (node (node (lf 1333096279248781348) (lf 918839882200670272) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1728707) (lf 1135002771931119662) (lf 1728707) (lf 1728707)) (node (lf 6510321745) (lf 138001058037816) (lf 6510321745) (lf 6510321745)) (node (lf 991345) (lf 675621313871790100) (lf 991345) (lf 991345)))) (node (node (node (lf 10134610055) (lf 3440961) (lf 7231916400593078714404) (lf 10134610055)) (node (lf 62126769446957) (lf 954857684640038928) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323595) (lf 1008911876090347584) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108541542600) (lf 882787999464062998) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675923) (lf 3285391) (lf 8560181054193896308774) (lf 1543675923)) (node (lf 105015777091735) (lf 7084333437505344225310) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 9298167936022699835476) (lf 14430134419) (lf 14430134419)) (node (lf 7584194641) (lf 1044949471886901328) (lf 7584194641) (lf 7584194641))) (node (node (lf 1581215) (lf 86868935335966) (lf 1062957271447437380) (lf 1581215)) (node (lf 4362575917) (lf 864785691690139692) (lf 4362575917) (lf 4362575917)) (node (lf 614427) (lf 1130517865612050452) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 9076473702282449567758) (lf 2039929) (lf 2039929))) (node (node (lf 90673421238059478307651620) (lf 109964249645128) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412634141899923931268) (lf 9150404814656219037748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1130531063107223622) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 6789194534027151147028) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 9076536757075279380502) (lf 155659)) (node (lf 1433647) (lf 13087146062) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 1116991671688364084) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 1130534364192292972) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740152582155) (lf 3457359) (lf 8560172045895129923620) (lf 24740152582155)) (node (lf 16308953267) (lf 100063074762768) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806735) (lf 918844282663174216) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630956) (lf 828753600028540966) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5838725143) (lf 86865915133968) (lf 8707746005082144538672) (lf 5838725143)) (node (lf 3825655861) (lf 864777995108745246) (lf 3825655861) (lf 3825655861)) (node (lf 990909030104334484) (lf 137999850471462) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528305913909) (lf 6051198665889813790732) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125905692565637) (lf 1008901984982138926) (lf 9076843033735778336848) (lf 125905692565637)) (node (lf 4228309039) (lf 9150593961442522431532) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (node (lf 136905775456441) (lf 792711605648752654) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 8781478923887937257494) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 123156241973344) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 100063074959414) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 1044912088491556876) (lf 7047274567) (lf 7047274567))) (node (node (lf 25839664226311) (lf 3391835) (lf 9076734923155465437220) (lf 25839664226311)) (node (lf 103916265447573) (lf 954875276826345488) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412305) (lf 1135019264605536332) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135037413527748780) (lf 1071953477465129008) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3825393685) (lf 5235040272) (lf 8781695110963702595632) (lf 3825393685)) (node (lf 136901614297269) (lf 1008893184392675358) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653068487) (lf 1130494775330652172) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641074869) (lf 9002749775282748817420) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1035927981061849222) (lf 1135006073083625524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575601) (lf 900815588220796974) (lf 12953575601) (lf 12953575601)) (node (lf 778327) (lf 1130511270421233712) (lf 778327) (lf 778327)) (node (lf 1139548161054703804) (lf 8781587005880947834894) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 26941189365777) (lf 864777994168942608) (lf 26941189365777) (lf 26941189365777)) (node (lf 1053954476615417994) (lf 900825486107148352) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 792714907404861460) (lf 15503777959) (lf 15503777959))) (node (node (lf 95668115988618) (lf 3309923) (lf 8707655927592038826022) (lf 95668115988618)) (node (lf 65424767508503) (lf 117655261069328) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 1117010363385823310) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211053) (lf 1062957273326649412) (lf 7584211053) (lf 7584211053))) (node (node (lf 1302559) (lf 774708756708950046) (lf 1071957873766629432) (lf 1302559)) (node (lf 1564861) (lf 7895990184446622285868) (lf 1564861) (lf 1564861)) (node (lf 6510288981) (lf 137998239465486) (lf 6510288981) (lf 6510288981)) (node (lf 136905775538391) (lf 6051198666989325418510) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3154485291) (lf 954868679756505152) (lf 3154485291) (lf 3154485291)) (node (lf 97926090784102505085681668) (lf 9298113871936450363438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305041) (lf 1130537659237564472) (lf 15101305041) (lf 15101305041)) (node (lf 925761) (lf 6789140490831622602772) (lf 925761) (lf 925761)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 8560081973902582349860) (lf 13355901063)) (node (lf 7583703057) (lf 1135001672419213328) (lf 7583703057) (lf 7583703057)) (node (lf 130305886871693) (lf 8265096213702441074752) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 1044917586049695766) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3195253) (lf 1044926379995103270) (lf 12013723795)) (node (lf 135802102669463) (lf 8264925058224903012382) (lf 135802102669463) (lf 135802102669463)) (node (lf 46734814781461) (lf 1008923971792142422) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584161841) (lf 127552476479576) (lf 7584161841) (lf 7584161841))) (node (node (lf 15033958558) (lf 1134996726899245086) (lf 9076861041537218084932) (lf 15033958558)) (node (lf 8389107757) (lf 9150449846254446313516) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 1130534358286712852) (lf 1810635) (lf 1810635)) (node (lf 8121147497) (lf 7231862345302922264590) (lf 8121147497) (lf 8121147497))) (node (node (lf 97318390292645) (lf 109964249923656) (lf 97318390292645) (lf 97318390292645)) (node (lf 47834058006599) (lf 8265006135112823734324) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 1130538759688732742) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 7674674278363839266836) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 8560036930209727168534) (lf 1204357)) (node (lf 61026049777679) (lf 963886881576763476) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874311) (lf 7822284278442500816950) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 1130538762373087342) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 7674737337554715590692) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 105558351282192) (lf 31339638464533) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 954873079682203720) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 1044926382142717990) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985488019) (lf 98966985670672) (lf 9076689893756261417008) (lf 100615985488019)) (node (lf 466999) (lf 9150449838557864919070) (lf 466999) (lf 466999)) (node (lf 1098999269653250196) (lf 138001863737412) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434528969722038816768052) (lf 6789077436038792790028) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1026915284114751620) (lf 1116988376039227438) (lf 1071984262045827160) (lf 1026915284114751620)) (node (lf 516143) (lf 9298276000423524368428) (lf 516143) (lf 516143)) (node (lf 14832804045) (lf 1130500274633703462) (lf 14832804045) (lf 14832804045)) (node (lf 136905708437688) (lf 7674674275065304383502) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4630618117) (lf 3440941) (lf 8560181045397803286550) (lf 4630618117)) (node (lf 131404458746023) (lf 1117015860944044099) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035209) (lf 954863184077553718) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798663) (lf 738668413341433870) (lf 7986798663) (lf 7986798663))) (node (node (lf 43433863667727) (lf 3539291) (lf 1098968476817227812) (lf 43433863667727)) (node (lf 134702591025301) (lf 1117004865827602448) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 9150548943038434689100) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856700463) (lf 891813890416492600) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 153935386165268) (lf 117653516083216) (lf 9002893914660080746552) (lf 153935386165268)) (node (lf 1116998273120780468) (lf 8265096195010743402526) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 999917328870719638) (lf 1130517865075179532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513108) (lf 747674509863337996) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7046750245) (lf 1008906383028650038) (lf 7046750245) (lf 7046750245)) (node (lf 869299194305118384) (lf 8265060175009817395246) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 778271) (lf 1130531061630828592) (lf 778271) (lf 778271)) (node (lf 974959) (lf 1098956382189322254) (lf 974959) (lf 974959)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 7674593222366639472676) (lf 4764852231)) (node (lf 7583703087) (lf 1008893184392282128) (lf 7583703087) (lf 7583703087)) (node (lf 59928820162629) (lf 7822338327135587500096) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047258185) (lf 1062930885047582740) (lf 7047258185) (lf 7047258185))) (node (node (lf 44533509398543) (lf 3309929) (lf 7305739406784581795878) (lf 44533509398543)) (node (lf 93696104730989123407855654) (lf 1135030259721961488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15034097864) (lf 136347495825486) (lf 15034097864) (lf 15034097864)) (node (lf 62129856913489) (lf 936857583271673926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960982613777399822) (lf 864780749256523806) (lf 8781695115361749106744) (lf 10551960982613777399822)) (node (lf 1564851) (lf 9297942734051098345516) (lf 1564851) (lf 1564851)) (node (lf 8120967257) (lf 1130538755930636302) (lf 8120967257) (lf 8120967257)) (node (lf 136905775308983) (lf 6051207674188580175886) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15772000427) (lf 105560633008192) (lf 15772000427) (lf 15772000427)) (node (lf 117111747322053) (lf 9150593962542034059310) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 138001863344196) (lf 942181) (lf 942181)) (node (lf 8389533793) (lf 738671708655091732) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 109960357789828) (lf 3162439) (lf 9076590807967389319204) (lf 109960357789828)) (node (lf 11879694508) (lf 1008901980485435408) (lf 11879694508) (lf 11879694508)) (node (lf 130306960629957) (lf 8265105220901695832128) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1107967980832997398) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704687637) (lf 3211639) (lf 9076861025044543668262) (lf 5704687637)) (node (lf 105015642742935) (lf 7084360459103108497438) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 1135024762163953750) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 135249057988696) (lf 7986913395) (lf 7986913395))) (node (node (lf 417827) (lf 819749701120606252) (lf 1044943972181147718) (lf 417827)) (node (lf 16980123837) (lf 7822338316140471222316) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 1130504671606538262) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 8560027918612425900046) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 97318390243469) (lf 954875276826345507) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 8265042163909842763828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 1130534362313244752) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 9076861015148939018260) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 7674638250666331865110) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 1135023665269669972) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57730333745221) (lf 9150449851752004452406) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 738667313829806092) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 3424597) (lf 8781541981979301953572) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 105560632983568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 9150593976835685220424) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 1107976776926019622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532423) (lf 105564055535632) (lf 8781587024572645507120) (lf 118208171532423)) (node (lf 4362543157) (lf 900806794409476126) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 138004279656552) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641320629) (lf 6493992581253686394892) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691372583) (lf 98966985883700) (lf 1099008059235991640) (lf 3691372583)) (node (lf 12953575583) (lf 7896026214343152943150) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 1130517866820010022) (lf 1810637) (lf 1810637)) (node (lf 2072827) (lf 9002839848374808018958) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 9076734915458884042774) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 1135030259721961539) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044945627757707400) (lf 9150593966940080570422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577798375) (lf 882783601417551886) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723245044590043146) (lf 3440993) (lf 9076861023945032040484) (lf 81605370723245044590043146)) (node (lf 9002857885867424759972) (lf 7516831760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750363153) (lf 1117004865827897420) (lf 53331750363153) (lf 53331750363153)) (node (lf 110620845065368920025317422) (lf 1062950676256882744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253979) (lf 123158389325840) (lf 9002902921859335503928) (lf 253979)) (node (lf 136352328261812) (lf 9150548917749667250206) (lf 136352328261812) (lf 136352328261812)) (node (lf 9076798001593970114710) (lf 1130534357749841932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298262528114529304756) (lf 828739303156154380) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825606693) (lf 1116992774085738550) (lf 3825606693) (lf 3825606693)) (node (lf 680003) (lf 963865983540903982) (lf 680003) (lf 680003)) (node (lf 123160269340830) (lf 1130538758212337712) (lf 123160269340830) (lf 123160269340830)) (node (lf 1024121) (lf 6051207677487115059220) (lf 1024121) (lf 1024121)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 8781397866791225835556) (lf 9597689991)) (node (lf 4362477613) (lf 783720896249823248) (lf 4362477613) (lf 4362477613)) (node (lf 59928551661581) (lf 9150503900445091135552) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 738672811387944982) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389090457605750796) (lf 3260781) (lf 8707691956389057855526) (lf 10035389090457605750796)) (node (lf 101717107957927) (lf 7084324430306089467934) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 1071965572093034566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14966579351) (lf 954852741804097566) (lf 9076861034940148318264) (lf 14966579351)) (node (lf 2056371) (lf 9297969755648862617644) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 1130500273425743892) (lf 761939) (lf 761939)) (node (lf 1117028513516011702) (lf 7674521152677973508110) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1417261) (lf 1135012667535679552) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 9298276001523035996206) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 1130537660042870852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 7584096321) (lf 9002749779680795328532) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1006739467) (lf 3293511) (lf 828752497295687716) (lf 1006739467)) (node (lf 1466419) (lf 864790088797028368) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 1008911877164236864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 936838891574001700) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 3449251) (lf 7674674293757002055728) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 7084369466302363254814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726246480931749908) (lf 9298276029010826690656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 1071986462813962348) (lf 16577880275) (lf 16577880275))) (node (node (lf 1466531) (lf 1116987276527599660) (lf 9076861042636729712710) (lf 1466531)) (node (lf 1548461) (lf 1008900880974069804) (lf 1548461) (lf 1548461)) (node (lf 1126021967398977738) (lf 1130531059885998102) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 66528306077753) (lf 9076536752677232869390) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 130304812884133) (lf 112157702848579) (lf 130304812884133) (lf 130304812884133)) (node (lf 127007083520135) (lf 9298077846437966217268) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876069) (lf 138004547862616) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 7231862349700968775702) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 8707601875600417259542) (lf 155653)) (node (lf 8707709976289488486540) (lf 117653516173379) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8486466154191170060422) (lf 1008905280094470196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 1130534363923857512) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3457357) (lf 7305793448880598712356) (lf 13624270987)) (node (lf 12148170899) (lf 864791188308672528) (lf 12148170899) (lf 12148170899)) (node (lf 44535523139655) (lf 9298276011418640646208) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722466349) (lf 1098968478159634468) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2080563219) (lf 3473791) (lf 9076626843361478115376) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 9297978755151535980574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 137998642511892) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867123) (lf 6051171644292049518604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88255274414894044026257412) (lf 900815593925050414) (lf 1107999865461997648) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 963864885774172204) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 1130494776941264932) (lf 6241820749) (lf 6241820749)) (node (lf 66527500640313) (lf 7231916388498450808846) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597579) (lf 3227943) (lf 7674674279463350894614) (lf 1597579)) (node (lf 131403519221927) (lf 1117010366271782998) (lf 131403519221927) (lf 131403519221927)) (node (lf 110514274869385) (lf 8265060179407863906358) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 891789701160681484) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3211609) (lf 8707800041680603316260) (lf 918828891447050372)) (node (lf 99517816152213) (lf 109958679560208) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843434569) (lf 1008918473160114252) (lf 62127843434569) (lf 62127843434569)) (node (lf 1067481769849749676) (lf 96766150770736) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963870386419851410) (lf 112161125400592) (lf 1098975073886994480) (lf 963870386419851410)) (node (lf 8120705081) (lf 9298077834343338311710) (lf 8120705081) (lf 8120705081)) (node (lf 135804116164807) (lf 1130481581190922252) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028021) (lf 738667310608580620) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 819750800901554310) (lf 98963563241524) (lf 9076897090125446414440) (lf 819750800901554310)) (node (lf 4362543153) (lf 864786793483468846) (lf 4362543153) (lf 4362543153)) (node (lf 794719) (lf 1130537658029604902) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 8781541969884674048014) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 9076843001849941131286) (lf 13221601413)) (node (lf 1450033) (lf 138549404860528) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 7527172407557188288576) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1071934785767456782) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 3162467) (lf 7674638259462424887334) (lf 783713206178758790)) (node (lf 1499191) (lf 116555749425168) (lf 1499191) (lf 1499191)) (node (lf 101553901283135817486237712) (lf 1117009263874179150) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040902830) (lf 936856483760046148) (lf 16040902830) (lf 16040902830))) (node (node (lf 1810573) (lf 136347495456784) (lf 9076734934150581715000) (lf 1810573)) (node (lf 417819) (lf 1134993975838375966) (lf 417819) (lf 417819)) (node (lf 6510288983) (lf 1130511268139532302) (lf 6510288983) (lf 6510288983)) (node (lf 7986896983) (lf 1044912086343942156) (lf 7986896983) (lf 7986896983))) (node (node (lf 1333122668064800806) (lf 105564055650368) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 1613893) (lf 8265096203806836424750) (lf 1613893) (lf 1613893)) (node (lf 6510288977) (lf 1130531062167699512) (lf 6510288977) (lf 6510288977)) (node (lf 991329) (lf 8559964871516177481748) (lf 991329) (lf 991329)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 7305703376888051138596) (lf 11208351879)) (node (lf 62125695672337) (lf 1008900880973791248) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724082829) (lf 105560633098304) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425608) (lf 891795198718820374) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10134659219) (lf 3309935) (lf 9002902911963730853926) (lf 10134659219)) (node (lf 135802505339063) (lf 7379481342685233922078) (lf 135802505339063) (lf 135802505339063)) (node (lf 8929188018558074372242) (lf 1117009263874408532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194609) (lf 1062963870396416080) (lf 7584194609) (lf 7584194609))) (node (node (lf 1843359) (lf 107212987826206) (lf 1098986069003272260) (lf 1843359)) (node (lf 8389140541) (lf 7896071249239915102252) (lf 8389140541) (lf 8389140541)) (node (lf 12765570287955020955674) (lf 137998642118676) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 66528440393833) (lf 6125057700878335901710) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 90673421184014633310388236) (lf 954873085252239432) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670170696942895236) (lf 7379562419573154644020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 1130533262130511942) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 7674638249566820237332) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 6494001593950499291158) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 136347495546947) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933166964805) (lf 1135006070466281524) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 1130537662727225452) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582149) (lf 3539279) (lf 8707745998485074772004) (lf 24740152582149)) (node (lf 8929043885775664726162) (lf 1135007169977434128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 43435743043599) (lf 1008916274136858696) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016382146554406048989228) (lf 891803994811842598) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838921751) (lf 94568939094032) (lf 891809489148756016) (lf 5838921751)) (node (lf 3825655861) (lf 7822284265248361283614) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269653364884) (lf 96766150443035) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329169461) (lf 6789068428839538032652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229436549) (lf 1008913530592428078) (lf 8781713142954398154832) (lf 125906229436549)) (node (lf 4228309023) (lf 9298167914032467279916) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 1130517866685792292) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 8560081961807954444302) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1089541) (lf 3457321) (lf 9076626829067826954262) (lf 1089541)) (node (lf 96218744414351) (lf 123158389456992) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035269) (lf 1116992771199713334) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 1107962483274858508) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603766799) (lf 3440987) (lf 1044925280483475492) (lf 25840603766799)) (node (lf 134702859493557) (lf 963882476215304208) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843434513) (lf 954875278705459276) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1098975075229401136) (lf 1957999) (lf 1957999))) (node (node (lf 5972877333) (lf 116559171977232) (lf 8781713125362212110384) (lf 5972877333)) (node (lf 136902151184567) (lf 86868935426078) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976533143) (lf 1130500272888872972) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 9076536751577721241612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8486322024707295297670) (lf 864791194952532022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 7822320302841473335342) (lf 12953559225) (lf 12953559225)) (node (lf 6376054815) (lf 1130512369932877872) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054572732) (lf 9076734911060837531662) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1105927) (lf 3522869) (lf 6789149506826970382372) (lf 1105927)) (node (lf 62125695688749) (lf 918821190502694928) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679437) (lf 9150485886046581620800) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 828743704423890964) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95668115988614) (lf 3178857) (lf 9002803832771928522790) (lf 95668115988614)) (node (lf 65424633258007) (lf 1135024762163740688) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159329734856) (lf 123152819290190) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946257) (lf 1071964472581406788) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551816850382935736334) (lf 783715955963707422) (lf 1098979471933505592) (lf 10551816850382935736334)) (node (lf 1548467) (lf 8264925065921484406828) (lf 1548467) (lf 1548467)) (node (lf 5973385289) (lf 1130531059349127182) (lf 5973385289) (lf 5973385289)) (node (lf 136905775538359) (lf 6493920524759159963662) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7181033515) (lf 1008911880586788928) (lf 7181033515) (lf 7181033515)) (node (lf 97926681079912863791333380) (lf 963865985285799982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095056) (lf 1130538758749208632) (lf 123709958095056) (lf 123709958095056)) (node (lf 794689) (lf 7231862348601457147924) (lf 794689) (lf 794689)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 8707655926492527198244) (lf 13356032135)) (node (lf 62126769446929) (lf 864786790262095888) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323589) (lf 954868681635692608) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 1062931984559210518) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 3277173) (lf 1098969576328855590) (lf 14161207443)) (node (lf 100617327796375) (lf 783713204097630238) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610181) (lf 9150593984532266614870) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129454063665) (lf 129751499767896) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 303139) (lf 1134993975838007326) (lf 936857580050448454) (lf 303139)) (node (lf 12953559221) (lf 9298023798844391161900) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 1130537656821645332) (lf 2056413) (lf 2056413)) (node (lf 8121147481) (lf 7305649321597894688782) (lf 8121147481) (lf 8121147481))) (node (node (lf 130304007577771) (lf 112161125417036) (lf 130304007577771) (lf 130304007577771)) (node (lf 98531217821735768226848834) (lf 864790092018352180) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892515) (lf 138002668650576) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 8781478922788425629716) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 9076545764274534137878) (lf 1335429)) (node (lf 91276186993368266130636814) (lf 1008922875703066708) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333745223) (lf 7896071254737473241142) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 639588122027474956) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270128132100) (lf 3293521) (lf 891802892078989348) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 954868679756480528) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465358) (lf 9150539933640156676168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 1062940780652232742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171532435) (lf 107214463729680) (lf 936845485422542896) (lf 118208171532435)) (node (lf 8120639543) (lf 9298023791147809767454) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 138001997955142) (lf 1761367) (lf 1761367)) (node (lf 112434676557187076642734132) (lf 675616915825278988) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1026919682161262724) (lf 1135002774548742190) (lf 1099005860212703320) (lf 1026919682161262724)) (node (lf 516127) (lf 8264952088618760306734) (lf 516127) (lf 516127)) (node (lf 16980353237) (lf 1130504672680280102) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 828740402667782158) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 9002902903167637831702) (lf 4630683653)) (node (lf 131403384938639) (lf 1117015865977405536) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747652) (lf 963870383332311094) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986798631) (lf 747675612596191246) (lf 7986798631) (lf 7986798631))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 1107975676206186532) (lf 81604190059559036492267526)) (node (lf 103915996881045) (lf 1135019264605519888) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395921) (lf 1008918474234003532) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449960495) (lf 936849886690279480) (lf 7449960495) (lf 7449960495))) (node (node (lf 1261056277933637652) (lf 117660831105040) (lf 891813887195267128) (lf 1261056277933637652)) (node (lf 1116998273120780468) (lf 954849989938020382) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108007568553951382) (lf 137998105247756) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040563618513076) (lf 7231916387398939181068) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3825606695) (lf 1008913531129298998) (lf 3825606695) (lf 3825606695)) (node (lf 565315) (lf 918829989012013102) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 1130533260654116912) (lf 15101321431) (lf 15101321431)) (node (lf 7986864223) (lf 1107963581578280974) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 2617434119) (lf 3506487) (lf 747687704002871332) (lf 2617434119)) (node (lf 35737416622097) (lf 86868935032848) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388872717) (lf 7896125303430559924288) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161865) (lf 1071938084302340116) (lf 7584161865) (lf 7584161865))) (node (node (lf 44533509398541) (lf 3178861) (lf 7674674288259443916838) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 136347495825424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 138546787516494) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856913457) (lf 108860778676294) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86441664369572064459407374) (lf 864777994370547742) (lf 9003056044246666379320) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 7527082324569524437036) (lf 1564843) (lf 1564843)) (node (lf 8120901705) (lf 1130485979774369812) (lf 8120901705) (lf 8120901705)) (node (lf 135805189939383) (lf 6493929531958414721038) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745452171) (lf 107215269527616) (lf 11745452171) (lf 11745452171)) (node (lf 125907840344261) (lf 9298167915131978907694) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 1130531062973005892) (lf 942183) (lf 942183)) (node (lf 8389533761) (lf 8560027921910960783380) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 109960357789828) (lf 3211591) (lf 7231952429390097743908) (lf 109960357789828)) (node (lf 105564995961004) (lf 95665028186128) (lf 105564995961004) (lf 105564995961004)) (node (lf 121509793800333) (lf 963875880890449984) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 747687707224096804) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147925139) (lf 3252619) (lf 9076897053841562697766) (lf 12147925139)) (node (lf 135802505322663) (lf 7527082316872943042590) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 9298276023513268551766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1062977064535949416) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 864785697394393132) (lf 1071965570348023878) (lf 1351843)) (node (lf 12685058221) (lf 8265060173910305767468) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 1130511268676403222) (lf 1728715) (lf 1728715)) (node (lf 66528440164409) (lf 8707601871202370748430) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 130304007577765) (lf 954875276826345539) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821735768159698950) (lf 9298059832039456702516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 1130537660848177232) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 6125057705276382412822) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 792716003695263766) (lf 1335431)) (node (lf 97318524510375) (lf 1135023667417153620) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333810761) (lf 9298023804341949300790) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 747674513084563468) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988677) (lf 3490133) (lf 9002902910864219226148) (lf 11610988677)) (node (lf 93091568025198314593222676) (lf 1116998268757737488) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412365) (lf 9298167929425630068808) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307497500845) (lf 828759097586679856) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782210711) (lf 105557613084688) (lf 9002947953457562779696) (lf 118209782210711)) (node (lf 466997) (lf 918821190637289502) (lf 466997) (lf 466997)) (node (lf 65426780905495) (lf 138004548092012) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 6789140486433576091660) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88859811120685952352403462) (lf 98961281540148) (lf 1108015258624950360) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 2072797) (lf 137999850078246) (lf 2072797) (lf 2072797)) (node (lf 2056435) (lf 9076626824669780443150) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 1044917583902081046) (lf 11074084997)) (node (lf 8781442908838841073806) (lf 1135030264486920288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249747592) (lf 9298167919530025418806) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257863) (lf 891790800672309262) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723245044590043142) (lf 3473761) (lf 9076897052742051069988) (lf 81605370723245044590043142)) (node (lf 9002857885867424759956) (lf 136347495546896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843385361) (lf 1135019264605814860) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040935654) (lf 1071957875511640120) (lf 16040935654) (lf 16040935654))) (node (node (lf 1220749) (lf 10939662352) (lf 9076689898154307928120) (lf 1220749)) (node (lf 499755) (lf 1008893185466564638) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 1130538755796418572) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298276040562678857908) (lf 9002839847275296391180) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7046832165) (lf 1135007172595253302) (lf 7046832165) (lf 7046832165)) (node (lf 1614019) (lf 1008901980485697582) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1130511270958104632) (lf 1843297) (lf 1843297)) (node (lf 1024113) (lf 6493929535256949604372) (lf 1024113) (lf 1024113)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 9002758795676143108132) (lf 10134560903)) (node (lf 3288702993) (lf 864785690750451728) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947140) (lf 9298077853035035983936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899593) (lf 747680010642702358) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1225023082331250702) (lf 3309933) (lf 8781478932684030279718) (lf 1225023082331250702)) (node (lf 101717107957911) (lf 8264916051025648255006) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309199059) (lf 9298122900026426048596) (lf 16309199059) (lf 16309199059)) (node (lf 7584194665) (lf 1098987169857306694) (lf 7584194665) (lf 7584194665))) (node (node (lf 12819095695) (lf 954849988058832926) (lf 9076897063737167347768) (lf 12819095695)) (node (lf 2056363) (lf 8264961094718503436332) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 1130504671472320532) (lf 761931) (lf 761931)) (node (lf 9150697582724241866934) (lf 675618015336906766) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26941055131685) (lf 1135014321366990912) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747289221) (lf 7084369478396991160372) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 1130538759554515012) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 9076536755975767752724) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3342663) (lf 8560118002699601379364) (lf 9597722763)) (node (lf 3691421747) (lf 98961281417232) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 9150593972437638709312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478797) (lf 90169081004068) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295670933) (lf 3187075) (lf 828759094365454384) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 819741998834958366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 1135043453861691504) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 1099008060578234476) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 1135001675037114412) (lf 9076870049835984470086) (lf 1351717)) (node (lf 16980091053) (lf 94565516820524) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1130533258909286422) (lf 1810525) (lf 1810525)) (node (lf 66528305946681) (lf 6494001589552452780046) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 130303739076749) (lf 112163273179212) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023044231) (lf 1008905279020580916) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315726437) (lf 138004682096728) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 7305649325995941199894) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286725) (lf 3490065) (lf 8781388851895389683734) (lf 286725)) (node (lf 8707709974640019669132) (lf 10939662414) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575395639430) (lf 9150593965840568942644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 1130537662458789992) (lf 7315693637) (lf 7315693637))) (node (node (lf 909820592747806859) (lf 3490125) (lf 7674728330355460833316) (lf 909820592747806859)) (node (lf 16308936883) (lf 100060793061392) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806791) (lf 918844280381472840) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792233005) (lf 1107975677414391844) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080563207) (lf 3506559) (lf 7674728336952530599984) (lf 2080563207)) (node (lf 1515577) (lf 7379562407478526738462) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 137998776729622) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 6789041407241773760524) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99517413499013) (lf 900827139535339566) (lf 8707908152260916215888) (lf 99517413499013)) (node (lf 4362592287) (lf 9150548925446248644652) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 792723697592205339) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 7305703364793423233038) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1335443) (lf 3309863) (lf 828744800714293270) (lf 1335443)) (node (lf 105015240155279) (lf 1135024764781297750) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035271) (lf 918834387058524214) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 936825697434468364) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3277145) (lf 8781587017975575740452) (lf 1171471)) (node (lf 134702322573477) (lf 1135017065582231568) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523123217) (lf 112157702864972) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135037413930401964) (lf 1044931879700856880) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 963870385950048390) (lf 112155286855696) (lf 1107982273275953200) (lf 963870385950048390)) (node (lf 991289) (lf 954849988058923038) (lf 991289) (lf 991289)) (node (lf 118211661586583) (lf 1130484879725854732) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205973) (lf 8560027917512914272268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1035927981531652258) (lf 107214464221236) (lf 9076870070726705397868) (lf 1035927981531652258)) (node (lf 11806208975238779568176) (lf 9150449847353957941294) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338079) (lf 1130538757541249062) (lf 6510338079) (lf 6510338079)) (node (lf 139104664527037) (lf 9076689875064563744782) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 9076861016248450646038) (lf 11074183301)) (node (lf 3288719405) (lf 138551552344176) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 900825483825446976) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 1107963582786486286) (lf 16577781959) (lf 16577781959))) (node (node (lf 86871016292486) (lf 3195235) (lf 792724799788285990) (lf 86871016292486)) (node (lf 31339772698647) (lf 1135023662652096528) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901350691461298454544) (lf 1008923970718318670) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131407344877742) (lf 107761267048516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14832279693) (lf 138549404860432) (lf 1044936275599753272) (lf 14832279693)) (node (lf 352283) (lf 9298275992726942973982) (lf 352283) (lf 352283)) (node (lf 5973401673) (lf 1130512367651176462) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 9076861010750892507148) (lf 7986667575) (lf 7986667575))) (node (node (lf 1333122668064800804) (lf 105558351306816) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 46734412161093) (lf 954858786031042606) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 1130533261190987832) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 991297) (lf 6125057704176870785044) (lf 991297) (lf 991297)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 7674638258362913259556) (lf 13355835527)) (node (lf 4362477585) (lf 94565516541968) (lf 4362477585) (lf 4362477585)) (node (lf 130305886871749) (lf 1116998268757852224) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355080093896) (lf 936831194992607254) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12013707411) (lf 3482023) (lf 936839987864404006) (lf 12013707411)) (node (lf 101717107859607) (lf 7822203200455068467230) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1135023662652325972) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1071971069651173456) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15101075615) (lf 1116982328389730334) (lf 1107993268392230980) (lf 15101075615)) (node (lf 4094074925) (lf 8265006130714777223212) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 1130531059751780372) (lf 1827037) (lf 1827037)) (node (lf 66528440393817) (lf 6493992582353198022670) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 90673421238059478307651596) (lf 109962102440008) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172895966150788) (lf 864790089736650804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 1130534361642156102) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 792714904183635988) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 6789149499130388987926) (lf 1106053)) (node (lf 61026184060967) (lf 138546787237955) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 7379562420672666271798) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 1130538762238869612) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 3178833) (lf 8781532974780047196196) (lf 42334217707533)) (node (lf 1482805) (lf 900825483422728208) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 109958679609416) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824881924623630434348) (lf 936839991085629478) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 30238650327059) (lf 95668450738192) (lf 8707755012281399296048) (lf 30238650327059)) (node (lf 4362543159) (lf 7896071241543333707806) (lf 4362543159) (lf 4362543159)) (node (lf 1098995421161226388) (lf 138000521560112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434676557187077582389332) (lf 6051207673089068548108) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 810742502000967812) (lf 95668451278894) (lf 9076861048134287851600) (lf 810742502000967812)) (node (lf 516151) (lf 1116987273641852972) (lf 516151) (lf 516151)) (node (lf 16980386013) (lf 1130531060825522212) (lf 16980386013) (lf 16980386013)) (node (lf 136905708437736) (lf 8781442890692871716878) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 882787996242837526) (lf 1409392645)) (node (lf 131403384971431) (lf 1117015860944044067) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455598217) (lf 1135007169977630774) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927751) (lf 666610819303374862) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789811215) (lf 3473755) (lf 1062939679261392932) (lf 43432789811215)) (node (lf 101716973625493) (lf 1008918473160097808) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 9298113888429124780108) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211023) (lf 1107982274484158512) (lf 7584211023) (lf 7584211023))) (node (node (lf 5973155863) (lf 116553870237712) (lf 9076861030542101807152) (lf 5973155863)) (node (lf 136902151184565) (lf 1116979577060179998) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116066455) (lf 1130511268005314572) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 6494001588452941152268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3288653861) (lf 900819991971561526) (lf 3288653861) (lf 3288653861)) (node (lf 12953559217) (lf 900815590502498350) (lf 12953559217) (lf 12953559217)) (node (lf 778319) (lf 1130517867491098672) (lf 778319) (lf 778319)) (node (lf 1139548160517701820) (lf 1044913185855569934) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 7231871364596804927524) (lf 1543626759)) (node (lf 4362477615) (lf 954849988058529808) (lf 4362477615) (lf 4362477615)) (node (lf 44535388921925) (lf 9298059838636526469184) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 936830095480979476) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 3211625) (lf 9076590809066900946982) (lf 26939175854093)) (node (lf 65424633159703) (lf 123152819290128) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027423944) (lf 1117015860944044110) (lf 14027423944) (lf 14027423944)) (node (lf 62129856946225) (lf 1098986070345678916) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10551960965571011592206) (lf 810737553727979550) (lf 1107986671322464312) (lf 10551960965571011592206)) (node (lf 1548459) (lf 783720900679024684) (lf 1548459) (lf 1548459)) (node (lf 8120901717) (lf 1130534357884059662) (lf 8120901717) (lf 8120901717)) (node (lf 136905775440087) (lf 6789068429939049660430) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11745468587) (lf 1008913531800387648) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 9150548926545760272430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1130512371275055172) (lf 843877) (lf 843877)) (node (lf 8389599345) (lf 7305649324896429572116) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 9195012228) (lf 3260741) (lf 8781442902787499622436) (lf 9195012228)) (node (lf 106114751783085) (lf 900815587817930768) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 9150539929242110165056) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 1071939183813967894) (lf 16040960235) (lf 16040960235))) (node (node (lf 945853788350218387) (lf 3309941) (lf 1107976775717814310) (lf 945853788350218387)) (node (lf 135801968418983) (lf 9150368773764572102686) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972254741) (lf 9298167937122211463254) (lf 48933972254741) (lf 48933972254741)) (node (lf 7583965233) (lf 130851011412056) (lf 7583965233) (lf 7583965233))) (node (node (lf 319523) (lf 783720904101576748) (lf 8560226107782356140102) (lf 319523)) (node (lf 12953559213) (lf 900814490990870572) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (node (lf 8121147449) (lf 7674584203072756809742) (lf 8121147449) (lf 8121147449))) (node (node (lf 130303739125925) (lf 112155421147203) (lf 130303739125925) (lf 130303739125925)) (node (lf 98530627489893313900199942) (lf 9150449850652492824628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 1130531063778312272) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 882786896731209748) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 6789194535126662774806) (lf 1597573)) (node (lf 91277957943850287122169894) (lf 116559172206676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933703852101) (lf 8265006136212335362102) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 666609719791747084) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988683) (lf 3375445) (lf 8560181053094384680996) (lf 11610988683)) (node (lf 93089501971846011145191444) (lf 963875879145439248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929432590) (lf 9298113886230101524552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 1071947979906990118) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145171) (lf 100066497314832) (lf 8560226095687728234544) (lf 118209782145171)) (node (lf 8120639543) (lf 7822320294045380313118) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254343) (lf 138002669043792) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028083) (lf 8559964867118130970636) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 1108013059601662040) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 810743597954924590) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 1130511269750145062) (lf 1810645) (lf 1810645)) (node (lf 136905708339384) (lf 8560117990604973473806) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 936831191771381782) (lf 4630814725)) (node (lf 131404458745999) (lf 1135030259721961507) (lf 131404458745999) (lf 131404458745999)) (node (lf 936859236700815496) (lf 9150548930943806783542) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 6912794663) (lf 792711608869978126) (lf 6912794663) (lf 6912794663))) (node (node (lf 81605370651179753903570950) (lf 3375457) (lf 8707908128071660404772) (lf 81605370651179753903570950)) (node (lf 134702322458773) (lf 117653516173328) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418129) (lf 9150593979034708475980) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 101164197281848) (lf 7449927727) (lf 7449927727))) (node (node (lf 153937533927446) (lf 123156241842192) (lf 8560181064089500958776) (lf 153937533927446)) (node (lf 136351858475188) (lf 9298113863140357341214) (lf 136351858475188) (lf 136351858475188)) (node (lf 1108003719927611542) (lf 1130531059214909452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040563618382004) (lf 792710506137124876) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7046832167) (lf 100066497790006) (lf 7046832167) (lf 7046832167)) (node (lf 581699) (lf 9150503890549486485550) (lf 581699) (lf 581699)) (node (lf 15101321375) (lf 1130534360165761072) (lf 15101321375) (lf 15101321375)) (node (lf 7986864191) (lf 9003056021156922195982) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 8560036937906308562980) (lf 4764917767)) (node (lf 62126769446959) (lf 1116979577059786768) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928820162573) (lf 8265060184905422045248) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121032777) (lf 1098959682066612244) (lf 8121032777) (lf 8121032777))) (node (node (lf 1225005488064806924) (lf 3195245) (lf 828753596807315494) (lf 1225005488064806924)) (node (lf 93696104703966975552176150) (lf 138546787516432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728595) (lf 1135043453861691470) (lf 1728595) (lf 1728595)) (node (lf 7584211025) (lf 1044943974328762438) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671546511) (lf 900827138461597726) (lf 9076843020541638803512) (lf 10671546511)) (node (lf 2056383) (lf 8264952087519248678956) (lf 2056383) (lf 2056383)) (node (lf 103972048137830297584173128) (lf 1130493676355878932) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1117028513516142806) (lf 6789077437138304417806) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 15772016811) (lf 1116998271643877440) (lf 15772016811) (lf 15772016811)) (node (lf 112713432342661) (lf 1116988373153480750) (lf 112713432342661) (lf 112713432342661)) (node (lf 843811) (lf 1130533261996294212) (lf 843811) (lf 843811)) (node (lf 8121098337) (lf 8707601874500905631764) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 13422895238) (lf 3227975) (lf 7305739405685070168100) (lf 13422895238)) (node (lf 12886352046) (lf 1116988373152940048) (lf 12886352046) (lf 12886352046)) (node (lf 130305886822541) (lf 9150548936441364922432) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 792723703497883684) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408787) (lf 3277175) (lf 7231952435987167510576) (lf 14295408787)) (node (lf 135802505322647) (lf 8264952079822667284510) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762089264516544363790356) (lf 1117015860944175200) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 1071984263790706792) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368227) (lf 1008900885470511148) (lf 1098987168514900038) (lf 1368227)) (node (lf 1548469) (lf 918828889500385324) (lf 1548469) (lf 1548469)) (node (lf 2056403) (lf 1130512368188047382) (lf 2056403) (lf 2056403)) (node (lf 8121131113) (lf 8781388847497343172622) (lf 8121131113) (lf 8121131113))) (node (node (lf 130304812916909) (lf 963882476215304259) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023060679) (lf 8265060178308352278580) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 1130538760359821392) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 6493992586751244533782) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 8560081966206000955414) (lf 1597575)) (node (lf 97318524510351) (lf 117655261069379) (lf 97318524510351) (lf 97318524510351)) (node (lf 12101532535098593321030) (lf 7896107283534492270646) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16443547813) (lf 792710509358350348) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758472325) (lf 3424599) (lf 9076689887159191650340) (lf 13758472325)) (node (lf 101716973740197) (lf 1135012667535654928) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434573) (lf 1117002666804641864) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127393965) (lf 882802293115224112) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145159) (lf 109962102112272) (lf 1044931877553242160) (lf 118209782145159)) (node (lf 8120639541) (lf 7822338308443889827870) (lf 8120639541) (lf 8120639541)) (node (lf 103366625961301253300994070) (lf 138004682309742) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 7231862344203410636812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100617059360903) (lf 1008905283517022260) (lf 1108019656671527000) (lf 100617059360903)) (node (lf 12819292319) (lf 9297978763947629002798) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 7674737325460087685134) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 1071939182068957206) (lf 13221568645)) (node (lf 8781505959783715651726) (lf 136350381572208) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249731208) (lf 1116992771199991862) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257831) (lf 936826796946096142) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723245044522893318) (lf 3490145) (lf 6789194543922755797030) (lf 81605370723245044522893318)) (node (lf 9002839869819446395028) (lf 138546787237904) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192721) (lf 9298276018015710412876) (lf 62128917192721) (lf 62128917192721)) (node (lf 131407344877742) (lf 1098979473275912248) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1548437) (lf 7516741648) (lf 936849883469054008) (lf 1548437)) (node (lf 516147) (lf 9150593953745941037086) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 1130493675953225742) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 8560181039900245147660) (lf 2023543) (lf 2023543))) (node (node (lf 7046897701) (lf 900825483422752832) (lf 7046897701) (lf 7046897701)) (node (lf 1630403) (lf 95665028448302) (lf 1630403) (lf 1630403)) (node (lf 6510338137) (lf 1130512370469748792) (lf 6510338137) (lf 6510338137)) (node (lf 1024097) (lf 6789077440436839301140) (lf 1024097) (lf 1024097)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 9076545771971115532324) (lf 11208302727)) (node (lf 7583703085) (lf 900814488306286608) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114947084) (lf 954868679756595264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129425608) (lf 792716006916489238) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1225023082331250700) (lf 3162479) (lf 8560172046994641551398) (lf 1225023082331250700)) (node (lf 135802102669491) (lf 774706004842872862) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916691) (lf 1008922872280514644) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 1107994369112064070) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14966579343) (lf 1008895937332641822) (lf 9076689904751377694788) (lf 14966579343)) (node (lf 1126004373065187498) (lf 7379562415175108132908) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778315) (lf 1130511268542185492) (lf 778315) (lf 778315)) (node (lf 1117028512710705334) (lf 8559964868217642598414) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 59926672416781) (lf 918844286085726280) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 8264961099116549947444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1130517868967493702) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 6494001592850987663380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476770955) (lf 3457353) (lf 8707691955289546227748) (lf 11476770955)) (node (lf 3691405331) (lf 1008905279020367888) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 9298167925027583557696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478765) (lf 1044925282631090212) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136283269) (lf 3219847) (lf 8560118009296671146032) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 8264961087021922041886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 138002668584987) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 1108015259832991852) (lf 16309182643) (lf 16309182643))) (node (node (lf 3557138469) (lf 810743601377476654) (lf 9076897071433748742214) (lf 3557138469)) (node (lf 2072765) (lf 8265096202707324796972) (lf 2072765) (lf 2072765)) (node (lf 6510321749) (lf 1130534358420930582) (lf 6510321749) (lf 6510321749)) (node (lf 8121032793) (lf 6789149494732342476814) (lf 8121032793) (lf 8121032793))) (node (node (lf 6936768500368374268044) (lf 1117004865827602499) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575462789314) (lf 98963563331636) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852597349) (lf 138005084799064) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 7674584207470803320854) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90119) (lf 3522833) (lf 9002749780780306956310) (lf 90119)) (node (lf 8707709976289488437388) (lf 7516831811) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1130538761970434152) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3408207) (lf 882795692824231972) (lf 1155085)) (node (lf 12282388627) (lf 1008906378532012048) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 7822338331533634011208) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016824881924623630630988) (lf 792724803009511462) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3691241495) (lf 89620801110032) (lf 8560172052492199690288) (lf 3691241495)) (node (lf 35737953558581) (lf 7527136360068471586846) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 137999716253732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867061) (lf 639588118806249484) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229502117) (lf 95668451000366) (lf 8781695128555888640080) (lf 125906229502117)) (node (lf 532543) (lf 1008900882047959084) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 1130500274499485732) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554745) (lf 7674638246268285353998) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1597587) (lf 3326247) (lf 8560117995003019984918) (lf 1597587)) (node (lf 131404458762415) (lf 1135024762163740739) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614601) (lf 963870381587415094) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986815079) (lf 76974941470732) (lf 7986815079) (lf 7986815079))) (node (node (lf 25839664226315) (lf 3359067) (lf 9002947946860493013028) (lf 25839664226315)) (node (lf 134702322573461) (lf 112155421147152) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192783) (lf 1117004865827618892) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298226494919463764140) (lf 1062946278210371632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870386419851398) (lf 10939383824) (lf 8707908134668730171440) (lf 963870386419851398)) (node (lf 106115288719541) (lf 963857187447881758) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 1130493675819008012) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205941) (lf 8781388846397831544844) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1035923583015338118) (lf 1116991674574110772) (lf 9076897092324469669996) (lf 1035923583015338118)) (node (lf 12953575609) (lf 9298023799943902789678) (lf 12953575609) (lf 12953575609)) (node (lf 6376054863) (lf 1130504673351368752) (lf 6376054863) (lf 6376054863)) (node (lf 1139548161054703836) (lf 936826793724870670) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221666949) (lf 3473717) (lf 9076897045045469675542) (lf 13221666949)) (node (lf 35737416622125) (lf 1135043456478969976) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772246155) (lf 8265042170506912530496) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 675621317093015572) (lf 16577781927) (lf 16577781927))) (node (node (lf 95667109314694) (lf 3228003) (lf 8560081975002093977638) (lf 95667109314694)) (node (lf 65424767508519) (lf 1008923970718318608) (lf 65424767508519) (lf 65424767508519)) (node (lf 101553901350691461164236816) (lf 117655261069390) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856946281) (lf 1044942874817134660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120958896734348) (lf 138546787147792) (lf 1062950674377670712) (lf 120958896734348)) (node (lf 11584834534455200006170) (lf 7084333445201925619756) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8120901719) (lf 1130517865209397262) (lf 8120901719) (lf 8120901719)) (node (lf 113038991888536552793096246) (lf 5534689832924518449166) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1400875) (lf 954868685058244672) (lf 1400875) (lf 1400875)) (node (lf 97926681115943860034904130) (lf 9150539919346505515054) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321425) (lf 1130534360702631992) (lf 15101321425) (lf 15101321425)) (node (lf 925793) (lf 6493992585651732906004) (lf 925793) (lf 925793)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 792723700276658212) (lf 11208417415)) (node (lf 7583834161) (lf 1116987273641295888) (lf 7583834161) (lf 7583834161)) (node (lf 112713566560397) (lf 1135012667535769664) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355080077512) (lf 82472499609622) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14161191059) (lf 3178869) (lf 8560226090190170095654) (lf 14161191059)) (node (lf 135802102669479) (lf 7895990176750040891422) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972369477) (lf 9298276022413756923988) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584161873) (lf 1107999866670202960) (lf 7584161873) (lf 7584161873))) (node (node (lf 1843393) (lf 1116979577060089886) (lf 9076843027138708570180) (lf 1843393)) (node (lf 8389107765) (lf 864785693971841068) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 1130533258775068692) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 6789140487533087719438) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 90673421238059478307602444) (lf 109958679560259) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 7822284277342989189172) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1130537660177088582) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 7305739396888977145876) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 747680007421476886) (lf 1138821)) (node (lf 61026184060943) (lf 963886874261880899) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933703852103) (lf 7527136373262611120182) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 1130537662861443182) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797105876965343236) (lf 3211601) (lf 9076680879959936892964) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 918839882200645648) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465414) (lf 8265096218100487585864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623227781164) (lf 91268592631846) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 47832447049751) (lf 107214061027344) (lf 9002902917461288992816) (lf 47832447049751)) (node (lf 4362543159) (lf 864777997390446622) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 138001058431032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187077582258228) (lf 6124994649384040972300) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1026919682631049378) (lf 107214061568046) (lf 1062977062656868440) (lf 1026919682631049378)) (node (lf 4228243487) (lf 1135001672419770412) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 1130538757407031332) (lf 1843421) (lf 1843421)) (node (lf 1121531563521933496) (lf 9076590795872761413646) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 7674737329858134196246) (lf 2483134469)) (node (lf 105015105872015) (lf 1117015863829921888) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595131529) (lf 8265096208204882935862) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 675618018558132238) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863553039) (lf 3490139) (lf 1071946878650351652) (lf 43433863553039)) (node (lf 134702591025317) (lf 112157702848528) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 963882477960216652) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584210991) (lf 882806691161735224) (lf 7584210991) (lf 7584210991))) (node (node (lf 5973155861) (lf 116561319460880) (lf 8707746009480191049784) (lf 5973155861)) (node (lf 105565532897460) (lf 1134993975838097438) (lf 105565532897460) (lf 105565532897460)) (node (lf 1108007568553951430) (lf 1130512367516958732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664330421) (lf 7305658327697637818380) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825524773) (lf 100066497511478) (lf 3825524773) (lf 3825524773)) (node (lf 12953526449) (lf 7822338317239982850094) (lf 12953526449) (lf 12953526449)) (node (lf 6375989279) (lf 138000521166896) (lf 6375989279) (lf 6375989279)) (node (lf 9335178535360133824700) (lf 1071934784022446094) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 7305658340891777351716) (lf 2617368583)) (node (lf 3288719377) (lf 963857187447488528) (lf 3288719377) (lf 3288719377)) (node (lf 59928551710789) (lf 918839882334961728) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161895) (lf 81372987981844) (lf 7584161895) (lf 7584161895))) (node (node (lf 44531361898509) (lf 3228009) (lf 7231952430489609371686) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 1117015860944044048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15034097868) (lf 1135030259721961550) (lf 15034097868) (lf 15034097868)) (node (lf 7584211049) (lf 1107993269600436292) (lf 7584211049) (lf 7584211049))) (node (node (lf 10551960982613777399830) (lf 819744752982736926) (lf 8707908139066776682552) (lf 10551960982613777399830)) (node (lf 2056381) (lf 9150368781461153497132) (lf 2056381) (lf 2056381)) (node (lf 6510288969) (lf 1130537656418992142) (lf 6510288969) (lf 6510288969)) (node (lf 136905775440055) (lf 666610816082149390) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11611234443) (lf 105564055928896) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 1008901981559586862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 1130517868833275972) (lf 876645) (lf 876645)) (node (lf 8389599329) (lf 7674584206371291693076) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 109960357789828) (lf 3293509) (lf 9002803831672416895012) (lf 109960357789828)) (node (lf 105564995961004) (lf 918829986595848208) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323533) (lf 9298113881832055013440) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 1098960781578240022) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3162487) (lf 8707908129171172032550) (lf 1220629)) (node (lf 135801968418967) (lf 9297942726354516951070) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327403610133) (lf 1117010363386036310) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 134149546344536) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 810742501865848876) (lf 9076734941847163109446) (lf 352291)) (node (lf 1581245) (lf 9298059827641410191404) (lf 1581245) (lf 1581245)) (node (lf 1827019) (lf 1130500273559961622) (lf 1827019) (lf 1827019)) (node (lf 66528440295513) (lf 738668410120208398) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 130303739125901) (lf 112163272900684) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217785703672605851654) (lf 9298023803242437673012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 1130533262801600592) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1098959680724205588) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 7305703369191469744150) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 116555749425219) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874309) (lf 864791191529979958) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 675616919046504460) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758472331) (lf 3391829) (lf 8707755005684329529380) (lf 13758472331)) (node (lf 93091568025198314593337380) (lf 1008911876090232848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644899552838074382) (lf 1008916275210747976) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590605) (lf 1098969577671262246) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488007) (lf 107214597963792) (lf 8707800048277673082928) (lf 100615985488007)) (node (lf 4362543157) (lf 8265042151815214858270) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 16845439064) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641320661) (lf 6125057699778824273932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1368103) (lf 864790095440904244) (lf 1071986461069115480) (lf 1368103)) (node (lf 12953575599) (lf 9150395804158429397038) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 1130512369261789222) (lf 16980353229) (lf 16980353229)) (node (lf 136905574121656) (lf 8781478919489890746382) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 8560226081394077073430) (lf 9463472261)) (node (lf 7010555477762724118670) (lf 1135030262339436640) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 1008906379606097974) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 828740405889007630) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723237347941498886) (lf 3408225) (lf 8781695104366632828964) (lf 81605370723237347941498886)) (node (lf 6936804533563976614036) (lf 123151745400848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192777) (lf 9298167931624653324364) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 1044936277747367992) (lf 7449731119) (lf 7449731119))) (node (node (lf 153937533927444) (lf 123151745310736) (lf 8707755016679445807160) (lf 153937533927444)) (node (lf 136352328261814) (lf 963857189192777758) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568553853078) (lf 1130533258238197772) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150688575524852891828) (lf 9002803818478277361676) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7046897703) (lf 107214598438966) (lf 7046897703) (lf 7046897703)) (node (lf 614467) (lf 954858784151945262) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 1130537658700693552) (lf 14967038111) (lf 14967038111)) (node (lf 1720439936224313406) (lf 9076861011850404134926) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 62125695688721) (lf 1134993975837704208) (lf 62125695688721) (lf 62125695688721)) (node (lf 59929625468997) (lf 918839884616663104) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751488355205487820872) (lf 1107966881321369620) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1225023080250851340) (lf 3244397) (lf 8560118003799113007142) (lf 1225023080250851340)) (node (lf 93696104730989123407757334) (lf 1135043453861691408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167571) (lf 963886876006727764) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 1062958372838277190) (lf 7584210993) (lf 7584210993))) (node (node (lf 12819095703) (lf 89620801503262) (lf 9003074058645175894072) (lf 12819095703)) (node (lf 1466539) (lf 810742498443296812) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 1130494775867523092) (lf 778333) (lf 778333)) (node (lf 1117028513516142774) (lf 7305586271203111387150) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 8633859947400709554314) (lf 1135012670153392192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377215173) (lf 1135002771931398190) (lf 125908377215173) (lf 125908377215173)) (node (lf 942147) (lf 1130534361507938372) (lf 942147) (lf 942147)) (node (lf 8121098305) (lf 8781388850795878055956) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 13422895236) (lf 3260743) (lf 7674674287159932289060) (lf 13422895236)) (node (lf 12886352044) (lf 1135002771930857488) (lf 12886352044) (lf 12886352044)) (node (lf 8707854109071898132676) (lf 9298122889031309770816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 828752500516913188) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147925125) (lf 3309943) (lf 7305739412282139934768) (lf 12147925125)) (node (lf 135801968320663) (lf 810734801861902366) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632852) (lf 1135030259722092640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 1108013060809736296) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 1008913530458210348) (lf 9076843028238220197958) (lf 1400995)) (node (lf 16980091061) (lf 9150503889449974857772) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1130517865746268182) (lf 2056395) (lf 2056395)) (node (lf 66528306077785) (lf 9002749776382260445198) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 130304007577741) (lf 112161125695564) (lf 130304007577741) (lf 130304007577741)) (node (lf 118210990497927) (lf 918833287546896436) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 138004279394392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162383) (lf 6789140491931134230550) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 9076590800270807924758) (lf 1204363)) (node (lf 105015240155303) (lf 117660831318102) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455614661) (lf 8265042165009354391606) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 828739306377379852) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3490135) (lf 936838888352776228) (lf 112711552835717)) (node (lf 101716973740181) (lf 918844280247222288) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523155985) (lf 1135017065582559304) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135037413930598604) (lf 891809492369981488) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 819742003734659206) (lf 109964249595920) (lf 1062946276331159600) (lf 819742003734659206)) (node (lf 8120639541) (lf 918821192918990878) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 138005084962932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028069) (lf 7305649320498383061004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 127005875364007) (lf 1008913530995081268) (lf 8781713156148537688168) (lf 127005875364007)) (node (lf 12819226783) (lf 864786791201767470) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 1130533259983028262) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 891790797451083790) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 1098960780235833366) (lf 10000375941)) (node (lf 8781505959783715618958) (lf 136347495825475) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 1135007169977909302) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 78074453098510) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 3514795) (lf 7231916401692590342182) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 963886874261880848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553901350691461298487368) (lf 963886874261880910) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 131407344877742) (lf 1107986672530669624) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1810581) (lf 13087146000) (lf 8560226100085774745656) (lf 1810581)) (node (lf 516123) (lf 9298167906335885885470) (lf 516123) (lf 516123)) (node (lf 66526426882133) (lf 1130494775464869902) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 8781587004781436207116) (lf 8121147479) (lf 8121147479))) (node (node (lf 7046897713) (lf 900827140743299136) (lf 7046897713) (lf 7046897713)) (node (lf 1663171) (lf 1116988373153202222) (lf 1663171) (lf 1663171)) (node (lf 53332555800657) (lf 1130517868027969592) (lf 53332555800657) (lf 53332555800657)) (node (lf 1024065) (lf 7674521155976508391444) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 6789194542823244169252) (lf 13355786375)) (node (lf 35737416605713) (lf 918828887084204048) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082885) (lf 963875879145553984) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355080093924) (lf 828744803935518742) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1204243) (lf 3244399) (lf 891803991590617126) (lf 1204243)) (node (lf 105015777091751) (lf 9297933719155262193694) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309215443) (lf 9150593983432754987092) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695729) (lf 114358336815184) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 999903581552427150) (lf 89620801781790) (lf 9076734940747651481668) (lf 999903581552427150)) (node (lf 4362575925) (lf 7527136367765052981292) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 1130512368053829652) (lf 680011) (lf 680011)) (node (lf 1112522164304265398) (lf 8781325797102559870990) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 59926403915789) (lf 918844288233209928) (lf 59926403915789) (lf 59926403915789)) (node (lf 7822338331541218279556) (lf 819754095744565300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 138001997561926) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 6789149498030877360148) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624254603) (lf 3375437) (lf 8781478931584518651940) (lf 13624254603)) (node (lf 7717969971) (lf 98963563118608) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 1116998268758130752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 1062939681140604964) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 954862087049461892) (lf 3416479) (lf 8707691961886615994416) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 819742001116659742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319253) (lf 137998105640972) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 1099009160089862254) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020201989) (lf 819750800632234030) (lf 1044949469739286608) (lf 3020201989)) (node (lf 1564735) (lf 954857686519414828) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1130537656955863062) (lf 6510321741) (lf 6510321741)) (node (lf 8121032761) (lf 7674593210272011567118) (lf 8121032761) (lf 8121032761))) (node (node (lf 8707709976289488486564) (lf 116559171977294) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 963880284776317062) (lf 954862084565925940) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258181) (lf 138005219033176) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 738672808166719510) (lf 3408145) (lf 3408145)))))))
set_option maxRecDepth 524288 in
private def p33212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15bc297530786ae08da982cfcf260700e40365301806e01b297fc34d046d4bf601b806ea5df10bc97752f38776010c97948f790f223dc3a352fb85d2048a97cc2e9066d0aa6154829f06b94bde335868aa35b19ac8d652f582aa0312965d2cb10f14bce23a83e088e711cc2338578a5c7184497152f18a4615e20aec15d01890bce37b835c85db0bb4179835c918b108433047a591fa23142ec41eb8d3e1a8c3d281ea91ef22cc47b47e58fca21ba477c8fb11dd4bbe3088662a5db21e435c88b311c54bae28282b10e6d4ba609d8f20a5cf183432f52e5841a1ae2971c4210cb94b8617381a8a5bf1bcc3ab52dd83aa0d7296dc63d24794b6647f88b70b894b5e0ba81a8a5ab0ed4318851507e14b4e111923aa5a31bc43a352cf913e21ca966c2b101fd4b2e4598824a57f21e495f8656a59315bc23b52c791662094962c19b2587082413a52c183ee11d405152bf9166234295ec87111954aee17490a8a5730ecc30384eb079949be0aa81228a6f0ef4211926e8a6b14d42b68536a56f01ac8fb52b589b214ca959c6f30c3617da958c4ed07991b0e1dd86c2860318c428d83f085ff0bfc1a88300a55f183c3c58662a55b013403c800aa55723cc3fd52a98022003408f52a7801a0482952c6f30f0e1d6a1fec3bd07f90b060328400857b0b041a582bc913b01ac44e4127806e01b400b80a28247049c00c81228e7705cc020818c8e6b0c941908bec8d531cec2ef87348d4b1aa42ee86a4a54713242c584809067239441952a18e0e1c24637483790ca20da94fc1c9042d4a7627e8578a53719b435e52998de61cca94bc2e31f6b0b741ae4fb187360be27cacfb11f293e6607181209f2b3e4c7ca87771f313ec67da87830ef23ec27dacfad0ef63ed294ac4ab097a12d4651529381c603fa948c0fb05751d7603d80a28eb31d642f3875ca22f445c88c86c7222949461cb9250a51f0eec2c4858b07c9214647c8850a51b1d5c3aa82f70a614a2e1748530a513136c37f528790e623a647e88e8a50b01ec062528382ee073c0145281803617da93fc63507df0ed41f7515ba2b61de43bb914ca2b7456c3c1919ca4fb0ed402b83f091d72384475527b85020d723b3c7670eca451293cc1750c8617da93bc64300ba069a92fc05924bd224e4598892a4eb21c44465235803248d2939c7631be949c60e68236913323e444c526f807a0f8a936c5f70f361be42bc526b82d600bc3008182a4d318dc32f526799d22b242548cc687970ecc1e543eb876a0faa438c8fb10e1499602d806ea4c31e6c9305263876617fc20b83ca83d707ac1ae52618dea15e292fc1cd0102030a92ec72f0f55496e25980d8a4b316441e88478a4af04e41c58107029d495609c838f01620542929c72b0e3617da928c1cd04da08f228fc51f0fd2204a927c7bb0f7233d2926c7bb1675492e9248c790f7631f2924c7c90f7e33da3d6c5970f5900263cc87ab0f5a1bcc30a85f680070024001924788a6023a922c17300761874157819280ef01dc0068074a487011c1ef5241803e00642db80c48fc3002c3f087de8ce719cc224440580d2101245cc8b9101323e44044405877a14b43228404a47f18441ee523d82ea0b940d4450189f614042bc523b82ea18f40d35239810208ac061523782aa048491ac01f018948ce2c78168a4630a241ae522f8b2211f2916c7290f2548ae1de84250c76100a914c28105f5489e02380fea287489c89e913f0ede450a913d22722fe1dcc8c452278f061dc48c1522581c60492911c4d90af1237647d88dc8fcb1f9447652219a9a15e240dc81b1199487e20f9208a43b187c02483e0a43722cc437521982aa047c00f80c2903723f440d521782aa032290ac425242718ec904521181ca0d728fec15523f9483e10f821b06b9229647088a48107020c062520d8af20d3c0a343ff877a0ffa905d1e7087148261de8400a40f19043248238a3ef0ef48fb52058f8e1ef45c751ef872e0ec2407d1ef101d480e0a3856b06b9480624891ff8fd620528fec0c523f7007c08f51f98cda1aea8fbc649080147d632381a8835705d40d551f381d2047a8f8c0e3023d47be48088b4a3db03e407a8028a3d7164428451e98c8a479e1de8404a3cb0ef43248404a3c705d432481aaa3c3162c2648478a3bf21ac3fac8f30fe9235e47988d69097162c23c47ef8fde212a8eec7990f59227e47e8868913b19240d4488991ae23cc43547eb8fd62222417c8ff105d1fa63f4889c90a7227c45f8852a3b70db48e448a390d223f445151ad8bb246b443351d990d223f446651d78c7e1aea333c1cd0471199633285db0ccd47562f385ed0d75474e2ed85dd0d75474631f8756a39f0c0c8e6c3570481472e0bb817906b947260e68202903f207c551825f16d9471e2228578a38b1e641bd869d0f5d470e00780c4a383018406248058fd6200c06c47ed8fda20128dfc29910be210e47f8842a37b0efc1e08578a377135c28f51b9813e06141024a5d8502230e0e6837306b9207e130826b14b91b0e30d83e28d8323ec40f40cb8d82179436140c98192005c065483f8fde20fa3eec7dd11861762481c9031077239441d4839920220e28dbc0e3005146d626c850aa36721748d8c901101d46be4828817917e205a8d6c8fb118546ae2218476a35346a465c849b19a146a625384b1194d) (ReplayFast.packedGroup 6 0x53609c814c833705b40cd43f1876a0fc21f6c3b507d90fce1da83f290cb10649aa481990ca2062403c865100d22c645f88bc913722fc44d4885917e2212406c8bf10191f8e45987e290f322cc43c488391ca220a43ec8e510f920ae472882a90072394401484591f22112414c8f91051215e47f88568fb723fc3ed488191fe220242cc90110b12136480884c915b238447a489191e622423f9c8fd0fe5002e47d800a8bb323242ec48ab918e17622b1c8b10ac522a64558562914f22b42b14859914e158a42bc8a90ac50d1e42c83468fb7215c1a3400b8fb6002a3f1c7e3001548f631a8057090e0fba91cc64107f914460288510a43b016c98042c1877a0b028fac79b2511478e02b927e8ce70efc33947ad8f321eb28e2c5af24a942a61dd9242a14f0eec91f509f80ce48f2848c06324711bfe3cd86fe83af05dc0eb41a782ea069a0d2c175034911261df8448832b05cc0ca419382e6064a0c7c173031d06460b98190834705d40d143df87760f7a1f2c3bb07c919de3ce86768f571e643d547a98f321ea23d3c7990f4d100e1de8402851705e414544e38782138a0c6c17303191ebe3cc87ae87c30eec1f043dd87760f72842c06723e941de322932aa0cb019c96d505180d6478a7e7c3bb24393db62cb91c49cf3014402b8f629b1711b41f0486986ae0d4c17d40bd866a0dac19b407580ea424405e8e791f9e016c028886890df13642974075a57639e47e7805b00ea4ce498940759cf23f3c02d807510d33db4434806c80eb3f3c20290a920a201d40da9065036e41dc73c92ef0846421484f840700b6013c437930491db1fdc433486f80ea17fc73c8fcf00b6362c9aa84ed258e21bc161806d075e22cc954832f11da055c146935b0542429c3788710a58f01d4315816d26aa21bc1d792c6a5774aec84f52cd8b9e1ae295dcfcf00ea1e0c3b7877720ee42a4853852d0c8a0ba49524ffd89ca4b32103c05d02ea08840d3420184020d341034fcfa13e39e47e7805d25763ff27e7cffd20a2427c0958fcf00a602f473c803926cb017c03648af8d8e195a118c563068e08c445752b188324ac29b1c05f00dd4d8602f9208a6bf01e405b535580664ac28fbc6412411429602f91f6817b02f49aa8074a14719b434f4f21a59e0fba05ece7900ea193405e8ffd00b601dc3fdc06d007a10ca116c039264502f603a9091213e104c31483b51cf2193428b812b025a0fc47e7907710f200e4459807700da23442198019017a195c2fe90a70a0a4b3205ece79213e04ac7e7803926be01b402c8f6d00ea424431483b50826145c1f8887511e61fec43c88b3104a04b483b83af045a05b46c586db04ea09dc851820903ee066c79082c3020e01e419780bd053e4d6c246822721494d7e1168075036a4192979c61725e54d7619c935b84ea230c13b532380b601b293bc27504ee29761cd8a5c846322fc42c422da0a24c8c9ad41a980ba05d493b8643045a08c40d4535b9cf23f3c9abc0392687017403653239cf2414402e817526ae216c854909f26464d0a9acc6d30cad4d5e83b812f213d4d563be909e90b70174970482790b6209a9a9c39f02d14d46222847c835306a49a7c2d906b94d3601e806ca6970164037534980b24d1e0369345801e031a9a0c05b26814c8e1729322a68706a432187b121494d06092801100d947d60ba82f723e948de02d9236a387470c036533f82ea0b9c32381a4a67b040c05a52e182ea4b8244bc8ff112d4bae3c392eaa5630ecc2ff92b0a6770ed499d529d83ee09da281c50325390f361d983cca67305d499c533b8a2e0fc244ec17505ce227299cc2e511394cde03291e6a5b34b6444b52eb8de6186c97552e18c8e4b8299ac66f0af14cce0f7835ca66301ac8f2532f8b6e14e2996c05f26354bc629492f0a6570ef4034852d08054ca633d870c80eb39e403a9327880e01da46ac8fd11a94c6630384f10e214bd60a48120a5df01dc73c47f791f61fda46fc8f311bd4ba60ee860508b24bda971c155024121a600792f490ab240442a834680eb01d4434805f1cf142861d7827691ef18ec971486980ea012c8509091076a4c6473c805b00ba3ff4828863511ee21a484f851707e221e44598825258b05b41d7833705864b1247bc6350ec21e243c5909f2152429c28b92d50de20b3447b486980ba414402c8f6d20ca082c025805b1ffa18d40b683b5213e145c1f8887310f223f44598869104a066c16182cd066a42a431c92ef210a04ac7e782b1214e4ae401892e8a64b1bcc3aa53199cf241dc02d93191ff94ab6306866d0d451446316848d07dd01d68508e79080239e48509091076a4c4c03a806d213e10bc008802b007242147e784ed264a4b6c956905100ae18d41f8887311fa21a428883cd214e17e43c5865f24d218e485287b121514c9673c806d00723f3c84f932382563ff2200c3bd0c7610a4200532182ea227298fc75105fd4c763de85548a2300ac01e92b92109143628685670a214c6e01c806ea63304b484f531786da07f298ac7510a694aee09593048fcf1f9c43a52ad8a26145495d81248fcf23cc3fd80b28fbf18d402b816d076a01e410592ad0fce1f8c3ef885b116623f443d88250ff20fc40cd810f01650f8e1dd83e2a62741dc84f812f26094c461f7930f816e4c369558874a61718e432f53098ae6)) (q (ReplayFast.packedGroup 6 0x139491381630652309e5938107184d3ed60db8f67075e3dac28b8d3d00ea2ad490c86e71f693f568ea875e816b01dc0018433007a101c03a80b520aa413c24380510c520fbc43888cb277e415c9918ff31faa033c78b81f708ea049a7ead37d209d02d603b8003086600f403a939920f602d484a848700da016c449d0010a2e2ad40678f25025604ec7e940b5807a01dc03a806d002e006402d80b5090e42647fd8893019e04ac9e948939b120ebc203812b27a6170c3738fb5212e4efc22a88929f6b2b2413a8277021642740e6822703ea3ed4544429f8b1a1e9a05ac3af080e01d405a80cf27a24afc09593d3247a145c43b8871114a232c2aa84e5277e3f54913813b053e0ac46938f290bfa195c368827526b6089c79353d39e3e4f3e09d8fcca57f3fec9e7923d0bf61b7495f53d18b8601d27eacfd525823c2205ac3af009e101c03a80b5247a21d443d92ab1122209c2e184c50dba09d410480b70176066c03c8107279f3c349609002816b0ebc7fd812b1f9a02d4411c13b1e3d02d603c8ab5009e042c08480b52556208c9e648939126131a9e1c4e507c94f062fe8656a0f7000c03b8433007a4f0483d806d00b64f0a9e0c00300ea4f0424381b720e94f0603b8003086600f4036805b002e4e642038075036e41d47fb923d0a2e21c44658ab5019e3c6c960907d277f17ec36e8656a6fb145c55a400380ee101c03a805f0846000c7b1905520b2414c99ed3011e2e033c2e1904d1e2e4ba49be400380ee108c02f840700ea000c7b88f690c5617fc9808f0324c6227c46686570da23dd4839c64123cd000e0b680770846017c03a804f20e6000c855908707664ec49808f23019e01e49318031278a219c7ff87f7267a002a9d8c48923ce1904857400380ee017c20380752762000c981805f2602013c0b693bf278240047e993cf1e494f0602793c1019e3c349e3c12b1e114f069e083af278d4f0643293c0a78f219c3fb827504ee082405d814924660de40a3400380be4c0c02f93010766013c0b693c709124ecc8f386411fae3c9c0198865019e01e400153c7a602013c0b6808f0c564f1c067806d1e120ebc0088865024a219c16186c1279b4b0c0cd53c7a6024f141d7806d1e120044432812110ce05243fb92c30175023e0478f24a78b0ecc03c926300624f1443353bf8912479c3208fd7025640129d8c0770846017c03a9089278e017c9d8805f26023c74067805f26023c7403c862b009e01b40088121024a052416180b52556208c0cd8209274f0ebc13a5073809e05b403b842300be101c03a93bf26ee41cc9d393011e4a023c9e69000811f114c0188079019e0ecc9e287f1011d4f261d980cf00f2114c9e293c8a74f01b401c85ff0c5606dc7e48865113e23349d353cf806601e422993caa0e742240db9072a79b01e4018845327964c0c7e953cb87660384276800b2793219c1e453c7a6064eb47fc53c58fee002c05a92f581be4bd29e1c12d20014f069318f08a77f12249d991e70c8206dc83f53bd8f02417a9ddc12f1e91416624491e70c8241629dcc44b08a2028c9dbc1f721594ed60a480b4a76712248f38641216d4ec624491e70c8242329aac07900624d52476c0b711da0f229d0d3a11f9204ac83c53af9ff63fe4786848700a201e4229936ba6d602da9d6cfcb0256421a931c03124c54b463b087891ef20b3496853ab8c0e0f329d4c10301654e9e3738656a74b419c0958fc6a747419c28c9070a74304a40968fd0a73f18441f0539d8c061e84389539b8df60afa9ccc62b0c6a42529cbc28105714e5631c87890cc54e4e01e9362a72318443078ff9200e00cc95c538f9fee3fcc0d98ff4a71b146c859538b9ffe145480453899fe640040da8ff4a70f017403853858ada172a9c1c6390f0a4c929c0c28701d9362e6c5907b209606d482f5355a6aa498a967d2cf07e14dfe02e88fea13b145c28c909ca6fb00c493184c126f7224443553799e1a145c7915377a0f242ac0db9052a13312242439098a6eb1414361537380be0ffa47ac05f11e94dc62228084a39f0e6c8e7536f890e0144989936d210a18f40d3820901761fe4955889f10ea0fbc2e68631211e3cac22983caa6db01442438f17209a4ba403c80b526d71fe4955889f10ea4da61e585cd07dd4bbe8318f6b1e3e01e4161904f26d2013c10582e901664274955863325dd4da682790750366418a9b3c0d1019e3c62001c86710d6002c3fa8002a6ab002c433532b91da02d2989c051247a21d495580b5017601e41058f18a60b425482781b520c54bbe411819aa5d33c5c229904ca5b741cc2298f1aa5774aec8f152c78c520fba449c89311a14aee93a84c4a5671bac36c90b6a4c7114c931528d8f2e1bcc3ca5289a12604bc7e6527f805a13b422983c8a4bb185c1f05255805a1f82921d0851ef147f68fe9066a47f47543aa5219890e12147ba51fd8a2a41c26c5c90120d206cc82a4901836e06fc82448ff844623f632181a691f70b0c09148f98c92100a47ac63b080507ae30a81ea8fbf03343ef48f38c8e4a32472c0612431238603091fc91930eec6c548c780b201b245fc6cd25d122f61dd92b286030ed418047678ec61d9a459c79924b9052e09c814a82a304e40a8418382d6060a1e3c3b3078d0f261d983c8879f0ecc1e741538272054a0a7c139029d) (ReplayFast.packedGroup 6 0x77404891df0795013e03a807700061e04982842f2106424c831820b01a2013c0b684070166016c7fd86ed0256170c7e68823076601e401884530ff102ce3c09305085e420c1d9909320c6082c068804f02da101c9808f1f00f200c422987f31ff61bb42e184c7111e223444f87e10fee1b041e580b30b9a04340cd48938a8633ba3fcc4c7111e22343f087f727511fce78f8453006201e41d9906301a21fcc7e684ed0792219c3fb800b25ea02ca3f9cf9901c6052497781248f03101c214805f08464c043c090ab036a419a3c0d36700be1e040da820b009e4ecc8448f2500f200c422980b70ff21fdc3f9888d01220974261478180be41a48308f190c561df48349263113e23342ff86570da241cc83640b5829223ec0cd408f8c6e4b9a001c0770006023c7b180b51ed639e47b78077016a3dac31a840700ea1e047b38893085e3da494d8f510a2e0fc4439889f02563d2401c813b00da3c0c00c8ffc91271df47b840b58852017c7b78f710ede47a47bc408f80ee101c03a808f085210bc05a8fd881c3145c7f940b580ee023c21784290006101c03a80b52126421c1da8635247a21cc43d87f3104e4b0c79180372602487400b8fff2772224c070813b1fa1038644f804f02da038401987e10796029c302819b215a0b140fb90a120f1224e91e8875090e224496087d5098502d603b842f0ec2101c03a80b50c6a48f4439887b113e209c44980cf1f6a3ee46aa87610276349c786812d20b63c6a6aac7610c6a48f4439889f10f6209c0678fb91f96400c096812b1f92355482dc3af1fa70cdc93b83389f97033c91e8873113e49fa7dcc04f00b6487499180110056049495c82c31e52066c307821124d23c9a7dacf1d243a3fe409d812b1f95224e02780b500ea121c03b8407247a21cc44f887525561fcc21792bf20f63ed49aa813b00ee101c4494fb5809e016c90e9323002200ac01c8121029202ec10892da9b1316ec25e926691271d8455a851727163ee431c93910cbd02d603b84290ec201d46c4878120ea0ebc19b83390502224c05a909904ea089c9ae4893819e491c78f40b58a8e2ad2047c00300ee023c449905320aa0f9c3b0876f0eee02d4219905d20b60ebc97592f91f8a04ac7f9489380ee224c855840700ea48f443d88270c6a01443b092c5036e41e2449c07700ea121c1f38433007a4c8c3be8892811f01d403b8407011e4154827905300be108c82c933c811f01d403b8003011e3f4c8558fb52126017c9d84fb5a6563ffc849805f26023c8c0678fb49fa748749bb80cf1e45023e027816d00ee101c03a877d212a017c21193b3260201b48448f25011e00ac01c807908a640049e58fd2816b415405a9052a7334dec2615377a0a64cac02d804f02da42ac791909327624f12995d0930846421a05ac7832095000e03b840700ea000c214842f016a3d8c7b78f6b1ed239e431a929b1ea2145c1f88873113e04ac7a4803900da00640968f671ffa04ec78152d1a5a21e2c7bb4ffd8062114c95c83c91ffa3dda94dc63500b648749918f03002200ac01c8453024a3d2416184ed0792219c36088710336478c10492190c6e1afc94d827504e219d41d68204a583478c93a84c0816b01dc001842f0852101c03a80b51fb3413c829904d090e01447ec8ff30a2e0fb443987f325863c5c095813b1f893f6602d921d26463c5c008802b019e04840a4936c816b01dc001840700ea02d491e8873113e1fcc9608fd925863c8c01b9301243a005c7ff93b902763f449d08033075e0f2c13b8605276d4b0e067907a9fb301d403b8407258248f443b88a510e61fcc44f8635085e4b0c99580cf1fb200e4036801902763c349bc812d1e36170c2aa84e509d603fc1588f289fb301d403b8407247a21cc44f87f310ee2294960842f090e18d4961932b019e49fc801851702564e842e1855509d63f643c58cc8a65701d4243907b265604ec9aad37915694cae03b840700ea49fc9be90039f7200cc27683c90896114409381f7200549fe9e3927ea58721ec41388730fe6227c027805b243a4c8c008802b0072049495c82c30336084496d80cf25854b6e95c907b25873c247948f2709da183c93483c90f1604bc96d527f9e1a49fc7dc52c180ee101c03a923d10ea4aac027842f257e033c78e921d1ff204ec9d652bf80ee10bc8438075090e4afc9be8ff8a57f016c90e93231e3a004403c93b5024102d603b80030852424c05a9247a43a3fec09593ce8fe3162c2e540b580ee000c214842f21060ecc849804f02da101c03a8f1f019e01e40188453016a3fec92383af04ee09d40ec820901221fc43fb93a90015491e7fd812d20e902d6229803100f2033c027805b2646004401c81211f9a052427683c910ce21ac3fb87f50166024410481d904e1000e05a8f6f016a000c03b8075257e10ca83dc0790062491a7dac04f1f6a040c83d52bf880e00f482990ab21264e640278487247a4ddc43a8871075e01b495588cb002e4efc85692c11e46033c03c92c3016d41ee1d9804f02da4d527dac0792656498a05ac00300ee101c03a8433007a02d47b18f711ed64e6473c93231ea2145c1f88871119606dc9df8f671ee601b400c8fb520f612ac24f8657195e17f41e8812b1eee3d241589226a0f73dac28b83f110ee229403a812b1e9233242e18555198a))) (q (q (ReplayFast.packedGroup 6 0xe7c0e683790276066c120820506ba0b0c8ea82ad0515237e02c88df00b201b453d90f100ee101c02c800f005600ec01c90b91fe2182c0d891a1085210c48cd9179231a13b41e6886710e2478c24280c70452469253dc05904424d1a47ec05908f523b601e842f00e1237e9a691688ff7016498147f9803e03fa3c0c42700dd170e9808f44890306c485c847b807601b20d4c47b0ad21202003c23311f9000e9c5851727190006001805d0002001c8f28f6a800f001c000800300ba01dc203807500da00ac01e803700723da47818f4908a6034c7b288ff1eea48643168f6f09da0f24433887107d602d428a92431ea102d602a933a81671c542fb40078002000c2e18f6b01663d447b78517016a001c69e81a9025604f47a440b5800202cc7a88f6f025a3d9a059c001000601747b787fb20ca3d9c98193ba800f01d490c8ab48003000c02e8077080e01d43fd84290c7a10bc0d38209260200040679367260601b478f8f1d1e461e04784802b090e18b428884ed10e621d444f88df07920f3425a92cc8003000c3fd805d260218f40d3820900ee10bc214840700ea02cc2438051000e02d43fc80011e4601e4229803126d5000602e863d034e082498084870ff2014447693791e1a349c1f6887310ea227c95580b70256000478492b91e5204b478d878b056206a41d5833891db01442438079006202dc9d792ab0a2e21d41f647f980a23dc478b930d07d902d600380b300a201d424380030ff60174980863d034e082403b8407016a121c02887f910ea4aac05b807926a9001e059805100ea121c00187fb00ba4c0431e81a7041201dc217840720ca421453d92d3000e3c8c85980790c624c42003c051090e35544768f990292001c9b792ab006221d496a8f2a91db3de4028848700f200c405b88ed255613b443a92d51fb535560288f1d211e01e498792d494f7000c3fd805d0c7a421483280b300a201d42439301034e082403b842f080e35549ab8a7b016b42bc05a8f2294f729ec7bb8f799e3604bc7844f7780a2121c03c803111da3c9c2768fd694f7121c55a851523fa29ec8404d5580a2423478e80b58a2201e498740b380061fec02e93010c7a01dc2178429080e01d48418f1f08a602d46aa92d320c602cc8fc9096816b10bc21490830c9a02d4203805d26023c7c01880750c7a069c1048f771ff6013447684ed26ae3f327bbc05d20ca41d498192889ee7145c7fb4f71a10e145c7fc4f6383de01f6338807c91db01e422988ec911f0e541d8488d8062114c261888f111a227c43893689e4f0144288820f261d2a1637586d120d929ee188832106362a145488a7b075a0a0415b4f2588663c8601e93429e2f3fe478e804d26bd39e60ea85f6898b131426140bb86d60ae205cc6150f2d001e05d8007017135568f2909891f714643a34893919a195a3fdc00300ba01dc2e187fa90471ca439383e48ff3014428883ed0a2e40123fbc50507c91f862f2869e8f03017447f93011e4d170e001805d23c91316312888d1122237446786b90b9e195a03ec07d03ad02f684e8ffa816b424c21490aa809f476432b4003809e3dbc02780031eca01d405e80d31e0648747a88f6300ee02d47b586351cf2101c28b83f110ee21ec4568827098a3dc40d98f6725a2093c0cd82c3059a1d647bc44c5809e3d8c00181b51ec902f60278f6f009e3d8c03a8077000602d47b586351cf23d9420386ed036a3dc42178f69098a48642e180bd0ec2023c7b984510c0a131c447888d113e21c41e3853f07e102f620386ed036a3dc42178f69098a48642e186370c6a06cc7b380bd07e221d443b8891114a131c2aa845109d63dcc7bb878b011d02f628b85151ea23de402d878905d202f419a875b254a48949cd45d58aa2224a262c5c32575037e31f923e816b3d9421481b51ee1013e05a905300ea000c05a904901a2013c243807701be4df47f9410d8e52141a06fc0d1080e016c90e810d085e037c82a410d9e2e0144243904d25d200c49b681491f323f1427693c90792175479040df81a2014424386290dd60fbc43a88910b86131205ac04f00a201d42438077080e18d491e887510f64aac41380df01a2082c05d819b016a04340838ffe821b013c03b840700ea48f406f88751122043406884870aa21bb4262410d809e014403b840700ea48f443d88270c6a037c105819b090e034443a92ab0176041c027805100ee101c03a923d10f6209c31a80df0416121c0688875255602dc00080b5021a10bc439889f00064e3c7fc92b9200e1e2c55d40df80ee101c02780750006037c7fa87810fc11fce09d8fc68fc3013c001807500ee101c06f8ff520ce145c2438ab4821b01dc203804f00ea48f443d882710ea4aac31a8051090e000c08680d1041602ec0cd80b5020e4e22086c077080e013c03a800301be4e240868781a6ce173609d93a4821b000c833800300ee101c027807520d20f9c06f9389036e417c219810d0ede1ddc838906f25d64e92086c03d0a2e101c91e8871119621dc4528635090e4efc83586170b864b042aa844b2785037e91e887302da014424383b500b648749b393131e32052403c8f9902423f1c06f9254816b02d405d404f800601dc2038075009e412482780d10852017c211905920aa4c0482686eb25d23c5c261937b24c502ce30280790062) (ReplayFast.packedGroup 6 0x4ba623583e0a5b71c843d552d380f2033404848db91b6486c1e552d182120532459c59306ee22ca7e4c64900d63f22967c6170c2a141a966c5b70ea2046c29952c582ee05d411b40fd81fa1ca428652c38226046401452c189b2142295fc3bb077e11da95dc71d0e5a17da460c43d086a18ec8f34807900e230295cc25b01b94ac630d88c907c64aae04e814683cf15cc2b7853283c7079c19d81e2a54b16543909288a53719bc224528986fa1eaa93fc4d70a8213da8d2cfb70af108fe2cd91a4847708fc1a9823aa4ef184c0ca526781621adc10b51698b1a47720c0c18122d1069632381a4a4b71384076525586e24772923c5670a6546be2d883930e8a46ba921c063034548fe30c8190907f085c41f8492a4331bec7eb51af821e1edc8d78152a3fb215441681e0a3d31c8c15c51e5a36e085a8efc619031d46de40b883ca34f066410951a586fa47728cdc82f1086466a0edc34103b60a5a8d0c44108b9466e0f283410531463639187aaa2f306747d851698fc617628acc56f08f9113622684f2a25b185c1f150f18b1a1eaa85cc44108b542ce16990af90a2204a852c61b07c1427632181a4a133080c84bc1fd211f18640c9508d89b214c2843c19905a1420e2208492a0f7018c014505da3fe124a7eac63f1fa9416e31f8754a0b319141fe50558e821d14677504d86ae07fa822c4d90a0d401e1a981fea00b157422e5003a3a63ffe31b8660907f20fc4454ffd8c3a063a7fdc4490af13fe6022818c9fe70cac3324ff180d20ffa7edc08d015609240a8925b1d17200c40a405380a6015c02a8e5a80a73a2c0298e629fb3184c69348f5885223d2462c6111189225603091b689f3216444a84f88463135c1184fd781ca0a2a7e8c06523ed3bf627893aa800f018c003400b80163bf27e6c855105a07927e5c04103213dbe30f8f6e9ea301147a846f78dee0a2a7e4c61f00921f7a7e2c04307bd3ee630f804907c93ede03f86729f6b075c1ae40e781ce138a7bcc5ed0bba1cda7bbc0e3055a03fa7bac045056a2ad27b8c2af03253dbe02483e29ed747641e54f69883e229a464c04726e9229e02188c89107117444188a69e2f184478b4f518c263d2615681929e8b01a49094f1d8c763c72795c4430ced3ca631d86609e470a0417e4f2182aa01849424f1f80ca484a78ec42505813c5e21083e09e1319240d34f03a68a01ba693c03b032122a644c88a8956b18740c94aab80ba11ea53dc28107360bf2527c5650a65292e2ed920891bf0dcc8e4402d8c260642005c02d0015013627683cc805b00b4896804d2172170e01d9322809b06ec0d681b9234243c48329158801701348bc805f0016170a026c8df23360f9c29a8077005a44b452791a1009a06d4878404d880e411428b8fb7009a293c8d0862907e221cc44f805d14964634216916910ca4c0c7f84a4ba08a145c7db802d149644b2527d0450a2e3edc016912d08624634525c48701a22ad246fc00b1e8a120601b88c68417145c20783f0801741148cd800b1f6e082c24047e7807601ba240c05911bd082e0058fb700b2021c822919b005a44b4105848122f2108c214842722d246848c681a90dd6114c5574481a33641140058fb700b2082c20383e700aa145c29a87e7234218a424092bd07e11f9e043842f086245a48c681a908a62aaa240c059005a44b40df81b50376456487890b9000e49148d291a70da61ddc9e0420b880e00b489680d3231a109c7848431260645e48b491a11fe2015428b80310c524b3c958400ba08a466c016912d00f2033403b8407001605242409303009a00b4896805f00ba45e487885170c6a082c3f383f08903120482247dfa5ae069c0c98a5d0321002e03b8407005a44b40668079208a01348cd800b22f214d428b812d149e456409581031fe2292c3ef935721e1292e01c802f006242e48b482ad1243187c0c9400b810e108c214842722d246848c681a9076600c422992631242292c43381030015237e0378039090304ac7f840b786a6080a016d32714f643c49bf91a500ba237c7db8d2722f20144288848d10e621d444f92ab1e063d1403c802d231a033c05b8209247646849318f2122d100b68cd8a7b21e20174784916909023fc47818f45005a237c7db937f234a349c8bc851110e6227c27692b1079a46842fc863d1e1b10c43304f09807a10b40384f0394f643c4706c05d2601355630f81909a4f29ec878805d0b86349c21380769a4f29ec878937f234a12047f888df1f6e463424480cf214a108c21491692336468443284530da24e6253dd19b264e12047f888df1f6e29ec8d08d2700b623b48b4803309da01dc2188429231a45e491e8873113e0f341e485f90c16114c85c8f45007634f60f881909a4f349c822440180be1002693c4811fe204ac8cd4a7ba33612047f881b1217200ec991812b208912068cd803909024c8c822448180724d0c8788a7b22f2017c03784290902468253dc039268643c431a8d2700ee101c05a887b104e21dc45283af02020f9c29a851711be3edc0268a7b279a16ec03b840705860cdc1978761056215548d3810709d645a409d8163085a3d1469e8a4e94f7349c1d78a7b02d134f6067918c9a4f04b48ac4a7b80724d0c878863511be3edc0268e0d260601dc00c8407016a21ec413812d22b20ebc13a82770412)) (q (ReplayFast.packedGroup 6 0xe2c0838237014a33dc0a584b5276950263598741032e5022a48c03703f9070e9248c7d287e0c9c1968cf918760c145e9868f049e0e24a468b3f27d2041c40a8813105621440e1876905a950fe9248c7d06e6523459f943f05020e541d8824304da2f4c67b838f0b62500ca2686af102e065c48282fb0e7a1edaa1fd48d167e492463e8373187652441d8839717a61a3c055824f062250faa48d48d167e30ec1c5924918fa090c1368bd30d1e523e67b944d8156500c357944d10295236924816118f9522e11e82370c86507602e92d6a2430dcc09d8095283a0ada611d121223a1b1c88f4bb19762066461154898a9604daa43c3732832028415681fc91870e7c4615485813607f2a41c39d05f2040408d81350a8233b28ddc5412375520640a80ab1076084a168c839109a08543d882d0861b20e41c1830c84331adc10c547f815e333aa3ec10705a551ee1f4910a99bf154c2a58cdea7df16549f746b38b62495a0e5c1cb0d660852a3cc00d0345414626c93ba834b069482881a300ce14d210cc0af043151be140944f14ba1e6ca37547782161d1416a547584260d041675473815a16bc9db545b80720ada9f4cbd3167e4fa461d51e58506038c15b468fa8b630ea346c6af23c9173e34785cf0d1951c63e287c919e951be1408a5d07361e749ea546d8c7e1d7a186c2190f620c32a35c723251151a6043808d028e166465b54678956333aa31c4ab28c5519624f8ccaa8c74fcc0568804a00b12d42c19004985f2f0c0cc8c2ea8c333e43eb8cf6a8bf0d4c102545da3624fcaa2dc19917a5505ea0b80dca8b30e149f954578ace15cc23f545582f250728acc56522b1514e1a882b6a8a31e740e8835ca89f0dcc0c387270571500e2d89402a89b20ec10c542da85a2f3aa0cc0a1283120164028814a86f1fb441a430d909a20e40cc830d286d512e1c78150a89302bc63054478506230aa12c0c12849511663c87cd18f5510e046859918a94aae07b92aaa8830c440cc943f9f02490c85e543da43a057aa1dc18500d950e6055838f27d550de84383410425469637887632631050e0a180a1234950d603381a691132224345543381e603dc01454318aca051aa17c5af24ad4a461ba9290a7db161c34293eca85b02ac59d53d98d364f62a15c357069a39e2a14c4ab01b5509e1ab834d0571509605f802896f32de40568adaa8470a1437f5319a6323bf2a10c2b9057601140c8541f945228ac2fb53e799964f9c59d541d850600a2a0dd1c5071e4792a0cc599028d505e0438146a82b4fdc006803d23ce10eaa05c239281608f2a09c043087939e68e58e7906b9504605693b6a81f094c12f8b4aa81b0104016540b80c64b5aa04d0af05a9501e94085f70046031aa02c28506b9500e0558150a8032f440558b3ca7e30dcc9f84bbb999a127c65a4b2996522eec0568ae8965302ac0578b28a7ff46f494153fd807a4c8a9fdc8cb10e214428d9d1b307494fe602183e48df31be42fb53f7887a10cc02f91e6a7eb01740d153f3815a16bc0a853db8b224f6a9f8c1ff053a0d729f7c0fb028d4fb604691a1893e468226dc4db0a0d036604680d89e57074479553eb8b5605429f4c0ab020e052a9f3c0ad02a14f961ce835ca7c70aec15c80f7247d4f860e88676a7bf20649d84d3d808234f29eec10f0b56053a9edc37301f602840a353d781f64f5a9ecc3d30c414f5e1e8850ca7ab17dc9e7819f05f54f4e1008205039a09d29e8c80902694f3e3a5874f0bed4f3604692b8a79709941d24fdb871e3f6a446c40911194f26218938683b70d940ed49338e5224ca958c61b25614eee2ca93ba915f189445752d18b564b42105c05504154b8e03092e2809b00cc0264901837a24029d2c05f2749231631d88c49dfb00cc77e53c78c26064a9e2c63d25cd0c0602a8300a2b7456c3b187710ede452a9d4c2a727511fde30d87f69aab01246aa516986e245a2944c59b251123e603588f8a78703e40a34933850203ec49953c186c2097c1d252b187ba166495853bb81f64ee6394850a9a6734cc2bc451f8a3e053a9dbc151276b3a2c06d53b38b5604240a753b18882160c2b1507b847208f403d907aa09b0dcc82682b8a75f3d849d6c5151eb5401606c87fd0ffe46c4440900502a14eae34e87ac88e316ec0b4433d88ca11c42bc42d78c2a4bd216ac2d7067a0b529d4c0e50ded4e9621392fc8fef011c3fb48af8bf622ba912c05b24494e867198e35036a39029cdce33035a38c2580c10902162c029ccc66d25f14e460069208a71f0f4421e538d88d61a7a9c5c4251e514e261d189d2a6fb018c9425281803a4a029bcc5ff07954bbe20f92eea6ef107c9bac46b1f9d4dbe1948122a6ab01049aa536d890a33229b5c04926794da666186ad19c54d7e63187c519a14d763e18cd0a6331f9498c53558c3207ec0c8534d89e22eda985c78926154d1e01d933ca68b10a42974f298c1a3ca299ec1f3247d3dc630e8f70a6770194062532b8b6205428ecc65723b2498a784c06b1e114c4e3068660964f10b403b4ae795ce02bc59352e98c2e00f421692e8a61f1c543d5530da61a4c3c988ca5b04962a62987c24704aa2992986ca5914e6098453553058dae2eb2499c329057524be31b86ba8a7724cc29d892ea5f3190435d4f2780f203342468f26a5eb19b493c52ef8c2e) (q (ReplayFast.packedGroup 6 0x53562db815ea9a70c4409854d18056533e5c594cd8f722e22a65d471295d53265d087bf17a5085e67a83910d5e085aa63c59108ed531613883b0a98716dc08d815ea9831ac4a0d54bf97161eec5c354bd84ae09245c350c7837a431aa43d48717a552ee7448e73037a3a42a5cc7950e613dae2ba856b0a1131ee22c8f6a8627093c12d8b4a805700ac18992888abf153409b431380560c4c391947086270c4c63c802b0e461f0463d44f78abe13da28fc5ab0a3d52de132826918f152ae03b806d00be133c21953ffa9563a920acc159022e04449ff54b587164eda467c8d7119d52bea578c7aa967016402e8236a95f1f0463c54ad84ca093c5d054a983f6051a803d00707614cce3cc8373047e166c94482b105424ccc0a34313862652a41b9802b295a52bc0f7859b251252c61588146a95f00ac3cc837306ba0a84944520386e60a7490154ad847e00aaa55ce7503623a1aa54c3a70625529e1f28fb9008607f2189c373062652661cb826d076152161b981852909525e2f485ef0d7552461b9818529210a9e1b993ab0f320a9aa46ce371c3e033c759545b9d6e06c47444313862600ac3cc837327560ea4153c59b251208fc34981f703d60a9c0a3431386e60c4c1cc83b0a89b190c35e5101819644029a9c5b70232057a189c37307620e5401592890e46512418981c303320c449a990bc86272e6c57493530625512661b87c1187150fe31e865ea8772cec3e08b3ca85318e43c853d1802e068a9a9d24327ea070ca1f51e58c72525c3ab43138386479418990bd033249263e08bcea3cb070c1c58cf517a242760cc944c8387093c1348bce805700ac0e1839726a5262e9e88812838700ac92481c31316427416f9120a13b262c92481c300563c241a8816928b60e740ad8c15213a0c4475d8e371d621234630498b838609d492481c30056262c1ce815b182a3f765d0824f033251247bd498b82d2070e01583a700560e540e1898b2486068c9fa8067072a0e648f28b9b15fa02ac7ee51e5a3ca2ca47ee51e5a91a2ba27eec24f1c6933ae26f87490e32508a0e1c1c300560e541cc8fdf131633ac9269487033202ac1278f7a99d700ac1cc80c893170ea4015490389ae147a015c02b249520760569428856b01d477081bb1d4100ae0e1802b065a493a10cc28105f100ae015826d293100ae92481c3056a086401591e503070cb419381a32486019c0c194a3049e1ee461c9401167a041c7a941838346019c921819702be16dca51824f0f720e4461c8ccd120633aa015c02b030605a2015d24903062e8410c82b5038651140ec828d0652305414194a5287600aa0c1c219056a070c19683270306262c40e87b91fb9524e1278199294a01645948f7a9fbb2f44a00824f0332529402c8f7a93170c9c196881d29460a0e1278199294a016c02c900b02be3dec08585b7015e33120c1c219064e0cb40e1881d03860ad410c832705060cb44c581d9051a060a4d9d1b10d65262e1b98185055e524a141c37303b20a340bc835705060a740fe8095013600a44c5802b136520763dc8c388307528c015c24f03325294824930300ee01b47ee8407005600f485f860b0306207490d804d2189529612781991d0d524e0369493049e528e3dc8bd0a92734347be920383da0d727beceab0f423a9a10cc2b52492528c7be9203294a05a41408ba1049e065ca49806705fa318439e83910431524e14089cb139a069c323949305f952965d0824f2486512471a54a3856a52661b983b0a75f4ebc7ab54959a1a343c0df8d18a91b0c440838e5ea87f2ca471a53a79c6a38740678ea0a407017490148e5820e0c547c088e52029480e1b99303260201b40c282b706ae07f28f2d12106525112890d24327ea42745d0949918c11b1646b868a856b4e9c0e18f7d02ea50fc14082b505fa191c0d3801d0d891e3e7188e37037a3902362c28106e65144927828129290ad60e1924f287e0a043628f7d00ce0bdc91d81a7291a17a40ba83730f1e032415a91e522424a0ca5142b586e607c40f482b52405202e401880aa94700a4a50c35d0aee0212362c1610d89527e3238063034d50fe7be924327ea070ca4f943f290d527e7ef83111c6d527695493229efb070c7be924f05020bec1b99451289e1d3c3a5949b8f76507aa4bc5df0cbd3df60e18f7d290f1eec5e750cf8f423af27bec1c31efa3f7a151c2a306b93df6a0481c31efa3f7e3dd8c369efb06649278f7d00b64c8c9818185007a0af439483111fbe433c86a84ed0f7633727bec1991efa50fe05787bb19953df6188900d1efa01649818fdf02564352362c6c502d1240e3a282198d6e16b410c89030f6d1b169248ba1139627341b99487287e0a04a28945b292e0bf432381a700c6318436294998d6e02bc72154978502045ca49c1112925516e1b99343030a516aa1fcba1182a42749fa8311287e3aeaa43d249139627340e18373290e0a0417d94510f7231eca4ad44f279d524e1b9948d250600a41ae80950aee0554042548d86e6061407b82b6a90f49245d08c1528124d2460a8311033251247be543f8d6e3182a04c19906223a22890c09b22414ed602d81248387492463e943f074e070c1348cf68387492463e943f064e30eca468b3f020e0cb467c83052812070c0e6924918fa50fc19383af291a521c65b8c3b167e) (ReplayFast.packedGroup 6 0x1882519c7a1052d1cb639287968e270e2c9ee455f8abe2fea387c04912410b4e08785ab05a642bc0a7468f908a204a2e8c31106362f721d5d3a906b90d86008801900d90b463dd8c0284ff1c942fb418197a60e440e18bd30d1e523c59f414b80822ad2053c7130ba21c3a03ec36103c100ae05392890e46532c03e8327065a05840538377005609f41d540f7829630da03ecc7d0502029c015807d295e05842cd839706ee1e64647814701ee03cc667872305a2483c11f82192646060451987c1145506061bb839705022214667872d0d460bec10c871d0e461e641ae81d3239600a495d811d00d218e427185b9067a10e40c0827e999f0ddc9f187ae84ff1e6492a85790d46118413f8ede991f04ec7e54c7d814e31f49444c8ba52a51946594c7d80fa0e5c05383770762090c3918161075751241d587c1029530562d88393029d0aee942821485070e4c995427f84fe332c25d8c8a84ff12ac96e418199be323c2a68c98822f0c841888c14814f0aec1418117065233e466780a6822f333c15d8c7d070e01f414182811d16045c66782bb18fa0dd40158b8b06c228ec51b8181048647bc1908ce1074a21844049483241e09fc687930328753cb636d8d1a9d1705a4667c2bb00fa0a0c015836b064e33dc140839b110a333c3e08cf8999f28ec51b839b0502239474542bb999e3cb41419441255649241ba807d05020ca408b839b00562214472942103160aec079813b22f1493e68f87a11a353cb6667816884ff0a041cd8885033e086c13f85f6829b46c4080814c999f01f4141802b249e0a041cd836b110a0c9c6678e8ba8420ae43098796999f1c6439382810f760e6c5158a2927a933361fa843a812f074c04b937087030e041d24283850600ac13b8180850705841414bbb90064ae2141c18104860a0c61d8b3f19ee2eec667428383023f7c121836b0f76052e59d8ccb0716041c14185af015a204ca5a814b1012127c04394d305ab0b546594c39a49e33e43e08cf683034b140c08327065202a20c0c18124952eee2d780ad095652d21d5cc39167a33341c58107050616bc0568813029652d440480871776534c16ac59901de051a0c0d2c502c24cfc196830500fa0eac61d8cf9167e0e4c2d886b30e82041c409881710122144482818105aa1edc0a581970d56029411d43aba58a0eac1968161267e00aca6687b91e59052e06a8e8b02953cb661c8b3d0d66041c40a881310062024a6980ef1e5a03540568ccca67f0cb499f537d89b247ae1e891eaa67f096ca685179805250940e994a0822f045c8bc52dd894a325a962c2d12495062e07b818b05791d6e323875aa5571efc4e552498f7e2732911c17702ea08e28f7c37527de03ec7e55121847a4df411c4fdd818a4b127e6c2b728760642796c087011a051c2cc8fcc9a1701649424a398b624eda51ac6190d41239614087270e324f52442c79d25b921561158fb08d6b13642c883d10a0d157e05684ab100a0a0a1b4c5e50d410c4e08b811100510c3610a8067046d0b4603e82cb86d647ba141c38b27e509fe3cd940484fb096c1348b86842b08f411b864325ad072e1bb918c8307164491140a9a88202a2053c7c518f901f60c18169014e00ac1bb879911ca072c140839d06ba166c1bb823f251201f4a5841cb91ca060c053946b066d060e05383770f32239401583a70b3608fc94482b1054222140a340a791ca0c14015818302c2503c0538329042a2e2c5e98c7d19f20e0c1b083a510c621844018809039508560c1816111ca029c194944083970604a3f80d4830300ac5c58375010e51a49f780ef0abe33820abc59906ea4aaa054d46118f9029e0c1816129920e4401588e5281e0c1492481c902ae28d451c8c7d0d1e30ec1b083a510ba218c41c830d05a220ac10a81cb0152029c13e827f03821ad40bf818082af060c0b081570f7e3052137d3032602051a0abc02b03060584a64924906d20724137940f06ea055c14187bf22410a0e0cc8161294a0a0c98193011e5a051c3df944282af060c0b094c9072200ac472826f281e0c140ab815b0626448499f93f5074a342c7568e5d10ba0b2c42a4313805609bc3df8fdc830700ac472816906260ebc1d38327065a0dd4a67944503920e449f48183292652fc61c54938332524ca5293032602051c7968599011a3f32a5fc7b9187552f62708578842f0e4410b8b3ca95f1cbc9484133902620240994fcba8763f2c15b54a395d21acc5cd5445a9462f4aa1dc2b70c3a0aea472d43b25121c8ca3892890e462394a5754418f7e5112a1dc8e524954f9614093e4868f0d1ca01540fa81e53645d0524996ca1efc5c551b78392530206cc49f01b12396a2092890e460584a1d802b249252f4a2092890e460dd4a5f81c911ca531210bc0ab042e46dca0148e581560e441ca9403102a20ec10b944907522392a5fcb870f822e22924d44125121c8c9248bd0920716ac2a089028d1b02ac346544182c25104a43d24d167d5106015837502c25102346c68d28055106a5f831304e20ec41bf8395290e072405593e928823f7a1a3c817068d536e046868503c552064098809026151d60838199062251d29f4cb3f27d21a3ca404fcd8f7232d2442c07d06b915861c993f283cb07947e688350ac2221422e54d984a609245b2500581564012a6bc061023d))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec01581050f324eac2cd9289047e4b6c987871f0d2607dc0f983af075207ac0a394a101ca03bc07f93a9002a003401c93cf0bee0c6c0c041c581564eda0c0cebf1cee1ec466f944d0c6e516a082c07d04da090c3dd8bd307221eec0b094870b6202aca3393b681ef0e44a01408980fa00ac63c836d01121e649d58cb301ee058459d83930b6206040e181cd072e0d741d88105066a0b6411c82370d56029466593e7038347fca02418181ee4a242cd807d06da4eac3cc818119ea0c740b08b3b0b620e4c03e836d00562f0c1ca83b1038207341ae82d9046e029464593b683832cec2d8839319662f3ca169403276e205440180d5010e114c0a38f750fee07f474e925f1f0506060b08b3b020b4b6ca698cdd186e0c24081c0f1071903de03e826d179e05841d7942d0636333a044c07d06da30e467b836701120584a10924d1fbe0e4c13d83090d662044409884310a203dc1c68107216603bc07882cf0e8a33740d68ce90b2a47d414b40f78112058403e836d1872508407b408999ee30e40b0924d00fa09b45e7839128062054121942d1026214441d831b28ea30dc1958cce80fb00ac04483a117d202241af8387074209f43e4924b170e05f418b83a510be20bc4219289047e1c0433c8297068201f2045cffd23be1ea2044c02b0302503c61c823f0cf24a24380859b0f32532c1b7827d05aa1f045c4836502fa085c1cb8089289209ec1848297108e20cc0f181e1010e071c1d5814681130b0c104817d06ca1f045188a2d06de00ac63e868d02c2021c0458089167a051c1c985b101de0a6c4008847020a040c41587e303820714412864f0335085e5c4827d17a205840e4821685ab30e4a659289047e2e1c0be836519ea0c7433c870104fa058459d83930b62157c0f08341052e0b54420455f905a0b568d893e6830300ac0c08be905a2301c1b7859b05aa2f742e8816115ea0e340778147010e00ac5ee827d0abd0b56015836f16aa300c4ce899f04fa50840b0827115ea0e4c2d882d5011a2fd49f48101029e2054401881d17f50b560158c0328c62fea0c0c27d00560b540c0827716ca492c0be837d25124b6c7fe8c6901e239d47e38295a60600e400c80fe83031eec13e802b06de06041cb87ed052a2e2c5ad85d125b62df4078838d02c22b6a1c6c38d0b62041c400429586de00ac1b282950f32166c944823f0e0219e40be85d11052021c0a380ef27520a6c1ae8847038e20cc0f04829805617440be868c852b0d941b787bb005630ec0be85d104f61a34a3480ef052a058442089b3290d1fb63dd818106de09f40b087ed12ee25d45c58adb25b60e4c2d8831b16fa03c4400810127d22dcc25a8b79276d2006a40814e8fdb0dbc195816128421eec0c0839704fa00ac0be87ed0f32166c944823f25b61c047fe871f0e2a19e44008279050e20a4043814701fe00e418d8e76905305f41b281e31062211418d82969003472c442835d241e4f544348fb1003a009c3a881208fdb05f413e802b290e0c6c34694691ff239dc981819d00b64c7c7fb810919d91a3634681e3106220d441487ed038a1b9c95c468d8db61b840e28801257106061b7827d005609c40b09421252a0604944823f25b61c047fe86790d1a2d2c5ad909d15b51a36346929506ca05f46c291fd03922bf216ac02b18f22e1c0be83651e3630dc13d830905aa33dc9448701052e21048d894d885ab00ac78d8c37061209ec5c3836502fa0dbc13e94d9102220bc4218a3329b60a5404382d494670d9441788431466078aa6cc1610d662cea78dcb8702fa0dbc1ca832b02c20ec459d827106363c6c043808d196616640a38ff91cee4c0c0ce805b29b13c6e78d873b031a00ec70f4f1b9cee3c6c01b9343243a53667fb931f021233a29f4c37106564fa4059819f05fd534e1b89421872a5082a68c37125b5533e0fb8146a99b0d7c14c54c9808a07f2a62c7010f1949b6322926ca98712bc06e54bf81e249faa58c6b30e82528e4098851216551f60e483650fb542ce13d830b28f92f0e6018b3b186e33d4359827b07261d0408390b295fb2e6c5a58bc329460d94078830b1022210c14c47f9801e1fe2346c34104f62bf43468b9a8b73138c2dc8578a95f026c0a3530f86f64c3a7eec02100363f72a50d1cb06f628daa49c37b06b92cfe3928b3ea91f07f433694838c321a7aa3fc0210036030a063c01f0032031a37ec6fd09c20a2aa32c0ef0529518614482faa88b09ec14b54438736199a8d0c5eb0be21aea630d4430f9231848d08c54a887332c8d08cb2a81f503c6024b298d5e2ca406480cb1f191a3612b868ca8830dec9d5542186560ec296dc59325b5503e3e08c02a80b110424f8492a49346c4924455f80562bd42af8c02a67f165c99f53e98e9e02ca515c9cd0f9228aa9f1c5930f554f761b887aaa67f1a5c38f87a68167165c3d687ab0d221a5c059468d871e1a32995c63b0bed05ee380817aa5bb1c843d352c5801a031a5f4cbe90f92300a955c39d29854a561c8838d1735492642e93c0a3eb1c048da51ef814a08da8bcc0ad25a13fae40688489f970bac11b4f97839a47240ff8041278d3a2e144871723e9086e10d8868900320a44004cf98f22183c3ca4cdf9fd64c0c75d417b82f60a5a667c0c90196332c35b8f96991f184c1004c7d86360c946024b3f87b2) (ReplayFast.packedGroup 6 0x17e41d6807723a6308478d812d0d923e0c8428e6a9e373b2c740840b035e3b6495b8e9498433ae43648eba97e73abc2058eb096df01dc75a4aa59cf63bac75181af0d923a3c77682230d790eb66c28aa504d20eb478d908116de45845f943ad8ec20eb46c2807722c60c6c1888bf3272e30828b1cd851d6a3ae473b8eaf1d7a00d427586c9079a3aec43688eb014e05f45b7826d0d7945860be831b20bd3b363d08ecca2933a340d78eb2a1d743ac88081af219d44063d08e82a1d71e847668e97081623e476d40bb850202ea2b4c5730ad2141a35fc1670d7d42be2d9908ca13b16249c285068d7f1afc3de909c895b42bc55184ad155d42be25c84b31911427603e8acca10f196c03b508186d62ebc1d84f839cfe3ae40d78e928d7f1834309865b0f123e0c35f807720891afe30686130cb617743c487850c721afa83dc5910a0d1afe03b86bf0dc63df477fc7a10d923af47418eff035e088c74b46bf8f421b2435f8efe953f12dc25e8a9ea08b39fc75c81af1d2642140968e6aa00f1d449904f838c1a196c3c28f829fc71e848a54fdf8f4243aa7c1c0771c493c6e1b690069c7f458c3d091609c4b3bac3d08eee9c3f16248224e138b164b242e54d8586e21ea22cfc57d0b3e4b6493f4d278b1e051a67ac589236933b6967869f0f3a4cd2670c63b07f9337e058905c99bb02c4a604bd1a40615ac5e84ccf8f9651c2665c72927ad0c761bd831c92670dd44994cb7a44641ea65ac3652335325e0dd81ad21cd322e5948ea298fb1d442974c799dbe3b1420b8ee898eb06fc0dc8e7c98c30d2417e4c558c360f9261dc0670c9530e61c293b2985f019c7cc4c078156512a602d3a7019a03447124bfb81a6384a5fac6490bed2f0e7518bc31c7d2b6e23a8ada97d3421429749cb939638fa5eed3fb115d2f4e39381870c412f461b982ad29512e2e7628b8b1dd12f3e77481b51d1d2f0e0668e2697630ddc3d74baf86a20d2415c40a3803e00440514ba1835a3a325cdc90b048a24325c9c3570502502a59dc37527dd28a659d8a28971710347694b898afe15f46284b7d8afe15f45d74b798c321a9a554c57f0afa2aa25b9c0d31c4d2d6e30883e296ab1d043a28c749697387c74d80d31d652cf61bb92bb0f5d2cee59d81b5037e3a2259dce9103663ada594ce8f035a39ea123cb29121a091c4854b2984be094c4b64b238c32349a4e6c2ad13992bf62c0857f15652bd6007800d01852ba630b83dc95b7185c9fc4a3986a20d2415f4a3380be1f9a518c80f029d28b65168a311cee06c4a5d4a31945a06dca5d4a2d9cfa3adc0d794ba94573ba473d81b11d1d28a67438ea5036e3a6a4cfc5810afe2c8a4bbc99f12ed27367e782af0a19272e0688ede92ef25dc5a3825b14d5267e132899e936743ec86a820d2291267e126825914b125de127931084ff1c5c13f48698b264b72427d07f0f624202423c6150d4520d6859827b28fa213a419c10902664eca418c3d70a0d20be1ae82d9046d20b6084898a90570e2ca5148298c3a1cca1c6d47f071a17da3f6c3790b36533c11f47e386163d523bec2c51eb11be62ca85088d1b01648e1464f956a064c30c87a88ba3003c962455f801e003406243aba37a1be42bc438da502008c061436785160d7218ec6990e3e1ea216ad0670efa41a2169c0ad1ecd0b4637d828a85770e2c16942978c2a1ce20e2c27b061216c41c88745021e421c857815283870de4a0c4181a6463fd2044c17d04d20c6c346407d80560224601826900fa2fa416887c106da301c602879928822fd425a816115ea166c9448181172607341cb826d06ba534c13e86f717ba026c00c80e9020e01b472e41818b620e4c13481c4826316541bc809b2785041603391f2811301f404483a104ca0e1c1af94710f92492c5158a2928820dec96d8317196633741d2858310be218444b88090b364a2411f930f0e021c7c34985f701e249fc09b813119d2152c080874d0a6a0fd464b408980fa022408294cb249651041bd92db18aa31a425a9289047e1a4c0c0944118aa0dec96d8c690b06272c4e6831b02d2073411f86792512166c1bd9441296e00ac0e1827d010e03743ff888118c109f60a38f7503f9070e0e6879906f60e7c1ae92890e3e08fc349859b261e17dc96d944103ee07cc0a393a901ca067c07f803903861e2c26782179d1a01d40d88ee08387133c759418198aa12d45d086af04ea52dc18d80f10b360dec880878b03023f8c724814709a610b404d94aa83033dd43fb81811d5251349ff4181807252aa082c7c100fa00ac1b68105187209a43cc93ab196a12d40c081cd072e09b41d8835d02c22cf419a83930b620b648f793b6830301f41b693ab196a12d41348bd10722058459e94011471041603e836d005604140b0942103021e642cd9289038607341cb835d27521bdc0a380190575070e0e1807d047e4a2438f859b06da4b6c9d58799284200ac2e882170f160e9c0e1816100fa0db4015827d028e07bc0fd835d0dee00640d1930127fd09f601585d101de09f45cd838d15d109f60e18b28842f0db41d88e9b06a601dc9fa94a7217a43d46178bb1096a43e421890fb21fa13b40d88fe11eea417a0c0c07d06da0414a1081610f76521c61d826906121acc1c6881501de03c4401941919c232dc2ca84b5282d041603e826d06da)) (q (ReplayFast.packedGroup 6 0x19447be8d190bae3fbc68a45d79156175c7e58d1102e6187c5fa8d09080e3dbc272870f051a3df468c8fe311b223ac32a81b70e22343c1578d1e915705cc7e58d110c3e2fd4684816d17e6190468e8571077a15ac3ce857724da3484311840700923df468c8fef1a2a4ddc7f18d1b11ae19ac45586f11a3e3dd47b88d0f1a0604bc68b4fef8836345a7f1cbf30c8234747e7844b1aaa076430f8f7d1a320d6c1a79377114e080c68d8ecd25ed3f2e7e58407083228cc68b4fdf9a1206d46864827904e066a7e5cf7d1a32101c5194f7d82e6184c77d4bf58f3a1e6c1de8bf49eef19ec00287a49e771bac3688db49e6f1e6c32387549e6b01147bb4f33881a3bf2414c79b0f3220a278dc79d0f321bac36f8d15271a346a51ac79d0f32002c69d81fb146920a615788289dff48d49714efb8f3a1e6c1de932a8ebb01040f8875c975b1ab45d64edb88b20f2a74bc79d0f323a5a766c79d0f321b1c68d8e9783e628d2741cd171a22102c6894e3f861e31fa712c77f0ed2372a67ac76f0f06372a610cdbd00ae364a60dcd9900ae37725f9c79d0f3605cc1dd861f0bed180e30184eb08a20f1a5d7c6290c56365a5d3c5ff0bfa37625b7cf6f09923ee25b5c1b51c351f9e02e87e69567186c67a4aa5954a2b543428aae954b1a0c3408ab291eb1454318874691b71e1494c425994ca096454c48bf855a1cea3f2c3571f9517e605891b68b230ddc2c6918c8a53041c92b830b0265052e157814a875b14a482c42bd888611f2149c751023d05fe0f88d5481fb18d493e40bb88b200c446d88be80e70eb407e86110c1a184c32d87890f0a01cc05d90871c4a411487591010ea206e40d78f7d0f423bfc0d28e9681771e143c4865b0c261834308807317e60eb471f80bb0816105431c817f26c244da0bfc7a122823b3489c40bba19e4112039c0fd0c1a1e2484385f9210e01cc121859111f20eb407e80bb0c1a184c31c817f0bba2a920bfc3110a8a31dc3a88c1a80e7164447c83ad01fa02ec308860d0f1201cc0bf87e480e7164447c80fd017601cc0bfc269153901ce2c888f90176183430987890f0a01cc5b5904d06362fba039c6130c220eb43c287890cb6183405d88f90b220a4c0bf807317de05f418490611836102c3a888f520c505fe30886130f0a39d45b7817e80e71e243c28613175e509c15e859111f20eb405d86110cb600e4039805900be016c02e823704322e9c60d81992182102c85f4293a0ce3a8c88f9123035e0a4c8628bef00ba413497e8b6b03be3cd23f2ce9b21ea43ec3f2840b1d9a43da3f2d0ff0dc243e22fcd1d3184105fe1d680fd0c22183432d85f90f121e143b0817f223e442487f840b035e3a9c88690c9200e23d20bfc17f02fa1a0c0ef8edb1d061b8488d87e522093b6e74e8eab0fcb0f3c3f280a69d073a0c1e78edb10da448c47580a69d0743d479981af006e3a0a76dc40b079e21b447580a7221e4e9479b4ecd80be485275ec27720cd3a0e9c390be96df3a742758eaa91f3183411f43ad8176183432d83ad0b2208fc62645918f9203f21d6c7bb01fb02ec306865b047e0eb456587850cb61834308823f075a03f403b8ecd1d9103f65b787890c261e142c882bd0cb61834308823f075a03f447c840b09d63af476d8efb1d0643ac0d7875126423a5a75ed31b00ba017c87181af213523e605d87850f12196c309859116de0c8447c8cf78622305a47ccbaf0ea20a04639944f05722d9c1a788f915324d6c631825b28f503f63c287890cb6184c3068611017608fc1d6859116de0c845d78c6b01fa0c4460b875118e61514712807300b6017410c4b6f96de183432d80bb047e2b2c1d64b6f8f0a1e243088f3b1e35164630680bb047e0eb42c887bf17d5164632d860d017608fc1d6859115971efc62445918f0a1e2432d86130c1a184405d823f075a2b2c2868fdf0b222dbc67b8ebd06120a4c60b90ad0ea215146394ebd97e6102c89b932d1d7133de306823f0f420eb25b7ccf705261e848454591863615a45f98b6f2262315c2058591298e44e475e93a508fd3f7e3c287890c220c5c78d83171e771e143c4860d0cb6184411f83ad17e618e43d0912f081644dc9b08eb89e3744c43c287890c1a08fc1d68bf308163c6a565c7850f12196c309860d0c2202ec11f83ad0c722b2c79d8c6b0e163f8c1848c170ea231cc29e90b1233206bc1488e251fbe3fbc01c93869fc72fcc205913926c21afa79dc60d047e1efc1d64f1b8f0a1e2432d863922724d8475e4acb959631ac18b8e3fa26233de3d0912e97e73f8c8a34b6fa2ae452c8988415081611648a091391d7a4e9479d4acb8e1638fc898853d062e0c246398751182d23e61a4834b20ee23e417c43ad8176184432d87890f0a0eb464046bf9d5e13ac75e43ad993e0c845b7854f0a8a152c67b8cf11c3e339205dc6110c1a184c32d87890f0a361435f83ad193e01dc05d8eb517e6153c2a2854b19ee33c45658ce481770c6c1888c0b017630fa1d6c7890cb60eb478d8b6e9597148c2c48506875b458c31c87850f1217e42ee865b0c26183430886bf075a3614840854506222b2c3a88a8aa103196c309908100ee39ea840c6390bba196c309860d037242028b1c6390f12177432d86130c1a09a478d8b6f210301dc5524f1b8c721e242ee865b0c2618443c2860d0d7e) (q (ReplayFast.packedGroup 6 0x1a2e0198dcf08ee175c31488eb0ed2350c360887510f22244468868b1b521a9c6ea86dd277e130c6968d3d0c3a37643bc8dbb13c63442261c455019e130a353c79d0f3218640f986a693c7175c9a392451baa37643ba93be8d17175c0df81b50dd636ec6888d95248a01749708ba71bb61a2c32b48eb8066373c2438d430ed323f468846c180a2121c96340b583e2049a026c0311db500ce475804d1a32013401980b50ec21ddc68f82078c3a401a05ac04d1a2202d4026879b0f32343c10386518c3a3dd42e1c2af1ed61ce2103c8eb006601341f384390c5202d468785ff0bae1e6c2b585750a0e081c33c86191e92347c8268d0309d606d477e89e31a12227c97a88cd26b23472103c04d006615d42b5850711d60f9c21c85d70f32347c275924f192902d6475803307ce013421c85d70aee15ac18281b7037e1e0ca4a8d111a12413474b80b50c3a3dd469e8f6b1a0611fc67f84ed08b2321a05acd11060a0f9c21c856b0aea141c68f84eb025a324c68290850f25013601988eb0bae00ec026861d1eea401c92281910ec2081c2e185ff016a356c0db81bf1aae356474b937f03e2359c6b48d25115e00c463d45c391d600cc01d804d248a081c6dd81b72686365205ac5d711d600cc01d804d1eea18748039245040e18a43b08f6b0bfe21942768867113e21c446680b50cae170c36086511b2606d436d8bdd1b4d1b061f3879d0f3615c42ba852f1b96145496a8a1107d6308493c86ad1b8d170e0978032840f370c991812d1af1013601988eb0ad615d4283804d040e1b042e18d788d8304b46e142078e1a35942e1812b1af1013601985750ad6141c01d85d70c522e9c1038dd9009a02d49918d7e809b175c4398879113e23440268d6b0e1a37240db81bf0f06368c6db8e9726fe382c4578e0e840f2e9c31480330aea15ac28383e70bae15c43bb8aab0d82081c0808517016a14c443b8879114a234432b876919b21ba43cc8da909d64c7466d4cd98bae2e9c3148033016a21e446886570aea15ac2838e970e1a1b6c0958d668ed300cc2eb8629016a21e4468857507ce15c408085310eee1e6c1aa835905f21d7c31f8769036e06d46e38da7115e2f7674b8dc48ed304b46c942078d822aac01987770aea15ac283803b040e4c8c6b681b71ae1081e01d80330bae1e743b485c31ada06d4103870d1aa6219444f88cd115e475c6be4769a64635ca360caab006615d42b585070ed21b0427584ef1ae6357479a90ac8d832aac3b4857107ce00cc2ba852f0eee15ac283803b11d62f7428a86c097bb4c8c6c048f38a2a36923b4c57107ce00cc2ba852f0eee18a42b5850711d6175c28b80b510ee22b43b484eb0d811da66ed8d950de20b3447a46c18f1a3362328d08510b635c40df82071ade1b1c9bf8d7c840f35bc74b8d7a8067175c3b486c1006619446e08dff0ef206dc0df8d171b3636bc3238e9726fe081c6fc8dfb17ba3522328c8eb1bed00ce4758df70d8200cc2ff8651037e36ea019c6c111e6233444f85d71ba237046fe861d1eea358c01983cb1a6606fc6d74d338aee15c42b585751d2e34ca479c6290d82175c6e08dfd0c3a401c3b086570d9e426c6fd46c18ed223ac1f385d70f3615c42ba8df71ba237fc31490b11bfa42043608d631e92176c3aa928b0ead1b061f3879b0aea15c44798d9b00ae3bf443386c110e2478c07e851301be1d646fd82c30d6e066a840d0b11bfa15d42b585071ba237dc2ff85d70ec243046b18efd113e233432b86db0dd24202860cdf70bae1e647a486191bf21b6c3d08c9f0e1a10e2858c78710513dde3ba86568e1b00ec156836101fd0f1e2ff86f10ec6195c466889f11d20f341e3870d1eee346a699cdf91a7a34ca856cd95036e36ea84dc1bf036e36bc8438d9a8ed323ac3b48df6a1171e8470247698f621da46fd50878f3a4116111944c8ed31da431885d70f3a032c35d82090c86411446590871b2a17fc32b86db0dd2367c74b8d90a10f1da431885d7036a194432b86db210336bc74b8df8a09b346c74b8d0c8ca317fc2fd8650a08b175c43886c10c62366c02b819b0e8a03f27a4c0451e91401e3cd87991eea3dac3984d3388b234ca7e5c6b70d5e3232475cfcb11d63a5c9aa879d19fe24bc68686130bae1e741ad879b06aa05cc68e8f271a02401c2fb865f280e0054a0593c70652343c686834f28421b5c9c450078c723fbe3d88d2091d73f2c4758d1a9f9710c403b48eb8c260f9c2b8856b0aea34443028fcb1a3e23ac32f86390a0e345c2978d2109d61d9428a8cd891d7347c68886130f3a1e6c2b587990aea05cc4758d210c7217dc2838d17249e13ac50d48eb9a3e34442eb86f111d6340c7a8873d0f2123ae3b08d1f1dfa13c443688eb249e1c327e5c6130f361e647ba8d031ed6345c398878b025e343a2ebc407264e175c7e58f6f1d0511de2bb856b08f24d5423b4fcb9fde3f2c02293c706b23d447ba92909fdf3f2c2038665264e175c7f1870f1d053f8e2b5857527713f2e7e593271a313f2e2eb93271fc6101c7e58fce9fc7344c2068d109f97175c99384071a2610346888d550e1e4f6c7b748d98ee23f3a2ebc4071466175a455c35b069e06340c9861904051dc62bb856b26d605fc23e468b8ec21dc43b18dbb1052376232ac66b0d8e1a2a328cdd51d2e36a22ebcf7d1a32) (ReplayFast.packedGroup 6 0x109c68d40938126012c8264093836a3424025c42714650016019817308ee37747be8ded000a37bc30c86a717ea36b40da8d98800b024c6e780331bba3df46f685ff0bae03f46f9804b000a36fc0b78df1115e233444f804d1a6207c40df8dac82df00146df80331bba3df421b8dec800b00cc6ee8f7d1bda03f46f9804b012607646e785ff19fa175c0c48d99264201ac99c82c305ce35dc6fa86f10c4e00146f888ff1b5a1b7c32b88cb11de1d1c28c8dea800b189c37885ff076619ac36388af119a232c3da87b311aa227c3d288ef0caa1a240b7800502e21d1c22784570f4608c41e641898066377407e8df30126373c180818926ca3452180cf7d1bda18ac0b685ff07660ef42eb879d0aee1e6c2b8856b02e649b47a485f71bea358432086f11dfa46b46f840fd806637747be8ded0f361e640b9861d1eea2fd42e18d99036e36fa049c477012634c41808def01fa1b146f940fd9b9e11643d080fc886f06fc0db8dad1a2a4dfc6cc43018f3a1e645bc40fd8e02373c2b587990aea37ac28384eb1959024e0198ddd1efa37b46e785d726aa010439d8def03220a3430e8df30096024c1568d610db601e2049c0331bba3df46f684770a1d024633d87dc80f317fc77e9319113e174c449404b8eee37aa019c5d7006611dc025809101fa37b431485ff086e37cc0498def00f20c0469880410e76064428782ad1ac23ccc433889f10e223342888dad036a1b7c68a8d990cae216c93945118bae1d746a3851123a637c2287cdbf037e345405a8dac860300cc23b804b012203f46f684371be6024c03c8def0bfe18a41da85d70f3a013444f88cd06023fe41568dbf036e06fc3bc8d991b5a22bc8228df0860317fc026889f119a486c22c8df30ad61e642ba8d610a1e13c45b889f1195a19f42ec86810e06195a049c5d726aa18643538dad037e06d468a8dbf1b3200ec42d8f49115637d43038d6080f307640258033012203f46f685ff0bae37bc03c8df10cd61b1c0498d3108b222240264093812200cc07e8ded008207c46d681b51a2a4d0c6cc4079812200cc6f78477009603f46f684371be617fc31485d700f234c40f88dad037e06d436f8d151b7e366442d86431bea427c3b18d770cae4af41804079812200cc6f781d9009603f46f685ff0bae00c422c804d10d61fd468a88fd1a8e01e404944378bfe175c3ce861d0d8236b43538d3d1bde34c422c804d10d6235c36281d90caa37c48228d99036e10da362c61d032200ec68a46c1837e10de68a92451b7d03f601984770c261b043098091009600cc2eb879d06b61e6c1aa856b0aea05cc6f784371be218b433586c50bee18e431e8df51b3203f4698940d03e236b411c820d036634546df88fd248a3d446a38df31ac2143c246934c81fb05b430283b5009a219c43887dd0e8603f2362c091006637bc21b8df10cd6012c302861308ee175c00a802d03b2223469e8d3108b201344f7886b0d5a1b12446c091006637bc21b8df11b5a1b3400a802d06b60d3c1018355111a36fc1d89388911b024402580330ad61e642ba8f51029635842878df309e21e8450d44378f3a24ba048c79d012224bc21b46c18f3a1e6434f44378122012c21b845108a600cc23b87311c0234dc44691d31a7910de048804b006611dc1f385d70f321cc43608e0111d6238c6d880070dca367465d8c89036610dc6e19245211523ae3988e0111d608a406548eba10e367430285d71a96474c91e8d3d10e634d444f804c8d8300cc23b83e70bae1b9c64484370076231c01984770dce024447591d3194a34f424386c11a4523ae048888d911a238e3ce835b06aa1aec0658643046d2236003888d11fa3422446c1b511fa34323b4cd2b036a34a2360c79d01224114025868b0bae498c3b48867113e21c446687610bae1e6c36080fd0a26223482d8e24911b1d8402585ff0c52175c414888d11fa3ddc68f488d8eea353a3b4c6290bfe4762360c7611b3a1dd43bf8da31052364a345c051090e033c44643cb9a9635040da8d3e81230f2c1f38033009611dc2eb879d0f3615c42ba81730e623824228868b1c06184c0488db50dca27ec64485f70c7219647088cb90e7e14bc65740918c261cc470484510c0a175c69e8d390062013443587f51a3a184c69e8d390aee15c42b585751fb2076447e9221019e01e4048468b80960f2c01984770e62382422883e70bae193436e8ca51912121c21b88fd1a990f2e019804b08ee12141e586c10e6238043688ca5006611dc02583e7079612142eb86c10e6238043688c8d086e114c69b80b51c1a1a2a398c79d0f32520a303c28d23490f2e242879d0f3605cc30983cb0bee27bc22884530f3a1e6434f8a091a6e1b6469e8db28797184c24285d70f3a1e6c3cc863d0d3e1b046cf91e310e61a2c44f8d3d1a6e00c422983c9190a0f2c32c84e50c0e1cc4705468b86b60d5411c868a8d8311443658ca48d17367c6d986d908ab08345de404b806611dc3ce87990d16374c309804b0d3e3752025c68b1ba600cc6e7879d00961b2c4978dd6809700cc6e787691bae12143b48dd70c5a175c22a88e310f20fbc02586c08ed31a2c6e986130f361e7431b92810d8311ec68844558d16374c30980331b9e11dc0b98ca508aa34b469e8da90d82188c31b863d1bae365433592e48d831e743cd8a090bed)))) (q (q (ReplayFast.packedGroup 6 0x4dac69a8db101a6052c9228f491c0a142c6b284ef02da05fc31f8e070a5e145455f417f9b3a36c41ad83550472380c36c820d178905b66fb8de10f3a1e6c2b8857524f2191c7018e070a5e121428a8cbe829701340028093085e00cc700936b1b6237dc07e8de117e6187c1dd879d0f3615c42ba8dc30366367493c86471c06381c29786d9090a1454663409380ee0132038cfe30cc9013600280710066187c0b98d1b1a264dac7be804c80e300cc002807126d6346a038c79d000a0eec3cd861f012649e40388bf2812700145f9861f0126343478d86d91a3218dc68e4093800a2fcc7ef835b06aa34346848d190c6e08e468e848508a901366868d1917ea052a019c093009a00cc68c8d0d029600cc0028bf30c3e0eec3ce879b24f201c63238fef1a3900ce019809311fa238a019c0051aaa19e41ad834f0126080c026857106aa00cc03888fd047a05b45de8ab9049e3504055943d165501c607e8de50126013401980050c3e15ac2ba8071084637846d58ddf017606fc6de92451e92379c6af850b02e313bc66040bb800a01c4211804909120b9a038ca3300e10136002809317e6188c2eb864d1efa18dc31e804d017605be217807682db121c2428d4c8177344c6868d1d1a1219ac242820d25da478a05ac4b31971024e002870f02fe12643b88b3b1f71013637286cb1b6218dc6da404b9e92142a019c6dd0d96380a002c005093211dc01981730096184c7be8dcd1a2601340498de308a202d46f28ca511fa02ea05ac79d0f3602d2026c03300963df40268dab000a126423b86e50e62378a026c04b00663df46898fd903b237343098005093211dc2eb879d02e61a9c69e8de31a5e1814228804d10d6235c0b686cb02e105b63ce879b25ee379405ac63713f617da025c0330096344c6f0803b016a34bc03680330126378c02e8d97175e05ba05ac0b502d905be00280331b9a175c931889f036e23346de93bf089e1dd46f3416d806637846d58aab031102ee2448d448127001424c84770e61012e002849908ee05cc02580930176346c30c86a717ea3f7a0a5c1b51a1102d6002849908ee02d205dc0bb02961e7497c8e0882970ef4002849908ee1e743cd81730c321a9c5fa85f70c8236d40da8da08177001424c847702e602ec6ea86190d4e2fd46d481b51b2902ee2eb8625000a1b442ff80bb0cae233444f926300be126423b817302964d5430c86a717ea1da20a5d3011a6d02ee002849908ee1d8410380bb0eee1cc470540bb877a1e742bb85710ad605cc6fc8dfd0c321d8c9368dfe8127012c1de8005093211dc3ce835b0f360d540b98e011ba64d5430c86a71a6a2fd42fb8db108a6367432080d31c0608e41068a6e809703f402540799b5e06fc6e0404b80960ef400285d70f3a1e6c0b98d191a3a344432085f70c3a347c03c8093277e233444f86031a2d024e68c862b0c4e3424690806b11fe4b84a4a40798eee345a025c0050bae19ac36580fd1a3234442fd862508a2024c686804b19fe498c433886b113e235c44888cd0d0e4efc03c8d01017634241108f08817734441d9816d036e1f746878703089e347a03cc6cb00f1012e0028d110bae34f430e8d1f0096345a049c00501fa344422883b31a3218942fd86cb0d5619e41de849908ee175c1ad83550f320d642ba8243046202ec5d98cff1976024c11c8041292a019499c92e1196e113c0768d211a3e0ab41e3870b17ed03f601d93648127090c355835b06aa08f47848bb3041e0f2a03cc4890985012e0a58602800b00cc002804b00f203f46f040798c263df468984311ffe01c46f2404b8126001403c86db006605bc0258de51b7a06fc0db830082df05bc025c04b014e34720b7c44f00f217ec01985d71a26379c0b7889f119a377c3bb86570c4e2ebc42d8de8860336ac8438d96814f1e7497c4093800a19340498301086e52540028079012610dc3638625060201e42fd85d71a1e029c46686570f06345a053cd1100f217ec33c85d7113e23a40268cff03e234f439d861d1a2e0a3468f878309d6493c05344378602189403c86c70bf6175c21b88cd113e34342278d111a3e013477e8cff1a0607c445f444f8f361e64328443780f217ec2eb86570ec220a43ba8d1e860301e42fd80330bae012c6e68dab1bbe0c046de8783115e233444f88e9009a21946978d5f03e23dd439d8de7051a13ac9ce430180f200cc2eb924502de379c0a5c89f0eee2334457407180761aac2eb835b0ae20d543f3934b00e2365c6a2824100b608445d48a6d02be02b45714093800a024c0258d11000a024c03c86c70bf619e42eb80bb060233fc0a58d1f076618942eb8d1709d60f1c69081b5113a3422180c2430c9a5252118c209041a3c24684416f806637342eb856b0aea49146f38efd1abe141c3864093806601e42eb85fb1b9a02ec69781b51b2e383468940798066175c0498dcd1bc6186474b8dab02de3784689803b03260a341188de50da606fc0da8dbd1b2e216c92282ad1bd2379c6af876300f10b9e4638d448463344c59181d926aa34bc018816f1bc23a5c6d585d70e62112c9bc886b0fea4b4c6a28007031306d46cb416f9d2e18640b78d1282e324bc6f2416f9b56175c1ad8355007610c49e48fff1b2e379411c820d2609024e7be809301fb012c68c409382e6024c5fa8619256e) (ReplayFast.packedGroup 6 0x1f1c3de8a4485bf10dc20382df09a20f2a16fc40705bd0fce96583f285bf0b7c21b84d0889f3b0420c8ed4886f10dc16f83bb077a3a0c180443787760ef474183cb06030efc1e0830087970ef41dd8ec51da6102476f43c78b164afa180c5c905cf171c2bc42df877a0eec1188ec1081e3b0a118c41508163b42106c01d002a01ba103c06d086906263c5873282ff00dca094171a24a146c80d414b88621992027d263082e013a049c2df269d01e62ed85e50d4501c67748e7b03763a8a026c509214a142a025c58d27b900ce7e48005800a00cc02580791b7e01342728fb90ee236b403881bf1bd901c60258033000a01342728fb90ee236b403c8dbf17e618f40d98d98809b012c01980791b7e37ac0028bf30ae20d541ac8575009a37b47be86390c7a14bc17d812d025e35dc6b092251a290136025803300f236fc6f5804d1eea04bc6b0404d809600cc03c8dbf00e237ac0028bf30e1e0a342eb8df30bfa052c6f88093115e06fc0268dee812700cc025800517e61c3c14680711be617f403c8dbf119a23a438886f11bea191c0db8d9880f301c4019804b1bd60014387828d17e6187c2eb856b0aea0abc7a48df30a1635847dc84ef0ee236b403c8ded0bfa052c6f886d31b5a1e64049832d02db33943df8c6a82971904321863f1bba306c0b68df48127338c36981b51be2190c6cc40798066012c6f580050e1e0abc6f9861f1e923584277856b0aea142c7b7807117e618dc32c93691be101c6019804b1bd600145f9870f00f236fc1578df30eee1d9403840798ee61e0c038cdf50c7237b2025c093029601c40258f7500f1052e002870f00960abc6878093964e001203cc12f1a0501c6002870f00960abc7ba85d71b82024c394814b00f213242358df900e237dc3bf86db1939052e02580050e1e024c39482af1b822fcc2eb814b00f3001403c8fce82971e641e8814b0eda1dfc6ff86391bed052e64c80bb8f7a3282049c0051ede01e62168d16809700146aa804b0c3e3d242b585750a16070c7dc404b800a012c7b7842d085634640028d5500963ee4236835b069e11ac1018f6f083e10ac2168bf30c3e0eec3ce879b0ae215d468f8d0f1a2e344c3bc81b71a1249e43238d1d0f2614bc6908ecd0a2a33ba025c005009610b46878005009610ac2168bf300f2191c68c81b71a1101e6002804b085610b468c8079292902466908d170a2a344a03cc243000a1c3c025842b245a0f4420f842d09ca38942b885750a5e00145f986230e1e0a343cc904d1a3e348468b8d130bf61bc41da85150e2232c45108cf30122239a025c07700f234640028d5526ea0d6c1a7861f114e080c03b82431f9e112c0254079800a01dc5f985d71efa343c1ac83550c7218f417d85710aea14bc6848d211a26345c1638515183901369b58dac809700145f986231aaa07642eb904d1a3e3cb43d085fb1eee233c2e74033812600cc0028bf3009601343238170809b052c05d80050e1e024c326804b245a0134019849917e615c42ba817f00f223649b584231bc6002c7048df90a5e1dbc9b640798ae215d403c8f3b19ea08c4324852f19dd05fe0258093006600145f9864302e3081c0b8936b041905c66cf81b71b89052e0258093006600145f98301029619040b8936b02fd052e0a5804b012600cc002861f02e638249b5818882970c0428982e7029506260c48db517ea081a0b8c6410c86081c0b84301800a024c02580331bf24dac03c404b81760134002861f0ad615d4922804a85cf0134002820f88464dca0a5c6ab0a2602ec049864d009a00cc0028bf30e1e175c325814b02fe4d549b5817105ce37a43b785191aea48dc355835b06aa08f46a293f5041e0b949168bbe85cf144c28b85151b0234ec79392371aa105fe6f185150015052e289804d090a12246f48d450a3248dc6ba40bb8ae2001430f804d0a6e15d45f9814b0c8e14bc04984991f721dc43ce83bb0f3649e479d804902fe0b9c66b80bb1b6a37ec0df8dc7248a3d2470784ef1ad102ee026817f090a02ea173c189090a377c6f48519264635d20bfc571000a187c02685370aea2fcc0a586470a5e024c24c8fb90ee21e741dd879b24f23cec663817f0313379470885151bf505fe04980050c3e013429b84991f721dc45f9814b0c8e1e741dd879b24f215c42ba852f1e76331c0b88cc1089600cc2eb817f0412067c6148745146a37fc069853f098905fe5de824f157105c66d58db90a2a36ba0a5c499000a3ee43b8861f009a14dc049814b1e7605c46d58d911b6a36bc0db84851b4e33049228f491b6e13bc6ac4171800a024c24c8fb90ee2052c79d861f009a14dc0da82071b2e366c6d092451e9212146d181711aad052e24c80051f721dc4049814b1b5e06d46cd414b800a187c5f9863f09323ee43b88093029605fc0c48f490463081c106414b8ae2001430f804d0a6e15d45f9863f0a5e12647dc877101261934387828d0bae1e6c3cc8231029505fe002861f009a12647dc8771012619343cd879909de05fc118d245297108366d381b71b21081e0da81bf1b2506266ac81b51aad05fe6db81b51b45052e0bf814b1b6d05fe2fe8777029636ac6c88db900ae05b637892d5250e1c420a5c6eb19ae06d44798d9681270134019800517e6187c1dd85710ad615d407e8093085e38046f08df726aa)) (q (ReplayFast.packedGroup 6 0xac550423198f208c422a8ec0915717dc3fa8637086522562c28856892b169c25283e90929223e4478c37111a1f2c60b4893893e035a447c89317be223c61f8591187a22343e28c169127223460b816315fe0e14544835f063222549e5488f911a1efc60b488d911a059c61b488d82c22bfc2d2836f1512223c61885490afa22348d888b511261712447c7bd0f86223c61f411389c2044c299489da76a004493248998b4a301a44ac85d28ba30a2449c4a91851223e96d8c3c911b0e4c54493f3185107e693f81f9276522262a58e4e908f166c11f92891052211a099c133029d21ee1e2854b1fd921c691a86f690df337c8e2486b8212240a0fcc899102507b60f681f906b90b2631c86fb0bed0b1616482c521990b1e80f82c7201501ee03e8934807f104425f9275258d005603d803f0029219e2f283290502179c2ed877090530dec987831d23ba1a4c2fb40098c7e47743368008904f0734333834903fd201e03283fe8feb19b432085f6813b0f5404e84788fdb16cc43747e78b4a28c42e2404380862b6c1f2861b0f5d01fe337807f0891005600a88948fc7005459e47df802a51523eec015286509fe00a827e8627005418940b3802a02ca3dac01511c91ece00a94248f47005473c47a1802a50aa3bfc01528dd1de600a8cb68eeb005497a42d7802a0b5a3b8c01527a91da600a93ce8ec70054961475d802a4aea3a3c01523d91d0e00a92828e63005493c4711802a494a004c015001117de00a85f680530054014470da42a003478b448989123ebc2439172891312142448f9e8e0700f41ef46858e061a145a9867f16ad1a16342868117ed1c0e5fc8b590d06302a37cc04716b51b063ce87990c1a1a7a2ffc63d283917be00281bb036a360a2f4c0050376341a2f0c1bb035a367229dc94b048a252222bc1ad1a1110de21b86b70d5a2f2a21bcbb90d5e331a1e5cfcb175a2ea21e0c5db0ea90d361ab834d056d081e0248d5511be24820f1c6650c7201cc33041a782fa078a0aec011254d013e3799460802b0574103801508ad008e33c823e803b17fc027401582ba081c00a83cb02c2525c00e8023018a49440d343bf84d2036a013c395004d0eee1939228841b201c2e24027864e3c8a00ac6c10b3605741dd836f041a081c2f785e1004e00548ee86a308de051c07f946b0a750ef61c993b2877710dc106815d09a20efca6885e90bc20ef400e8015077601b432f8438877f16542f785e1077e0eec350847f02760f02368c3930d9702b4362c25b276d19f66c5867d037206ec0d690d68cfb19f40d790c6868f04e41c983468a771f0c3e38a40841b10dc29d820d077a00741dd9301086914ee1df83bb08f214ec0d4450f837201d2106c15d040e083428744378bde1784351815d047e10da360c15d086d1af60d88d088c570d6c31546a780ea2e847504689835a06ec7484687800a07f233ed0bd036243f233dd1b3187114fe1b5853e8a7717bc2f0853b0d4519462d085c48c5700140ff4627904e21ea2f9c00506b60d3c13681fe898709b4261453b8b2e1a82287c7c713d112b625684b1153d0a9e1bd91dc83f703c429441c5901e17120d5c32d0761069e0d580230bde51040eb85e90bc2007400a819104e2069c0b0806d038a07ec15394d30cf907ee944837d0f320a840fd42a786fa1e6401385f3051607ee1d3835c838b007411f80150b365104138806d0bd2069c2f0819106fa0ef401383bb0c4e5344a3580ff028e11bc5148435262506ae11f92890b360df43cc82070bde17a42f08027003a00542f986a302c20a9c31581471ec607ec328868729a2508414581ab06ba0e9c036867b003a17a42f786bd0356009c08f83bd0f0a14d40e289130a76243c48b8309136507163e3850f12c626dc4c789a5038a287a343c5e9003a1a1c1d883950356189e2f485e1003a005403686268d0f00742f485e1004e00542f983a706ba0a2c16c806d0cfb197c33dc01d0046030c9d093ff0cf6243c128893e8cf709a42874651847e0df42cd814703f619441d393328ca3514c1d8462b803a04ec3159303077a0eec26784348c5708fc2f785e10d460a9c00e802302c2030c00a84d300de083448f898513d2095c9d342a7847e0df42f485e1004e007400a87ed03e60ebc1d4806d034e0a9c07f92db0c4f197c5164607800a1f7a302ccb510bd180e7f48fe7090e3d322eccc39021204ca2ebc1c90162506a2e9c1070fc5173e12893fe8aef16bc09c84d727be30e21e0c3bb07821be22b5c37d028d14fe193888e8a6f165c0e544e989d2116a1e3c51b207d0c061408327072a0be2103c07d1271035e40180d682bb14fc0ae8799060105760ae83c70a6e17a41de801d002a0eec103931282bb17bc2f4853f0d76163410685cb0b6a05742bb89e913c2277c48f89550d5a12742b545c384da476a2bbc3bd003a00541dd82068ad702b47d4453f8a7e29140b387bf13a514fe3e487bb02ce276a29bc3bb077a14dc21c801d002a01b229bc20d0a6e059c4df4537841a1f244f445118e721e5a287c9630156263a277c1bb035a43a20b8c171221513162d9853089870e5c93844778b1a0b7e2d985ca82bb0074011815c841b0b7c203820c88af1f1c3e589d2889f113c22ac40b08263b1a228ceed0f0a1ec477844378bde17a42f085f30796507c3dd8a3a8797) (q (ReplayFast.packedGroup 6 0x14ee29d86628cfb07dc11f466382ce08c44e787c113a914ee118853a8ca30e6c18142318b2208c22f7c17702e60dc40fe80128ad71e6440f453b8f8a1f2451e434782f205cc1b982b6858f491c2e542c58b4a495a147c7d71275076e29a84e283570dd469341998952194207bc59b0ad5004e00981ab072e0e6446c8b9a802706ac1cc8395002606641a4817902e60cb415c82b7051e03dc0ba81db0f0a19f2147c01b23e106662fa81ab072a17ac3ab80f7072e0e6400d8025023e066429d817502e60a3c3a08107201206b4809428f92f209144c8419982ea0a3c3a0896513220664083900a851f05d4866901f0332041c4a541db83b60a3c1639014851f0b3416290bc83b7440c162901e81ef004c0d58395051a0d2407b8761065a23ac4dd87bd02ce26c207bc39513721f044da401383560e5c1ca85e30bea05cc07b80130f3e076c399828f12e226544bf824502fa41ba147c5e30bea004c3cf81db0e6606ac1ca85eb0eae03dc1cb8173051e25b44be899102fa1d0485d428f8bc617d43cf873302ea066486590f3048a1d044bc41db802608c44878013046206ac1cb828f068e08c400981db11e50d1e118801303560e54193c7bd13610a3e3de8988802706ac1cc8013072e252c4a4894d072a253c0edc17502e609140cc817d2091004e07b81ab072e004c0ed896c802706ac00d8399072e00840618013051e01b4193817502e609140cc8e35209202ac0be8910864f004c00d806d02ea5294485428f864e06ac1cb801b00420e640618395002600940b989711376265448a81c9049253441b280ab068e3d9407f828f1e950c9e01281ab072a006c1cc811f072e0084061837f0bd617d43ab832712e226e44ca8915049202ac18f83a71f010c9e0ba85ef0156198c124832712dd198e7bd8f8f059a3d4a2f7c1391282244448587411069076e1ca839712fe25f409c83990036009408f810703b6204460a41db872a0e5c4bf830b04f60d941bf88430fb6076c1d39014864f52c44bc40f783560e5c1ca839906fe17bc193897b135225a44dd899303920d9409c827b0fb6204407b8944864f1ef4193823103560e5c1ca839906fe25d44ae89b11312267413d813928fa204435945ef8e024a22193c701064e012c2f789790f8625d22f7c32703560e541cb839906fe17bc4d389651372264409c827b28fa204407b89408bdf1c0402583490f861c044ce870927c6284a193c7070f761f0452341ab82ce06ac19387bd0f7228ba193c8ef0356059c3cc8a470f8628da0d5c8ef035608c43cc8327146e17863e38a42864f06ac11885f10bd6178c2fa87bd293506ae477834f035623bc1a783b10bc217ac2f1866311de15c42ba85f5064e1d5c2f7891312f226e43a28a23122e4d14686491784b62502489c8ef0bea17ac3ab85ef0f321ee43a089ba8bdf05d40b98db91b1e06b46d245e191de05d40b985e11b62361c0d88d908bc305d40b985ef0bc23632487c7bd12e923fe0da8e7c91fb414c0da90aa91df0dbc8e548e58026006c036485f82ee05e41b6835c8e0f268451e87071485207e1cc837123950aee3df88ee852724ec055898c848f1d1415d423182ce058c47e881f0462091c3df8a18848f217c2d99233046223f414985cb09b216cc2f885eb0bc605d40bb801b02e600844728509027604f406292090992109c34f8449040a15e41aa91a10482091c1398d0c91fb08c4420c84113ad0a4e2d9801b004a423414987ec91cb17ac00d921e90f747ac09d925890bf08c40b1885f1082058c11887bf10bf26a447289d712d22514512835f070a30e48d8885d279521063dd89ce903f2104009802509ca03fc2f185f504621ce400d881f10f6275c385885e90f721ec477c7c9148521ee38580130036217e0368e54903f08c440f4841846203c440fc8fd132d180e2c485ca8463239c1bf92a5047e4a241be88ff0b1a004c00d802501fe058c0b38147010e2b6c487823112a224644e780f10c06095c4c0839b023e26ac08388ef1f7a1e2c3748fc28c0724640439463138508c611887c912bd08c604386790e0216343cc801b004221042e585b3018a08c43e48a048463006c2f591e7063203c4380837f0026180c3c593f700de21ec1189441123a279440f946290830c64078835f010e19e41bf85f1004212642e3846f089215e426a89131082533448b89f713d609aca3148419082210c8d8885f27e60e941358a04922f160c1bf827b111226bc502839b04d640144c3488982722222489c1391246249c2c18889888216bc441487b81e2004c00d806f1112248c43d891c91130c64078835f06fe244c1d2826b11122792489c31901e20dfc42f886110862024a66827b291226b44f289dd073609ac8028982921f256449589c7142a09aca3189fe920713242e540bda4924fca001c003017a424a47fc013004a4a2447f872101fd23fe2c68163129a0df44738167028e0dfc4cb8087122226841359463133123f63df89a891e71ef44ce48ef86160c3c4cb48eb82f205cc4dc91e91329239e3cc837d239523964d4831913ad238e1a482f891b3096c132824f12e625b446bc3971fb9235624e9082896f18ec99b44a1897212dc2508ab8919f4e9c6028bfb1c79233625e84a916f5232e5528a5f14ca19fc53448bf9cca39340948eb2915f08f43ba823688ab) (ReplayFast.packedGroup 6 0x19fe8548fc51a4d161e4b58151141915ee32282c08ac70034525452194020546056815089f31fe407b44f5915213d2247c16312c1116e0b1845b12c21f2424744978b1a172a247c16708b60ed60b1895282a30ed41db85af2402054222dc45b0b620ed41db848f093213244f6891f1249123e27c848f092e16342e585b30a42158c50145218b620e4c29045638b620e4c1da83b7015a4fcc40a88130fd61fa424884ab143a150448e44f9891e125c2c685cb0b6615bc2b6845b0b620e4c1da83b70ac602b49f9881510261fac3f48491095615ec4fa89f309f22474a68854713f915ee43d8a168ac727b443d8a008a434ecc2a0887e89f327043e489f8891f059c2bd445b892e163422d85cb0b66148222dc5630f82125c27c85b10f3e0ecc1db8499125215ec4a19169091e246433c88870b06220422d4521892e13e4290456389f224f2290c5b107260ee41da893102124ecc2b188130b061fa449685210a3a4a943b589428af7246c3e4893c89f3112c2d883b5076e21642bd888b09f115ee05684f9940e16c424b858d02720ecc1dc83b70f921f044e28a0b0096072ca68870113362804078858309f1125e24b857b093213242d885870f7e19fa2c3c7bb13f115ee486849702720ee41db85b10af604242c38a0f112a20441418931015a280a2c3c90d0af604242d88393092e04e41dc85890b96280c2b6856f1142236449089308b0b017c980457b8b62125c1c985630b0e15ec2e5856d0ade16140b3887b0f7e2702450c87b13e9161624b85b10726158c2c28167114124362d9890c8ac704e41dc83b70ac620640a74497892e289c2d9892312191ede2d887b692470ed41db8499141a251c2d7891f815a222e248888b10320a0a24bc1090b560ee41da83b707264ecc40a88130fd61fa429087b1141a247c24b487f90261fa448e485990b221fc4fc84ab124921fe24f849d127921664f68a07096a24a233fc13907660ee41db858710b221fc22d867f02ce2742490c81927e5240e2c58902923f02b44a3448f876a0edc2478491015a1ab449e48a18f7e2722389c10f0a3a228440c8712923b0ee41da81090a3924664a394d11259245618d813692230dac93d48fd91fa02bc0558b2a91fb2ef40568aea91af04eca6480fe815302a43e580a90f7a235a277c4ef11f9242e955875491f70e340af48e580562b42405c1351016037246bc7c3190522f61db83b910ad035e06b881491570c2c1878bec90cf16343d7484788d62ba2414c5190a2a408222ac45517e11fd68b9851b20791f8e38787291edd1f7675a81af1cf51ece02293c68eff0734120477186a247323b4c7c70f76326a313c0570c4e478a3b2d02120561454812414b8c723c34039814a8ec71bc43b288fa8ebb185433780288027004c48847478026242a00ac01300291c4600987f48cab004c4554009802600222fbc013105117d600988468be3004c43345eb80263bea2f1c0130fc50eae00983aa8baf004c3ee427f802609fa189c013062502ce00980b28ad7004c32a438d80261eca1a3c0130efd0c9e009877085e7004c3b442bb80261d8a147c0130eb905de009874682eb004c45e407b80261c42014c0130bed0086009802880370bcc3d540138036004c1478013004224ea00dc0130042246400980210f3201ec00d8177068e0e541d393010ad60c4448a41738d6e175a012d2a501fd004e15d817700364c0403d82bb0be217ac2f185f50026058446b838c80270c9c0b9817527360aec03d80130986058401243278576059c472807b057605dc00d93010ad6004c1b683b1072a0c4419389ba91cb01ec15d88e51a1a0e9c1a34917836606e4739490d8b1e172a483c12b025e4052331c12b1cb917862d991e6804b00944938907016224320bbc07b02ee05cc98b8012852739fc77981b11d2508c61bb873680f70a4c03d823102ce0aea149c2310f7a1782147c021052508c61be8663122e08c4147491786fa198c3cc816904ea0e7c8e546638f32198a489d46b065d0a3e0108941051e24622b5c56b1d35244613f85950e8e46d2487d32117d1242e1b880b28fbf06143ef42f185e20bac1ae48f388422322477c28724b523ae30f8f4891cf107c16048db8e960a2417e472d80e61cb246cc5870882158a3f2c37d0f5103b617282d901d91ed61cd8357051222ba32ac3290f6907b600281ec813b166404e45fb8bf619520c4c60f031117e61a887e48497092c2fc42c98b120b7a0bcc1790591044e2db8112911b0db4a4c43bb872a0eea399c60f11b511a61a9873280ff11a403f462b869e18aa42fc17517e9210634a8f2a906b0014683482f800a361a40fc39b105d1dc61cd877084fb0de413e47b587361ed23ecc35117251e861c594b08eff0ca43bf4741871642ca399c35b0f411bfe14486fe8e130df47b6869d0142070c7ba93d28bdf137428445d38f32524a15dc2bb108115ae0ba81730a7739dc0d68e88868f217c00942938fb21f5c49a82311281030e183827b2999009601280af015a252a012c9870156255a010c79901860dec8e580c30a761c242b583a707520e5c1ca85ef004201f409d83470f8e009400d811f111a257c14985d31341030e47380c30e1314ec384807c81870ea40094021803600840ad80c285270a4c4af47098f961f1c4e747078b4a3f6a331c3a92395)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa04181498183ce1e4446484d108f125fe34d8695005125864b0802092fb51444b84935a11e24d215bc2bf0f0e0ada4bdc4bd095212cc6524979a8a21a7a151c005054525d622383b28797032c1e58ee492e7489c01c843892e3196432d802891f70e7c47d496f89be14ca4b6c70f156a141a4b5c74912a9259e26c827f07660f6483d49618e864dc20f6c1cd06f2235c8e481fd028e07b42b385330ea20b424aed2b71fa2199a4a9c09b129300e407b494581fe008404a80f69287007c2708ffa927302544ae47378d321cda492c5510a92330a491c2870ba51e0602f87808bdb11242f685e50ead246e25484b3189d21c62be857f163917562ea8ad70faa2b522eac7d10f9e2b4a2dcc7bd0f8e2d0a294c7bd0f862d1221bc7bd0f8e2b520f7c019001a03fa0ebc6cb02ce22f44a487a50d96166c92a92890c2a22f40b3807d086e075c07b83710f3214a44a3894303de22341cb801b06ba4ccc457895912a61e9436594d310e114a636588bd02ce01f44ac87a50d9622f40b3807d03ae03dc04394d10b46246c45d880301b910de3658167117a01f44ac88bd0d96059c03e85a30f4a166c92a81d701ee07dc04394d1086e249448d8bbb117510de4a488bc83af1b2c0b388bd03ae256403e41d78d96075c09d816712a61e942cd88bd29a251ac03e9289086e251c14a85290baa3a8a294c71524aa18541b88f7500fa53441cb8799075e14a434887470b724ea490785d50fb916e61798327033e039417f815d01fd14a630a80790eba1e8c07285b8886f09b40e6827c83af03bc365816712a61e9445e81d7072a01f44ac85a329a251ac49184bd166e300461984370a51248e2d18923127246c445a891b922a15f42a485c4922b1f1c66b45d58f8e10de2a48cd683af10dc0eb8953019222f448d86cb02ce1e94a20807d128a24541388f890faa175248ac96119dd075e3d2859b0d960dc43cc94d128d64954a2092890d22245407f800f03ae0d7437b895f84e2534a21bc953019222f448d86cb02ce2524267843701963ea24acc7c30f8e33ba48ac01f01ca3ed245cc8b912291f763ee8e8e92a7058436549499b12256467449379e7e1ec47a04651833e1942365c967117a1e944a989490d96257c59b8cc7070a24dc8d8885d12d633bc19193c128822e0a4b5c5912882300405e8b8292d313241e8843492cf1f24365496199922ce45c2824b17991b2e4a489530f4a22f4639816328822c345b185b10726317c25586ca929325844a489670f8a33ba4a4c9610f4a254c45e8967198e1644600835f02c62cdc1c293f32362217418c89490749259e3e4896092cb473c0cf87a292c70dec96d4961917a31cc629895f161a317c0e0c0ad0b5e158435681c092bf058c4a9495d813600824adc28b0147028c07b4959895633124abc37d28d64b6c07f49558d321a4c014495392a231c43e48ce892a31f2c3e38c72929f2d54609494da3aa0a2a4a5d05518652526132826918e5251e134825b170525164a28bcb04c62d224a2c25704922e0a4a1c24f04d22f2a3adc2ed0df61d6a4a0c79103c61e5a49fc26d039a0db42e181fd0c323d24387850c86cf47541b349358e1e11fa48dc93515cd1e963d28cf10f4a246c3e48c76900b127c05688049237059c48d493d8f3648c249dc045032524de66393f3166d1e963df89368a4314841f1415182a21e9249ccc0724ae2e6249bc91b02ce24a249ac0ab015a2ee2498c0d7050520164028282925f09240b9492d886624ae32293f692531eec63944f584da13d2493c25b22c124963e38b8292471f1c59b49218fa21f3c677491f820e1f9a48ec0ab071e093c9db491b917a01f448cc7c70f7a33c2484c107186923560138c2f07751ac62d786b0917b22f454a87c9159122f60b388bc8d631ac405891c523fe235245ecac70f8e2b22427c31b02fa213a450c5a3093620ae22091c501621adc82e45bf9056495a290c01109c5049617580e900ce049227ac32d059513ce07a91ea876b0f5446043b38e9a1d2401440bd86320e1405e415182a20ecc1da43b98b6e0aec0af43b387660ee427a8549114216fc279895b07261482279c549142e05843e484f2914315242d187cb09e605844ad8139117a20442b08a00911718e4397c8f90cbd13d61dc83b30a9224b2279c5491391123e1be891925621cbc07b43b9923a1ef495283b888b715a423c43b9877225ac0b0845a87730e4c0a484f48767123c3de83b2876f16548da43b3891e242448d8161076e0ecc450895a8767168c1d983b90afa4a2438084f3112e22dc44585c4876f1f0c48f81390b461f1c51f8a1728d60edc07889a2923f534448ec7c30f8e28fa48dc909091e05844b5839309e9242624787cb1211246602388c9225a1f92484c48f0f8e2742454c07f047d13d627a89468e5f2b6c3f245878b36136439780fb0a1513d650684a90b0d0ede1d983b9076e15f427a48a1a9a21f0c4b3488b921212f44b0404386fa166c02180f7008e1fdc1f286170fc9123e0a883b488b71f2c4ec43b580fa24da0a8c167091e116c4de8151123612944e24151891e271424783b5091e054448d4887888600a20a8c39302a121fe2d992b490b31cbc7b647138b561c4a247c7c9127a116c4f3848f094a281a247c93d070e281c0a8848e8f3f0ff41ff85db001a0f823b5c0692411) (ReplayFast.packedGroup 6 0x474c9cc82d103fe00440c944ef89de419c86281b1223903a605580e8818f007c00880c7077107b675981ed1d411da62dd87690f7a327a4e3c4a9097a27163de8cd292d71ea44b58790938310cc4be843a8c3b1e5430e8796937f452403a49bd8f7a32ea4bec03d18a91bde03a86f7037a06bc87346f7a27e06c486942a5854a0d72089c6590bee159c966879102261c8c38a86f712f926ee3e387bd19c926967a2852e8ca709a43299114931b09b49558730931309b40e6836d212e170a49fc47b03f923fe7518e9b025e3922479c5650ade11fa3f0c5db0fc120c62ef85e70cc11df6a2b852e8cdf445c25691850da6462a256c6cd0dbe461a074c0ad178103962bc866f0d3d013e02c8f028027258c00994d128824a242cd8043047e263438a85f70d26013c4b883f50872262429a404f92c6004c1b6804f28424a2438a898d047e0c74a20946b02c203940e68397115e174c37e828b248203a429940e580ee12b42dd84d3034a26ec84786a6809f004c4b1823f0d26166c2fb92890e2a5104a3594d10f320ea40f581f701ee07bc0728945009e25c41fa8972809f258c009946b29a208fc0fb80f728820a540b0826d0b76134c256804f1dbd1cb60578b248e2f272c75145e98f7a2bba0e2c5a5038a2262288d28d0a2116f62f48d1889434ffc34488ff1ce508465b58e28809f15242a785a31756247458a401392c6004c27a8ceb065a058402780cb1082269427a85bb09a212844ea89dc809f258c009832d02c2414427a85bb12f6133c06580c9042214fc4ec804f0a921f1c1278bc48423258c27a80c9065a090c1d489c7009f069402780cb227a43948c08fa70622084447e87d11739013e02788151006274c06d44f39fca43ec094901a83db06cc746404f8b7a15243e3888f24ae2cca009c9630026058405085990386074406580c9108207b4027872d09b204c435a84f312ce1c5c13f89cf12c11cb64b181d10192032c420836d28421df40d281ef052a1cb48f888f30f1220c2479c535084a20c64e993a08efb233c14a822d24b2259c0f3461d8c3a0eca027c963002602840e181d103da032c4208161019216641b683a9075e013c39686b512ce1c5c4e4472d92c607440d280cb108216ec0f7829523e223cc3a489710f2e3dd451641ed8b76134425089e083a30db44e240138b76133c4bd896306da05844f0801328421cb40e68397111a270437e8731246a07b42ca81d10a6614d42b883f706ba4a1437b893e83db0e5c0b0836d03da47548e9828b05a21ce444289710f191cc61cb836d24a2130c4ef91d523a62214398472d92c60db4009942112f616ec267816113c2032c06489d913ae06944df83610b2a04c4991806d0efa017c29a81d113a63e420e8c4d906da0e9c3c3883105a1004e4b1897b0b76133c0b089e106da09b41d483af0192013c0d2801313c6017c02d89bd0a6a1df439681d093c70d842dd84cf12f601b408f81310efa07464df913c809f1d4402787910f2a04c438b897128a20a1c042811d07ee4c52042c1d10042111c0424013819225ec0d289e32552004c21d84350cb619641f2859513ce006416887910dee27924f3d1f123e646d44f2d45104fd278e3be8eb280270fd41fb811f23e6007ca288013137e3b7a4f0c16106da2754a1089dd039a0e5c03b8d1506ba277c91a828b0bce4754a0549df872e073410a9251129b00644a649dd8196032403b89d68efb1f1c47e888f0efa3dfa4ebcea11c7a275c77249db827622fa4ecd1131f4e46044ebc6d711f9275613680c900ee38f44e9c7c711f926fe2de8549137e24742dc41b59d423a340da8ee0939f0fec4b88c3b0a6926964d289ce93a30ecc3ca49cf876627264b88794938f1d4401392290f2a047491d49c5839a09b4446898183fa080c7a448f39302079c3c887950a6a10944798478809f1d4402748dba9664c02101c2030c3207f2027c7910f2a183c39c85e7009e50d446d49c3833a047498f49c1872e0db44709251098647548e980670e6247cca2841ed872e09b40e6836d24a24484470923503da235ca1846fd8aea1bf41ae4085804224e404249bf978a1f445e449bd8032016c02f853505a30ecc16894509377026c57a88ce937302bc0558b2c936f1064761496392c61f2c3e38a9892c7258ca2089b58f9626d24b1c7cb13661f2c4db8963136926de3e589b30f9626d4a3587cb0f8e2e244bd8c6b18c62fac2d088b981e2152445c85c4936b1ef43e38c8093671f0c3e38c7e821b136408649b19822303c1e28c0c934726c44d18b08936302b40578ae0935f10cc01e843a935b0dcc8dc49ab8c8a18e421d49a989b214bc03492b4934f1f1c58f42af855e4f4a4d2c1870e4e196c9ec45e38b2e178a4d1c0ab173d259e3a6896693430dec2b384df0f561cdc8ee44a18952128425e8c8c933b1f1c561499b869207f24ccc549166525864b08099004112c67b7912d0409129e25884a709362aba258cab909622a9a4cbc43b086a18441f2499580c247c24c7c0ab015a2eda455c6931ef21f9218fc98f11560c7c60c40b5897a02d24c9c26b04a62f524c7c8ab131d264608e81150041263e191831917c10c7e18f8bda8e0b1c145f68c830e1631b2382d2a117de1c145f3498d8b361d342fb498992a64c8a4c3c28b0bce4b5a4c2c567149d22ae18a88aa9307)) (q (ReplayFast.packedGroup 6 0x17a41218805178107ae2ab81eb0f862ed20f5c55703d61f0c0098a75169e12cc046823f0cf21cc45cb88b3178e15242ae93cc8e6312cc383c08d04b64f34a1b81a68b7b1f0c3e38bd48aaf1c1c2e083990aae1cc4a68816113ba16f2398c7070afe004c3988399111a05843e182490afe1ea2446c57f0f862ac2398c7c316ed155e38385c10aae0e644f581610e62247457e47ff820e0c5409947d18fa22e3c3ea8b908fa31f443e78b8c8e0f0e643de87c70f861c1c65d8cb90ffe05844d347ffa9a232ac2a480130b461ffc4af8c2483f715240fd4871832e0eea3ffd4d1195607eca358bf68f532c840b98ca68e0f0e640b0801307321ea41c885a30f8e1ffc159827129a65344a35888f0e0e207e59988b915ed1c1e089899d0e0e2dfa3ffc7c30f8e192c5c6870716811ea600987c70f7a10dc5c787070f0b05842dc420d8a9e0834a61473190e253444cf40b586f202d2372c4d9134112b69cd8e34894f1b9425642b392f6129a151c2b30545189e31a86268e4f0e5448842eb936a492a082c2eb02091bde00981d68cab108c9c942cb84da0b2a2f8c39b0be1167e336865486b7150c2cf415986b60562315c62b27e10e663e5839906cf246c1b3428f86ee0a3c3d5449b8936318a32ec57f0afa32aa327cc3d0226338a1dcc7c7161d0e663e589630b76032c267864f04e60e645d18a6b0d5a0ee488c439984e61adc88c83992619193e3e38c628c871f1c5f5455d8afe1ffc4018881117611742ae85c48c0b03c430245f38f8e315a1dcc3991746098c5a3439984ae09245b3436d8d5e318a1b3ca8f09362a42168cceb0e4e00a20d2c07b26c506562eb80f680830654022804080f700dc4a4401392c601ec009826d06da0e5c1d881cd0169004e4b1807b04da0db400981a52842192a0d2c96300f6004c325826d06da0e5c1d881cd065a1cc416892350abe06944c4877923a64754336828b0ba61a7a0d2c39704da07341b685c30be60d9c890403b807606921a6d15b2325069601c834d2921068e53a80b11575044e2a4891e80f7258c1b681131e12190ca2081a309b2164c8ee87ab0d2601ec32381a50cba032490b932e834b069408941a38026190ca2081131e12258c1cc81a50cba068c90b949f0b6e009c32743998026190ca2081131e12258c0d183990772055498a92428227004c089864a8cbb004c95581a28c971f0c3e38ad287531ea403a4119807a0f92089c01312c6044c32181610c95010602080f68227258c009836d0b760ea41d780cb0c86510432e81a3099e129c4df86f700ee0464089878512d519760f9823e87734aac9e883b88c97068c0e180a113a904661fa86590231190e00984368b7b2aa4a688afc83470cd40d187c71572228455744d3927204ec92d43358f8e294a0d1c7c714e504663a6864a818f23e432e401392c6031c446826d039a0db400980b5838602844c0401392c6031c1cb826d039a004c1b685bb099e16f426981190abe02d40d1898922424a148e9806524d210ea0d1c0c7039a258c13683970b76133c1b6888d0b7a046405a801313ea2f440fe8643224102d64b180c704da16ec267897b06da0e5c44685bd09a60464009855f039a02d419a89892242001c0d140b592c6031c1368397111a004c99980b48c87023c9cc843a8b7b0734a5988da89a7258c0638397111a130c9288643213e53544bd85bb099e09b4009836d039a194c2948e3d1a2a3a8473280ad103e09a40838c2883d316f468640b5816a16ec26981e891b7073446d893e8ca71e6411f859b13ed07a633287690f86194c0f440c78026031ca2089530232278a4a9c4a9097a334c3e78cd08f1f30fc3e78c3c8edb028446743cb99a21adc5ea42a58f8e2d02063c119018e032c00980c90b76133c4bd89d31f523e1c36b824f0f862f520f5c9e913c907a63de8cfa83473fcc0da417993722efc0568aec818f258c063897b0b76133c009836d07520ebc08c89e30f32254c11f9289054a4d0c03693230c2a1a4c0f586f700be05e429a411982c2258a063c96313de258c1d7897b0b76133c00983cb018e278c11f81f3278a26fa063c3cb12c60ea42dd83af12f6133c009836d0b6e031c955815f0232068c4df800503d2184c1ae8eb30cbe179c31c828b1dce06143b689e68797258c1d485bb075e25ec26780130796278c11f81f313a61e3a1e5c97b06da16dc955815f0232068c51683cb087628b4296843d228601244f3c2a513cd0f2e7e783cb1dbe26de4db8ee08c9f268429c42a58f3207cc0f482a50c9d27de00d895493df058406447a9992e27ba152c2a50f5102d63e180b493eb18ac1b693f1076127ce1c987e693e33d947c581b11ef527be86181b1222927b61ca893c93d716042bf87c31979278e4f1852893d31f3c3ea8bd693cf279c3e88c4128122f624f3cbd5281230f24f0c9e10f9e1f5467249e38b4a278c48e89e597b21f445ea49e38b4a1f543e7891d17ad278667387d119c527260cf89c893bf04bc72649dd8aae2df448e887093b3183464749d78aca4b224eac69d1eda3dd410049cf887610d4308926887734aaca3c83b8939706fc75049c98ea60bfa284c4d90a1226340374509807a00e4284498d80b6017c84648ef927204ec08a88ee89eb11b410042d186da073427a83970dfa16dc136898d11c214cc298874d2816) (ReplayFast.packedGroup 6 0x3102020c5510a92010429b87bd0f8e2452020c7c719c5004e2de8013008210dc902892f0d09010602085370b0e230c32580ab04920e3c2d28c07102a20ec94f81730332170448e417382e624920ccc5a5180e46c445a81c503321b549ae455b8d6e247a1c8c5bd0b4224dc3de8013008214dc52b8adf20a22cd42a48b2f07221adc2ad49378b420a92491c7c715b9247e3578b2a848b072412291a6822715f408944b98972071248dc0b101562af248cc0b1152124562a48ce491f323f40588ab8901f150c40745bd8b7a23e2407c80f22f116f62de88930bd111c62d08470901f203c0cc48f98f8e2e52145c28b17ed0ee63e383b8916351040fc48af897a22ba41fc7c714fd20f63de8c0a8b431f2c47181610c85156e12481c90b4202bc254929f107e20f42ad88b103310db635b836c8317062c4a74405880a1e52471c161039707e44da859703961cc246dc92d0f19230ea2085371221072e0e589b4917f073c9b848af89522ff244bc74b1d15224e0e5859703f119ee1c2867a910f26fc3708f82835306a491783d9110d215e42b8c78911b223444981bd035e43ba449d0b5036e415a446d14f20fa06c486c4857936e105420d8ec6909f3b8476f84131da120ae02383e08fcb505462a472b80d2048234ccebb1dda04bc72946639d46198c72445a395d2168a2d4c6990e561f922abc5a90aad207e15880f6900b113490447db8696238a061c6b30d1e030a3d7c5b110551ea61c892668e6b23e493447278dce01d234bc1d523ad178e34b85e28e470c648df835a838f4c1c181408b86fa022a0bdc8430fb6071c0bd428586a20d5c14288ae82f70dec0bd46a58a6a261438891dc8d471ab48d7465d8b12142a2f9c55f269515fe2bf83fc848f09ec12345a39f7208122cdc339111a0cda2bfc807089912ce91a8944893707341cd8922889b19041d2d2b70475083621e863b086907e614581f90f9617ca0fcc161089a0a2c1d2820d0f8e4a24a68946b163e1c04655865d03f22fda226c28b0f8e26f2159c81310120aca0fcc39303f10e9602081d686b70c641af83a485171f2c020828b089a166c1be928912a21cc40e592db0e021f1c5f58c6b01e2126c1ad444d936a0a2e0b0828a87731f0c604428b80821a8c0eb92890e020df42cd857f0f8e0a2c1dc8731077a4b6c391428b8f8e010435181d725121c0435285a30afe0a2c259872729a2294c09c83bd1022225c56184d7089a215a393c7c323510a2e3e392890e021c1c152946b29a20a2a391c1cb102231ac5f58897297d07e607881f885172bdc1458b328e0f04244f946a58a8615244a8895929a22452351c6a3096610da351c5b90082246408485430afe27ca342c7c71389175e2eb81468c9f30b43e78c2a8be3042c0848af88aaf042c3a291ba82f707fc0bd87ae87770dcc9f2436784c62da2175c373039a1a1c46142d9a42203fa145c0f106b5009e01383bb02ba019c7cc8fcc83c32ffca688c08834f0d9412e831b02fa069c0f0808706821ea20d3c25d034d062e5aa873f183101063e58041051617ca08ac75107360dd419485f1050233ac39a89c3110a00a408a856b2876062c01082b903a60a8a159c31102690a2e020828b0b461ef43e38cbb29a251ac655865d17ee0acc45c428b808208363e187c7197107ae3e58a988083155c02087cb06cd01062dd820d0aae0bac3cc80130b6e07ac1cf84cf0c9e086c944823f0b360df438f87230e2a01e435187a308d201043ae866d297a0a2c955811b0ea2030413b826f04720b6445f813b109e023449b464f8e62155e0b0820c89cf139c85c420d8b7605a4106857f054a16e4a68946b066a12cc2d187c7103d08362dd820d02d1086e3e587c716cd083646d84b30b4a004c2bf864f041a534410d946b0d0a1f1c25985a50afe155c2e2823f0a9219e43838bfe8437193c0f5820d06e253443cc88db09661694009857f0ea20caca69821b04861c9c0458685011a12cc2dd87c7100a133c03a817d17f91a163e3889316ad083632788db096616940099205041a4f342d287fd2362495c32dc7c7111d08360099205011a1a94259857f03d616ec3a8832b1142270c10d8243041a1da43c887950cb619641b789ed00521e7439384cf1ffa1ce403a859502fa09bc3428ee28c9f07ac46d8013123e004c4888399096615fc3e183930f8e193c11f85870cf2246a48fc91107321e6411f92890cf2185435181d50e4e246e25987c30f8e1c1c60449118f861f1c5c648db8b7605a4009864b03d610dc1b88799072e236c11f928928d601e438f87150f463f5c4ad48db802622dc32581eb086e0dc43cc87510656534c10d8727047e022c03c85f50cda213e3e3884f14fd22de3e38a6491430dbca10489391722dfa446c39b24f51ea6a3280f687731f2c1dc4735865229ea398c5bb199e26ca2aec31b0e6907ee2d281fa854b1f0c1524557916a46c492b888e89ef1f5464f445da97a00821ccc7c30f7a1f1c67d41eb8aae07ac3e38bb283d707ac2ab83990aba53442bf87c70b462f142a4801314e62d3425985c5011a22dc11f928928d6220444b86790e022e5422e80f109ed17a63de87c717ad15762ab83990aba05842f4455d8f7a155c2ae8b9d14ee004c5a8808d0d6620545e080ad112515761cc855703d60dbc3de8a7700262d4404681612842))) (q (q (ReplayFast.packedGroup 6 0xaca23ac1cd291e472221bc46904790ee62a687fe874b1834851439996261eec5874391925231da1c7c79b0f3a00a2128c251049a2a621c4c58d0bed0e0e309865e816f0d2405b436787fa416431d8794869b0d9c1a6915b22a61dcc8d143678e021d9c8ad91950ef64552152c2a506ce31fa1b6c2c107490cd60098b6504b62a5a184ceb301a238da169c3790e8624e40fe42cb8e961bfa162c2c50f7e1eec63f42c599f61f2464142b38f821f1464042a584d6097c5c642618026098214dc01311c900ae009802a8517094c1c191b3287101f6009807d14e109863e48acc848b004c03e410f821e1d147b0421b802601f454b41eb86da07aa0fdc1cd06e60bac3ef81fc83f30284384869d0b8507ae5d186ad173d07862e28a4c8267295c0998aee81d303a42ea41d184be09ac56e41999346168a09bc26b04c22982099c0af01562cba009c5bb0266004c4da84f728d61f2c321411387121dc2009c0130226058409982b2822704dc45887c7026e07440f58761033204cc0f0828b0e8e22bc2a483930afa044c29b87e7111e075c080832b139107ae0cc81330b7a226440a883b0156074409b827129a607ac5ab824517bd07ae2d284bd1239074609983b8833304cc41f41378b0e04ce099813712c6086a09bc7c7026e04cc4da81f90b7613dc99f81d9051a063c1be92db033215240ec8308833304cc3e5856a826f07ac099c133026e07e4a208161124604dc099819903f2510445b94d10c9e16944668474826f1f1c0cc813302c20d94944870129a207444cc8b3302fa0c6c07881371fd60a6a0e8c13325121c040cc81d10656223c162868f0595074618d817d03a20a3409981d90116249c13882090a9d07460fc8199026653444ce80f10afa4a2438085970636212444d880d297e22f40b0833503f652243e38a8915460cac1c841338f0a0c6c0fc85a5054a481437b81c30142150c08480ef03a204cc1c785e8854b10dc4e3836f086e096c2d28199054a0cac32d94b5015a1a12152c28d03f216640ec85e302fa0c6c21b8e7704de0164169868483330a940fc864b0f8e0e4c0cc8399288224442d2864b0d8a02b49ae454f9cee41e403d806d00ba0164991805f0a9e412c7b38ff720ea02b40838626854b0584152464f8f8e2dfa1c0ca2b0a323962183c3070701178e39d8ff9028d175648d8a768b8b1cb457245b99f563e9c28a8f9c8243016c090431786be0c5c9e545a394d62464524438186be0e022cbc36502fa0c6c14d45878f8e20f22c0c34b18c115ae3e38c6a8aa31f145f5453f9f8a168a29bc5430e0d14a62d7886e872b0de432943899e6e0e52122c389048913de39894ca8133026445f44758afa22e21d8c97301fd0e561ab875a80371e6c00d439186e21d1c99f87ad0d2219644e841c980c60722184c17d04b63af2165c36502fa0c24a2242b38f8e2bda147c23d033e11a20e5d0392306145c8b741c9a6424b5c31e843a838b157c1204173872231aa05dc5730ced023e4e58ee0804f0d5c90340138396009c146801303f20b2c13683948083067c4c1402783f2238c2dd8169004e160404780bb0082075c47185b9086e203c3424027811e02ec02081d70a860cb447185b90f8e05cc4478933004e339439e8115872621aa020c28d0026238c2dc9051022a010432d8173820e0acc16240bb9126023e0fc88e3054a023c32580bb015a07242d2824307264eda05dc7c726b9023e1468013011e16ec0b980a906d60e5c1d885430aa215242a789e10176161c4908cf282e722cc020408f91c60a3400985bb011e14a4054836b072e0ec429f830502e6041c4c582c4817702ec3e784f6811f0ddc2cb87ab011e16ec2e0879911c60a340098169072e0ec40ab80770322178c150835d0c961c5c8488c8a811f238c14680130b7605a41b58397076214fc182808f1166161c59d85d50fa21e940438953038a096c29b408f8b76238c0b4828f02ae0a3400988c711c614fca4e836b072e0ec42e2808f0a5217544a9856b20323e1c08380ad0c9d023e146801302ae4d0c463823b06d60e5c1d8853f0b8a1eb4591808f0c9607241d4428f86d60a340098397076214fc2e2859911c61ad43d692890d220ac414780f708ea083235ac5d512a615ac75045c591c612642f185290baa27842d2856b0afa171445a88bb2362200c162878f103a193a2f1c7ad251211bc40f402785020dac01345c18bb617742f145a1a3561aea2c3c6b505624df22b5c26904b6223c5bf8add119a044e1c581128ab3099c12e8a5a8a6f150c405444f889e2e2a28fd207266d12e6058878c89533bc4733851b1da511c6442856a872b073405a43918d5a3172124d0350a3645aa109cc2304261b34369918e8427465c36f9190839312f40ccc4a926b902c62ef85db0ebd004e23880130b7a168405882490a7e090c44981f90a2606642dc8437071e4ecc0559205072220540e4873d107621c41094249816216842de80131126144c0918248872304241c7854310d6147c4dd8559199612e43b442498b7210dc05581090d0a032c06486b71ebd02c623880b1073207e4a2082710a7d02c62d080130a26048c15280130212150c2de85a101923d6c05880ab11f21f5455d41c582162c043ea888e83330a04196944f072a0dac0e1945105e62352009c1d700260e420b9c7c30f7a) (ReplayFast.packedGroup 6 0x2f605e83a10f920b1205ec77b0b0e17b43e4877b074251045518b6d16321f140928591017a32322f6c1630ef5161e2c387c5024b04942f68c4a824b059c092458782c61f242c38b188b23164422a87c917c51dc69dc85678ace4e12163c5b3058d1da674c85191cb51b8671585191c2d0c461888bda8cdf1f949fb45a582ba49922c3c591074211549528c9102fa1b2c23bc4cd08ed14a61978794859f1f4c22a41978f1214ca075c4410a51004e172806700264b5a06ac3e115660f7a009c7710ed241941728067032e333432486470822004c2db852f01d6159c2e580d481d7159c2db85cb0489004e0808305023e03ac297859d0b66161c2d2839324ae204c42882cf04f6004a253c66f094e1b9c37091268ee301dc99c90651e4904de09b8a928ed34cc483287690ee210ec3b9877b848a03523b9c2e502c6048a3b8c2e526811da683282e5080e2274208476780da01dc02f84328eb706dc4808d55217d1d4e84b80b6849701f412584f68e870194839433584ca0cd239dc55710a651da061c5b10b7e1cf4a6280c28e6f091412c464f86ae2152208c84f0c9e10447694731a0aa30f2396d2072411177e084810b15f50f062ef83c08e0f2a148344697846e1a5c11d46ff871e1e8a0e3c39b038d131e229926326f6131a37bc79905651b7e3cc86d384b21f2436946bb84b21aec3e48a9a89e713cc4838fbb025a3f82369c7bb15391aee3e082588d6f39ec73b812d1cb117a67698eb1025a398a00dc7ab23ba006c39b45d586f252ba126c5e90b8609342ea46b599da0812106c65f041a1992347c321064a31fa342c7bf19a51a0ea1182cb065d1a067208e33036238c233bd4410565104632784111dd1193e427841b081e3b52313d1510362436a2f6c7c91939178e86f90ed0a36403a2ecc8292275171628a8517208514de1a4945e857f3ee415f86170c4d149e190832506223062238c1b11cb10dc63df8b4286d7186c43342538d5a2efa0fac1f512f1047608e8c5702ce094a08ec11d195e094c3df87c506e232ec65c8b1f0b224a9422a817d1955047608e87c519724a941b5411d823a1f1465c411d86d6094c65580430b2208fc22a80f108e22dd4349811c88e3094c2c8845502c62c7c12c80bd19490476129859108aa4a243808163163e030c61287150b66125c1be858f0bea13344b883f5262a10e408e826e86e3058c129436b8f7e32ea12cc5c504b2058c52942598b8a0964293427989b2138407f425984b21efc56a425986e22a641c2836b06fa176456992a525122b0c11f87010e3e03c40618a8904f22184409835b0506090c2388259014a1ed213cc3710bb22b4c1be8537117a0dac54c92890e024a9456180f101862a243a8871f0e2a0c641c28799108a53341a0827904b20d6c42e91b1107230541418101014a1a942f18a730f522ae22f1c39b12c909663cc847107360d740e6825888e311c454c45d986e21f1454c453786e22a641b5817d15864b6c3e28ad28a4f059c54c436b88aa0dc41b58a9888e30934539437182ce17121b5c5c50f7e1f1456a859115a5065629385ed0af100962c88024815702ac0ca8adc815714dc055816716cd02ae5c1853706d62dfc0be8371015505f62a0817c86d74a941b543718b220dae3df8b8e832b058c29b414f8b620e4c4c5814e82fb0c6407885d880fb091403e83af032a05f4192865b06220c9c2f1839706d60a0423882b882fb0dc41d7819504da1524325855102fa41f427b85c50f821ab4193907f23f218dc31f87948c97192c193946b0535192e3e085c486e309b42a485c50cf2193c34082d706e21eb20cac24504da06547fe91df0b8a36143dd82d6832b0654015829b8c960b5a0cac23f005617140ca87bb05350656136923f001a003c9aa819486d3176c1b4465b86361542329ce5f1cce04bc72345a1a3f21682327c8cb22d216ec2a486830b890c2e084810b15fd09861228260820705842be85e30aa2192c16b830b0c9e0c9ca6881030b45193e0b087a10af9192e3dd85c48c8746c460a4627808e0f922fbc7e12625129e253866f0db21bac8cf454f885e00f41f1404187361d4c02044558a9e02ac0b18af68027004c22a403f802600fa08bc013022d17a600994ac8bc7004c54345d5802629c2260c013098117160098acc8b87004c54b45bd8026328a2ddc0131559131e00984c68aab004c2aa45a58026307a2d1c013158116660098b308b2f004c634458780262c5a2bec01314a115ae0098c468aa3004c53e454f8026300a2a4c01314c514de0098b86897f004c25f44f780262ada193c013159d0b5e0098ad084a7004c65941258026326206ac013154102ae00980ab1812300c0b385508157004c0558c030b1e059c5f585b30b96126453f83930b620994a088bfc8157004c53f83930b62300c2c78149180204249d988151026200c40487e909ee2fac3df8c0b0f320df411f928925b6185438a8bff0a8221ac26b85570a3a1cf43d88bdf0a6e0b5c0ae9293028e021c0928327172a094c05580d4864f0e6c17d828725c64a742fc4125824a0bc433883271ec50b5e1f3873d0e2a0bfc16b87f48a6f0c1409a44f78026059c60144bd897a13dc29b81b1204e145c89a4543a7ee0fdc2194537a1a2145c80644f7a28a06c486a44bda0f23dcc83a42c59596327a159c2c50f72)) (q (ReplayFast.packedGroup 6 0x7425f43ed885a01d42298087002a01dc9b384c707da418c21487aa87db014424384c107d9131e216807500ee1a2c2639063085241a200ec8a3079100562c9842d002a417c00e8ff50026412428980010f72151c831862f0e8641b22c9c01d1fea01dc00a905f085a144c000842320c61eb493745478a8e10b4289800100ea01dc83085931e321ee483184290e861ef48344593885a144c3d3401d80ee419c28b90630852108c9d1842d0a2624aa00ac42d0a26000403a807720ce1ee4831842908461d0c834906120da164c3c1812f0c4a00747e38f19002a3fd449693a28f7310b428980010f72419a216d06700ee10c4834842d20be06dc824812f26ae3f1a3e3c8c71ec910b603b842720c610c43e582d500ee109c83187cf1f8e00e49a1904900ae10c4834862907e221dc452842d20c21f1c83347cf80ee10c4834842720c610b4830906709da219443688a505aa1f2c25f47c7897e139427587c68f97419c28985170f961eb683385150a2e1eb483847cba6823fd23e3d06f05620a523e1c5b303051ef62c9801c8a8f151c83347b98a2e48dc7fa47b58ace13123d6c2e91fe91eae37390688f532a148368485007d1e9e24080008f47127c24e8258898349d4260478f801a0f8a3b3c7bb16051d9682086d5206d1c6e60b8107161d17663b285d92266146c8a645d98a2e176218bc7bf0f9209142da8b4307221c6c18b8ce48e3704242a08321029d0c5e12285b505661efc3e48391168630e436991b110ba15b41c393bb062e11522dfc4a504b10e461c887c90b7d16662a284a8878f0f1c38d451d8ece10f203ec16700f9122e783812d1e01120e2418b0b0f922cca241c1670b31049635d86d3024a4a94549412589ca01f42d988bd1526135c2da8a4902722a442ce81090a821e3c54e85c7077a204440988950fd214742458483024a40d23c7ca9300fa16cc45e946b14f203c42a085b514920e4c18d88328caf01dc14c41758c7e05d21e3c657078e46723c2cfd504751d4e1b993d28e0f0dec4aa93d28d633c5479e85171e8501362c4804c8caf145c28a904684a3168c1288a6a89df0d4c1a48752875313bc1d4841b082a437488381ad211115568a59131081644e2203c4070cad130620384c0879b101c1e643c9880e0f2225fc4070aa90fc620383f087df101c1f743eb880e0faa1f6c40707d9107620384be817b107405e4419883202f2257c4af0179129625280bc8947128c05e45538aa602f225dc4bb0179105e20b80bc8a8b151405e453d8a7a02f2209c4130179103e20780bc881b103405e440b881602f2204c4090179106e20d80bc8b8b171435845ed8bda0e922c9d2b30e0d0fce31a83f2898f105c2634251849e094226dc59309b50e0e31e83828a9f18442a7441188222ec2391c35f0e450ed600683b487570e3c1d543f380ae0fcc0cd477b8f72319239bc7c50f7e3352359d37319c210f22dfc7bf19e1155e308882a82671b2ca6887a481d303a40994415882a02f227bc4f71d65152e95a84d91349139e2a580bc82f70acc63f817b0b7e2e3435988130fd2204444088190b620ddc39b858d027222cc8ee944119c619e465c85570b0633bc2d985cb0ef6126466884e7276116fe35991b110ba0c3c1c593c104b105ee12c8455071631fc35991b110ba0d6c121830f048e33bc39b85b30b6216fc39e881106be09ec2c68799058604e40a482a528821b940bd852f0a661a4c0348943023d1dee1878107029d08c68ee82310f4d1dce36592550f491cb63a4896e82e305c428b8515203d17162e2903b0a36465238dd17d22ea40cc29a85190d96012c3d2429185221152385d01702e2146488846d18b1608045b7847c8d6340c48b8851922ed1abe11684050ca61e5a32dc0e3023e1d447cc465388720a6426487f68afb06bc74245499c6e38c40d78e32892b125405e44a7894e0962295c5250a560cf2151c5490af9051e1ba82a3028d1786324806b0bc10c261848e9a8c97034471746278c9604bc313464b9c9a034c70a45498a92194a313cb731dbd17b631b92ad06f6255437a87aa8baf392472680d11c59168e13285a283471364984857882f305e40d18a548b873d340958f548b77189c83f45a384d2093c5d145918ae64bc429283028b0f149c52e855c84a71abc129457d8ca63ad40958e4a89b71c6c26d420d841a10f22b5cedf1c9a04ac732443d90ae10f405e45518f922c422a4c129025a393a27bcedf025a3992227c12d1cd90dae92e836b07c110462c6802a87d300147e78f6f078b117c0c143a187d202f21b7c39f240e1cb42bf82c126a50d061cf88e106190c9e193833b95ae1f1454e43278f721efc54d42d7840e080214dc0d101a63c1214cc43b082202f2130c06920e5092e22780bc848b091403e402b805601f2081c3c5017901f6325807d04c2170a03ec73700fa1f04193407d853605842be85510b4603c439b824b0206090c03e865b09ee471466e86b110220cec1a085bb1086510414c870b05ad040e45081028497040c1b7854928421cdc0b0824b0af90a6ea68829a858b0dd42eb40bd817a059c3bd41259dfe3e9a05ec0bd024a0b145ae9441189a1eec62442c5817a312405e856b188a16b454684ab02c61b445824125858a02f40928c48858b059c39b81258ef6059c05e8163160a2a3462181c11889) (q (ReplayFast.packedGroup 6 0x27c069849905be040c3138e27025a385c0aa8994813f1264121809f016a0b7c5a581038276065a05ac0d101a602d414d88c700723c2c0958f1102aa527205ac4812602016c09d85c2813f03440698eb51f26120479c4071848601dc1e7809f016a0b7c038810316963acc7e28eaf082e102475b8f1f1d61040e1328077013e02d416f82b9065e058c03883750cfe040c76188e1095e39846078107160d040e03b809f016a0b7c15c816300e226c416488e11cca041c583810309050b2625784a5189d01c603882b985720aee015832e857302d404f83cf00ee3acc25784a50b7901c603b80b505be0f3c1218071066e2d2c09d8337032f2384151407180ee02d404f83cf00e20cbc75984bb095e0472038c077079e01c475a854520a21b2a038c0b5013e273403882c90d9501c603b854504862ca4038932120ca1e242cc40b5899a027e1e780770486027c1268335039a13441eb409f879e01dc12180a90b4607341eb80a90b16027c05080a90b460734121827c813f02d419b86f70cca02a42d181cd0b160f3c03b8243057216d41b7830d017e030404f81fb04961c3c15d409f873e3db404f846d08c60e342aa8579288e13740cb42b9816a19941848337069a02a40d18f950af6028403b82b9049502d605485a3039a162c12183ed016a09f44a043ed814202a2186c39f061a057a1f5cb4b03f60cba1ebc0b501422d2a1e7c3a304d233da1e4c26506230c6c18841df84ca077a184c26904ca31fa16fc2430152168c0e6834124660c241e783c905be048a1e7c243119e04ec2eb812b0e2d0d06121839f0682057ca4585b5061300ac18443c98c963992184c117065e0c221e2cf9d0a2e3d621d3ce27083638a219ecef705e3106476742d59d96106477a42cd9d82106476a42b985720aee12180a9099a11ac10042b984863554387937511be168a066c24317860ae40668e3b081638e215cce211c46102c713425b9dce103c76e425798ca02b458841a384ca068c05681df84d22c3a0d1c26918c5065e13287048303135c389417582ea104c205916682eb4654206916482c3264c5d2825718fd0516134824f04b62d3208cc73f0e6102a6132826904b62d9a040cedd1de201d62058ece806b09941348c6a803b0074670801d00ea02042a980131e8a02a4331863b241200345ad8e9d0c1600d495b8e871e8a3974753816b02324e5475681611d561e2c158823f0d51046631d9209001a2d6c74e860b006a4adc7438f451cba3a9c686816b0bba183c75584eb028a058408c8eac82c313ac16686330de21d8c478889f11d2054499483ce828b3a9c74e89d91c3a11640ef8b71170223cca2b8196823318ec904801702320514978411988c61122054c01d00ea154c31d8f451e3a343408c8789075a05840ba81812556057c96f8757074e387c26d80a883033c74686863b2412005c95b818125e2162426541819c6a19cc11d817882eb1364957907a82c30f14386411990fe091203ac075023104fe16482448233338400e407580ea091416485b30fe2429a040cf29003901d675084151d3900c616485670b660cf4574401d9d3e102c74e86110cca1e247568fff0f623aa200acea1081e3a7a009ce7520ce01dc2168015003a10bc211906920c618a4018813f058602040b080751fea004c174904920e2015c1f88877114a22b425f88f509ca1bc44be906e80eb05840408077003a108c831842f20d218a400a842d00ea419c105812b10ee21e47e388a511a21fdc25f906f09ca17f408c84070c2e1b748354081810201dc00e844b0846418c2179069007a10b403a8ff500aa05d401f84870f8d05d603b801d085e41a42168726827f007401e9067027e3f1c095818082c301dc00e842f05a904fe0188077003a10bc8349067027e1ddc3b7906f25d641c209fc031003a00f403b8423105e04fc0ba805b244a47c494985b7057605842ca83d70a06068c4ba833282eb04fc03b801d0846418c21790690c520054216807520ce3fd41058877114a12fc2728294827f00c403b801d0846418c21790690c5210b403a9067056241bc2fe80811fea082c43c88d10dce101a040d3fd003900c603b801d0846418c21790690c5200f400a906720be04b43c1812f1fea3f1c1f5805b10ee229425f84e5252600c48f88163005500c682f803120ce04bc7e3812d1fea038c00e8077085e41a43c180150846418c31483eb10ee229425f84e5027e04f402d803d05a64a4c09d88ad00420f0c216807505860a0415c861b0fee112c9a887a90cda05d483888f50dde1dd43ad4031a0ce04bc7e3812d1fea038c00e80770846418c09e803d00b60084417805700a241247b2815501020bc48f8401d80ee0074018842905a900c600e90630062419c318863520e2412442d93bc806301dc2169063003a418403a906707da3c640188453098e3fd41e4820a898f418421680751e32114c018801d00ee419c1f583c990e6227c2a683c887d70054216807500ee0fac1f88487090a015c7b2906d209208cc90b43ed806e17340c0401da0c2005403b9067003a3c642c2906307da131c43b88a5097e13b43f944c7802a10b403a807720ce082c1f58ff5090e3c847b243ed803a3c642c29063006e18d49a19048803b418400a842d00ea01dc833803108a60fb47b28059003a13b49818fc6803b) (ReplayFast.packedGroup 6 0xa7e3ce8359052a07bc949829f0606176c039875105e7482c201824a84170dec1bc81cd0e1e082c1cf83e484170d34387837b07360de40e6820b0f3a0e34179839f8c2e0e7a1c6c379127a1e741c687f70f190e364b885568417091427e870f06f61fdc0e6839b06f20b0c0b3858f04120d7494b82db10fe1b2c1c683c50c2e428c676869f048219a43fd933700a6000c1e385c702d618240cb820b07910f2e31786330c6a45ea105c4a9041618bc31a8ed88417066c410882502a221e43788e7104163b721e4c7690bc50f160e683790e1e0e7e09d8204871b0de43f0813b27a50dee122834d039a0e6c1bc893d02ce02841bd820512fe1d3c1cf838d08d60f44464846500ee0f141ae87c305b61b2c3c68545118a12a21e2c2450ae2180a1cfc0f325260d64328438d848a07341cd8379127a0284102897f0e9e163c1c6857506b2141c328878b045a0a6a1c6c24506f224f4050820512fe1d3c2c7835d05b621fc365838d0f1613fc28e82e7848a163c23082e6871b091443f845b099201dc3c68ce10b310dee12280a106f2163c0028f710e1e24d42b480f286e307344bf80c50c7e09021b7c0f325260d6417c4363839a425c8e4435392d209121a6c167056507ee26681fa869309141bc858f0b6609e44b686b486830d2400983411d350d2648b853a81af3a8c06b8e9e868306bc74340b98172274219ac74b28c1005600a8ea2862300349cf430d925a1e52089c10b0ece0c2a06fc0df0225020e032808282cf059c122430989820fba175d0190dce407216fcc5d0b2e510416f816309050b7e5498c51038231aa16cc37b21e247744aa86f312dd0b3e3e48c5a857f106c750425d81520afc12e825884a7094c1e542cd881e1054760407d80fa09643e48a8e85931f2412c42bf857e01f452d42bf8f8a299a15dc01d19150ae60e6895d046d0ade89691592151039e27f80e683eb081430a81f4853f0bcc181429b9a321af441a417182e21c2a142c163048909f6190831084ab117c023850316b50946128826704b1093628d90148493154c0bc423d8dc6096211acec31da2102c76f421ba5e241620b0c161153629d412a8258842b11c473441179056140c2ed8117002e4822101c1e30a9507ee7598eaf082e3ada0efc35f0cf5076e1b1867b06320b3a0e5c7c906e106ae3e0855083471a146314187a0b248e47f891ce830b3bcc76b84131dd505a62d99321121e13120adc15b059a3b4a0adc413081a3b120a3ceeb1d921064779412d9dae3bac2058ec8823304644a541178bba0f642244103906a115c68640f3839a0e6c52e82d881af102c74e40d386924bfa060d2e3048102fe348829e817716b4056905d0ac1027e1cd81cd296501fe2d98c7c80e309940b1821a80c715141d08ed280770e842528ed0805700ac2d180a9039a090c031803b0b6a0c3201dc03b093201c404381df034624c2038c063007600ac2d180a9039a090c038832f0792171c18681a31c6e0de4693948b007213ba038c071007600ac2d180a9039a1324121837311be07f41018185050a0bac0d1858f04fa349c59d9289055a03cc01a82bf08ea1f8434f823b010a50740338e37178604b40608e6e80c700ac2d180a9039a090c04f832f06e6018c0fe82ad0355018e0158163007601c401584c9048602a42d181cd013e0cbc19b8f21027617242e3808706e648d4942806300ca01fc31581ff046a061c05f86cb098a14d405d83b2817f00ec0ef80a50932035c968407fa8d60dcc3f0935500fe47e433387d906aa28e415b85790e321ca40ed409f813e00ac2d180a9039a090c0b19485246a535c46380b5007600ac2d180a9039a090ca4288c702c648d4a6b858f06e609f40fe8b3b16de051c01a822f017e034c737812d1ddd034e06081b31d1d030609684eb1cc102fe35f8eb4813f168c05481cd0486027c2af923529ae231c1bc80b52131027e0b1802b857600ac1268335039a00ec1218379013e004409888d70386133a04fc33506f2027c1268169017e03040ad81cd04860084069813b0d0e4842069c169013e231c081409f849a0cd40e68243005605a41cf830d06f2085411e8571129a0d7201dc09f049a0cd40e6803b068205a201dc09f0576034c240803b11c2276a069c09f022e0cd4126824301a6231c15d8b4a81a7073408b800f001a157c1f5847b06f207f204fc0710486027c1b0890d0d964ed4069806d2602003c0e593490abe0e7c05481cd03f6147c19783c9135e17642ff8fd50ccd072e486809f01a64c04981847b00da0d849da81cb2466175405441cb848616d40af834906a60e7c0fe897683930f147d341ad81f603440cbc1cb0492146428a902e81f7065c07d85190a363e7a07dd3ad1ead034e04f805d00be01641b0890d276a1b2c12180a90b4608ec0e68fd50682068c0ef8109275d027e48682df00e2090c36581ad066e168c05481cd11c20724069829b01f612a4713851f00ca027a07dc54101f600d214dc9ab0f124cdc14c41c9848601c416f81ad03920cbc47086a7055a15aa0d6c2df0076238427b41979f4a3ecc28b8f60825306b474240fb893200ec15d832f066e03ec2c487708207055415140b582760a8a04fc39f250900ee06880d30486027c1e480b5015200ec03688c700b6122c0818f5b025e04ec7a34103825a04a409d8f4e816b))))) (q (q (q (ReplayFast.packedGroup 6 0x1141b1401b8a8240b481f84f11f81005e12280090006059c1bc81630b1e005c00d826f001a016402f827d065e01dc36585d91faa02c40c9807f00c2408203fc5f10f920c2a030c2450bb240a48128f550a82123425e814b085e1ccc2b390230a0e1b546604039835a065c37582588037091400180170b1e16cc00d803904f214c43c085ca80370914001801702ce0de40e681631a4e021c00d824303e24c040fb807700be131429a85730dfa137c11393e100c225c48f24061848a14d439e832f0f6a1264030827d111a1b242dd406184b2223c22a80dd0ffa200c42688630e820c1c587401b848a0de469381630b1e342c0e185b30006005c0048167039a08ec11b8fb706a20d54269857900be263426f853523a20cbc03b82450f6a10c48e98510802f09140b1949c8013091400181630012005c00d824500f65274036805f0dca131200dc24500f6059c199831f02c601b402f8060802f091400d800302ce0024199831f03f2058c00b80618d96048c3ac85d8802f09142d9801723ca1b942974017848a16cc3cc858f0136010c3f690af032a005c8fd401b8006059c0048333003623dc3878a2c8037091400d800302ce0024199816300c2176c31d83f502460a8c49d8a2c80c3091400d800302ce002419981f90f32058c2c780610b660fdc03f88ab1286047c16c407f848a16cc3cc858f0b52136426d92c10af200a4223817680c3048c8f382a3001a07bc2d484db032604ec383401b8006059c0048333063e07e400d8061018e07ea030c01b06660c7c31d81fa803709141bc804302620daa004c003001209141c486450c76059c2944009848a0e242f281f9254a010c2c7930f0006059c0b18009013618e44b8801b08ee048a00dc5350b321b2a004c2450712179411f92a50006059c1bc816300120cbc03b82950cb202e4693879503ee1e12004c07b254a01642594003848a07340b1839b000607e400492a50712010c00d807b0abe090431b86410135006e122800900060e240fc92a5008608fc24d839b06f2073401289451a4e07dc11c9207013e18dc04d4009848a000c24d839b039a174c1bc80090036349c49c80610cfa17e200dc2450736073400185d300120bbc24d83790b1e01fc39787350c76090497187ed003501fe1228009000607e40b3849b039a0e6c1bc893d02c601fc09885a9032608b409d8707048a025426690f10ca60fd43954095848a10f414c836b199a1caa03fc24506f2163c00d4009848a000c1cd8379039a163c00485d501f2006a004c00302ce0ce417f888b06f21e640e6839b127a002407985a9032601fc383863f0482231c516407f82760026122800302ce0ce417f81cd07360de42c7807f118e0024120407f848a003e1bc80b51a4d000e0b382b3048a003c0e183791a4e02542c785d50736073400185b311de26443a8853513520fdc02f80650a7e090426690030879000e1228379001e070c6938087039a0e6c0b381630d96000c0608f9704861b4c03f80e50286127c18d832117c9030694e83a50471000e12281670d960de42c7800f0386349c04385d502c6000c991806d118e027c02f824303e200bc03f8499000203040ed831b0285076e22a84b515e503060848143060a054203fc0dd0ffa46c41de805383960e62017c1670da5000e122816306f2003c69381c3005e059c365839b039a163c029870f03fe090c001807f083e03042e5857106ba0a1c39582a3060a1b4c0a1c0e5093e12d422a8c6303be2caa072c11d095632a458d81db189d03062b5872b050e34541ae407f80fe1b2a001c379039a014c38781670d960e6c14d8a2d06ba4a5c16d85c5000606c41e4407f8a8a28aa029c245001e163c2ea83791a4e0e6c0b3805300fe026e21c824a80ff09141bc81cd02c6349c04a858f0baa14741cd893d00fe4cec120407f848a0de42e386cb1a4e190405382f30286006403484e3054614343c38a2b0ed2085428c812b1cad00be1cd81cd03ee1f848fc8238801f09140e6839b06f224f40b1834d005e004400680f90136011401c8047040a0a5c007807f0182138c07281c58f1a1d3c17940e5848a163c3c4860d06060d640e2820b0b8e0b9c072420b848a172c21a856f08f217da0e2cf2924562302060c39b0ea214d43c6863b018101fe122815d05d20b6c1ae857500fe1e340cdc60d0bd5003e0238039001a003c32d8790818307344bf80c0801f0034007839b039a0bfc98f874f06e2003417980c1874a0712017c39b06f200bc1b7834d005e07341cd8379127a059c07a816b033604ec10280c112fe0e941a482410d96231c97184b70d6e17a43ee851703eb397c0d78e5a83370d34017816b0f2a1e5c3a7850509fe09fc28e813b048a07341bc858f040a171c34a8cec82d71ecc7ba8796818309141cd874f05fe1e443ca84ff0c6e18ec03f80c082a312f40de81af2021014e0e681f10326474c11c402f848a07341bc839b03ea0d7416d834d01e64a5c105837b127a0b0c0b3858f041204ec029802f0ada171c283878b0a39014e7b887b30f1900be122860310fe1b2c27283790b1e081467684ff0f1a17dc21884250bda25c40298003078e0f2433483cb0c1205ac0cd88210952227c0a886e10de200bc1e68ece83eb0914105837b069a0e6c1bc81cd0b1e15d41ac8005053e141c09d81f506c5) (ReplayFast.packedGroup 6 0x106c8ae916f00df00f4974806f00b614d43d280610ee504a676e84131ded03b603a854500ee04a419e82410f4a1b2c02580b101da23249778e5702ba04ac7384241818e01d403b8129256e3bdc19e8e9907d206c474241299dce020620d8ef680eb01d467080c70a9601d431d8077048201749098f45001a079c5ad8e710256395c989813b08fd01d603b824100ba151412d8edd0102103c3088ee708d619843b9863d00ea031c1f48e990252007212dc07704b60214120805d0a8a348475f8081025e11ac22f8e570ee6060c37c42418482100413ec27d1de23b3c20a84cd1dcd09f613e82418482151403b8081214e042c0eb431187361a5a183c33913060cda17ec13f273e0a62179d15901290b1e1638ea285b31e642bc42cf85b20b3416742ed8d321b5c47f42d985b20b3489342e5828e1b3477a42d9859a1b5c8cf42cf8dd21b3c89542cd8d921b8c36d912885734adc15c42c79d3e104c75242c397462ef45758bcb0aee2f12157c6d7053f3b64765840b1dd90a56180870e85131f04632427f80b23a9213ec311242504fe13e813f0f3d09f685383dd0e060f7c2ed93910531092e06380c10a11091603b822c846b11e42b78094845b08d416682351d8a1024769407580ea1994122822d0c7a18e404380771d32092c1d789411d7e1f8c2be424b8cca09dc1258b5b008e1752125c10b0a8a04ca03ac2450c7201dc03a8edc848b18e4120422d8c7209041168639230645bc2058ee722be153c4768665021604cc02d8196848301dc778422d8c72103c03b8edc843f23f412c421584b2047424f8cd0842704743dd82ce841730f43e48c18840b031c04a41ff895604720fec4a30b7d07ee02e91c683f307e403e811d0956313a0fcc1f904b2127454841f9896a127c63141f5842e1a040678e291c3206c470d41db80ba02520e2c60f00e61e42018c031048906862628244817f02fc122404d809a09120cdc7c3048906562f0824482ef1b44122416b8d5e09120b4c84b0489059632e824482c7240c122414b8ace091206ac0d50489050e16382448263125c122411f87120912085c7ed04890416709824481f34274122404b8096091207acb6f048903ce693824481db45a412240e5a51e0912071d2a3048903768f08244818f16cc12240c18b12091205cc5b5048902c60b28244813f132412240958b960912043c5c9048902162e3824480cf163c12240618b1a091202ec58b0489016675184191d3901163268213028e1b1c16a4025a66e4cc411d40118c760db2007c2450b1618dc2d0400986e60abc2084003848a163c0b181cd06f2059c0018011001e09bc0048d27127200941cd893d033e0a1c37f835d0aea4e0407690851a1e33e42ae4025865e048c05a400982ce002400181cd004a0e6c0cf839505650096012800f06f2000c0e692d70bce3f5c907813b00b100960b3800906b20d540434009848a163c1bc800f04de0044001816700120cbc1bc81cd0126067c09d838f000a07341cd8379127a08144bf86c10c2e18540e24009848a058c008800f1f32163c1bc826f0006059c0e6802504fa0e6c49e819f00120bb49088939012a0884022816b040901161228389008a00a404280f90161011630686150f2500261ac8005071e0bf4039800906f2185c05a8204804b09140b18011001e3e641bc81670d96000c0e693310bb2191c96b82ed1b7a370428b8d70801f003c0b38003033a09f419781a100ba019c035801900221b2c1bc80b50bb202543af92190f36483a007c24502ce000c0ce832f00ba019c0074011848a000c0b383790b1e004469385d5268600940ce8067065e02d2012c245127223bc2708168802309140018011001a01ac03382790989004612280110006059c1bc81cd02c624e404a8221043e027c02280ff12c200941a44045848a058c1bc81670006004449c8095043e16cc030809f039a03e402282050172483c2e985750f3605a4299852f052e0b940cd879281730734102806106b2261c1448093033e1c1c058c2970f21027e1228061010e261c1448105033e21fc07f80450e0e0aca04ac379039a0d8c07c88d6810f07342e982b280c3073432392d705da1d4437b40118006059c1bc80110032138407a80e3010e4b5c04a875100c1025612285b30a65021e12285b30c8e192429c4061a5ae1bdc0794009a662026a001c00300120d3200bc0830af1000e122809f00fe16cc03080170012000c0b383790b1e172c05888e1048a000c0b1837902ce002400b806100fe027c2c785b30b9602c495481cd04fa343c043813b23e24a4c4d480950691021e122801702ce000c05c8061001201fc1bc858f0b66172c3698243013e02c408084991a4e021c06e86430ff902e6122800302c60de40b38009002e018403f809f0b1e16cc2e580b125521b4c0e6823b046e0d5405c802b11fd02e61bc813b04f2472417384748163144c151813b01620a8c36981cd041209f40b586b7040a07d42a48a2d1d12041c05683f3271617a2058c245054616cc3968fd7039a02c40fe8205044a1bf41ae8a2d03361312058c16b0545027e122800902ce058c029409580fe01840018379039a1d343a4921912fe0d740b5853680ff09140b1800302ce018400b80090d9601fc08581090be21efc581407f824609f472f40618006059c197405983fa)) (q (ReplayFast.packedGroup 6 0x474c1f140218042195495b805d006211ac0248a2b010241647f8877306a21da40d883811d09020695b8655145628b4236846b08be017406390a10a6e0ebc03a93d30696239c2ed834f033615e41f18591145a0cbc51689ad06e607349e985d101620cb4038c2490d01012601880f50e1e11b459d40318042017401880490c3e34f417940498caa00c495b805d00e201241028ff080e3081482c4049842e01745158143016d00c632a92b726d6085c9798a2b083634640248031100e416412a8081117900c632a841b1a3200c2024c52b1fe1008632a92b70206008423584650c2e01c4024870f03223dbc42c897f0336191415f8ff10f4a02040da4071a56e19549ff868906e239f2010c655256e008403881b509424adc32a8a2900ba01247b78f7111d60edc15f90591fe202de040877280e3034432a83c301aa4adc5148f6900e203d402481911ee223ac10380b702ca0edc2b688071fe24e840af82cd043d01c60688f6908be19541e180d5256e040c9ff8201042207740ba857f0476031c0c183e30abe02c403882cf04b105d69ff814504b2173c52c40d1a56e195408185db0c3e186c16093ff095a08ec068817504a2322c058878d049103469ff821701a2129a010c0210bba4be2010d1f7001a006491c80c7256e195408183e30042060a1c4c6170e210dee054836f04b109462d1825086e30afc20d81b4857f2f3c15f911c86df085c9ff86890dd639f21b6d3010879004e1b68c75002606f4752436d9cee3adc0dd8e9a826b154c09a422d886a08b2175c2eb0dda1ba481b421382ce084a18ac3151c7d068613c81a083bf0c640ef42bf857e3a8a1b5c5e723cd0d561aa86d50dce44a21aad1150d9e44621a8ca2b1cd2146477b42d79ea23dd425c8f48856f12aca39427d89c607ea074c0e90f76087a104c5df184d07a6058812282e73bb42278eba82b702142bc413f893229ac3d78a9080b301dc02c84cd00c6078c3d8827c80c710f409f829880b301dc02e8059012a031c36580630a8a056c32686cf05320964403871682b7016402e8095017201dc063806300de4a24a2086cb0a8a1aac7518ee908a20972037c6cb0da6051c2a28e671dfe1c5a031c05d012a15bc0a5827504ee5104050800303860acc0b493bb02ae0ada02cc05d00ee0164031815b0d921ec4005806f08c211ac0f1836b0135056e355827728820acc420835103c63ba42a284e70d96259c67287bf02e5018e02c807700c611ac00586c904b2056c0f4406380c61b5c36483330015018e12c806302b7078c1a840639d4a082404d405980ee1934367806304b20d540f4815b00b208262d1802b01520e6c15c41e988da117c0f78ea3058e151495b86cb018e07a49ff81831edd07be2d182d70151018e312864d00ee0d54005866b00ba112c355827504ee08240ec9441108217ec15988d311ba1ec435c806f03de11b422f836b06da018c365436d84ee0ecc3a8861b0c3e25049e98373065d0dae95b9059075a148c14d857883df193403b815b20b2191483b83b30ea2259c9048bd303de0cbc151435584b21aac235835506b30ccc2d1802b01520e6ca2182b9033e4c4c04d43558d5609dca2088410d360acc1a881e30766416404d43518f6201ba1a3c34700050d2695b87390bb60b0403a827507360cba19ec5e70ed61cb2199c27f1e52035a193c1ab161d0c7e9198204861f2c044848b3885f30d8409042d180ce059c155c1250129091e3df83871516295c3a2830f10d6091c9dd8ac48407019c102403f8406033c7d0803f1eb90a8635881b11e623cbc28b8f0e835b233c21181ad02e10a4e16882ab0542221202ac60124d6206c203403f80aa145c244803f1f59039630d80e5156a4dac69e847d1045091e3df824715010206040841b0a3239a212ac21704aa1a0212dced91dca103c7764255819e0e9a10ace2b1dce033c72241f98eb218fc3aa86fb05f105f610d81ff04aa059c0fc825b198e1f1410a946b254a0a1422a8cc102fa2caa12dc21b09320184102425582ce1f240fc41ff8f4607fc03e42418ea2050a10dc21b0f4609040b3868503f1090610d87a3096a2af43e9816703f1086e08e807d09561eec6544203a2fe45b428b903683c31eec6334107861630cc0838b36828f0e440848052825b3acc4ef8ede8257399c73084191cd10086221844500520fec0104129818e080a08bc98f03c1044e03b842f0cb225fc08240878212044a03ac2770efe09d201dc07700ea00ec193400b810e002c76b8ee3081e3baa005c087025a0614308812902561e240058fff022d04ae0438665030904a675c8eeb010e06140968d1b025e394404282550aad021e06a83c3028e3384063863b1e8a03541e18129010e04ac039c665099a01cc23f412b9e8a39ac775813b02563942094c0670129045e3d88ef880e7031c396844303ce01cc01440d581aa3b2477986110c76045c9c883e0822f01743088d1b19c2484c063800d07c6066c22f809481ab3b24775841b1dc6346c094800b075a05d43229059022e482400680d482eb017422f821a82533bac20d8ee30c9a04a402e92b702ea031c1f4829282eb1dcc7f885191cd504a63268fcf256e0a4a08bc117215103b61ff83fd0bb61e3a03ac7370ef6319a037cef10a8a01d40768129048245dc207817500de4622120c4130832) (q (ReplayFast.packedGroup 6 0x35540a289f0807b032c1aa403782ce0942013c16f0082017411a80270002003c90e80a104e200dc0b3813b261609442794037a43a000400281d704e2059c01b402782de0104013400f818e0112000c04100ba0814142800080130bfc7d887db01bd00060078077008200040b78167001200440b44009a53a0412000c00f06c2048400080770082001421989af268600241368d55003e075a004c005001e00041b08121008201dc21989af26860f4c365801f268e34f400440018082003c1d7830506c201dc121800500ba058c102814b0ade15c405c86cb0242027443d9343118e00f40ec81cd0e12000c1b981c301420a3452e859b01de0b5c15493d3022600041bf822712fe0a84311803f048e049201fc76102c602e42ce805d040a112c01f8049041220043b2848315f606c439d4049856e014a01fc055007d00f6850800e807308ec1cd828e801f0194024803d000a003c020934300da231c11d805b00e21b2c01c806b02e101c602e8204807308ec365803900d70c44a36403980721712032c049007a00140078041072e019403b934300da231c1e984c300b6064434b8535000206ec2e28947117901961cb8049007a00149a1806d118e016c34b853502e2075a024c077000a0104219800f808205bc0074041813e01da007c041001e012411d85ff0c7a0e6c21b4049890205a42b7804582c601da020c0770c1a275c0b1403784a205c2019c05d0056096413382aa80633a8c74f85171cb900a674f85151d59009611d839b04720d5c0e991c10ca1007e25e801f037a06dc82980e1209d007e00f8151035e43a428b90e0803f42ac84a8517200100660f7800d8ab20962002c005004a0f4c00c8031001a027c00f80170caa00a404f80330caa00da014c09f02c6031c0ca9337145a07d412c83af06dd007e00280250caa0064018800d0c9228b40148005004a00640188655001a192404f801f00821a7401b4041813e010200fc0050032027c00f8008808300dc1bc93d2803f009432a8005003200c40068649145a0a6c1fc83d50c8a0f4402e8369050a0de4079801f058a0a5c3c68338803f007c0e780990ff20b4c1548225019100c631d842101ba038c221897125cd009600280190022037200cc005013e009400680a102ce00c421e846707a605fc13b801300ba00dc0ca933100d61924784885f213e0064a5e88fb250a025a01bc27706f64ffa018c09f084600dc28e4029875e1282012c167000a108431d80a1001a027c02e8031005246ac348866d04ee0094019c19502c5009631d8401013e01740b18205017212dc01280e9095900c6210809f004f18340824021815a068a00cc0c7199a0fdc1c7845c802f0174014897f0579003600b8005003200346aa88eb0385005e0028019013e005c1fc847b0879005e002809f002e0064014861901c6150c1b6401780ba005a00cc09f00ba18ec21086130052005e22191ab26aa05a2008c56f02c5003607e8005013e10f401983d307aa28a469e933d001345640b1400582ce00840088019000a002495b8a33145219dc13b4009a56e28cc514805d04ee07cc0f8847f0886187482c8794800b0064519801100424adc002804500120034001818f0ac60632006c05d0652043415681c304ee09fc5e7802b04b2139c09b400987fa15fc2ed82771e92070a002c01914660044010800507fe0ff400685db008a064c0c8857f03e607c400482b2800b031c00c8005066e0ce400b852503f6055c4c8401780320ce414e8337146600140088021256e01740228049073601042bd890b26b6005a00cc01100324adc03b8a2d145600c41d78027072e02c403882c100ca03140e9920680e34adc226823b046e474c2344027a56e01dc05880c900e1005e95b801700e64bc40e38303004e0b02039c1e701061a5a00bc0c700d2149400b88048063008400880190062031c95b805d145a10f437b8045010201cc034852503f615e423182c50671020621e86f7256e0174322857b25e2110c23080290c424b7c17182dd06724d6c34b407380920cc406392b500ba0acc35d94410b8208c41bb86a504ee0d62024c39b060d011613a825104fd00c695b937320b23fc401880450d9500c640380b126e64adc3408ff1145604ac1248553030e0c3a00cc01100424adc02e803107fe4dcc82c86b31fe2006402287a50ee604cc3cc846109c6056a022c12b14560d4428c82f08063004401092b70062190403b8045145a28ac1d7805905a9011603b80310c82179402480110042059c95b827f0d120114a2080a904b21b5c37490b6808b4adc1d4827f04a2011441382b9039a11bc4cd404584fe1a840548259008a0b92018c0490022008495b805d26c24824160838f005228b4034868108864bc4039827f0062032c33a823701a6071c1cb80b300561b4a039c38f0052110c0cd90a1075e510442082750f1a089c14987388093004401092b70bb64d841608a2d0d02474c01890a1075e25fca208bd30c422cfc1a44031847609fc12880b10e8e03a2008c021256e017467084010c763d1416086610c1a184c01880732006199411f8049068212b40088c8b003a094405880e88093183c4a080a1214100c60108f290209008646280210c8248e48fb8389001a012401880c707b206a426c838f08e50126053845f23ee003491c819b0063) (ReplayFast.packedGroup 6 0xc13a400d82ce003414280210d96004401f843d0ad6011c09d8055028e399202ad28912ae1e1c91a82151dbe1464732403f84b21f241684011801a0a14002802105320c14008823f273200fc12c86d50dce3bd201fc00d050a0014010817d076a0c149c78011087a08fc56d80f712ae48d4944878728821b2c13b81ac802305f4365814700210086142831e801b00341208285001a0cac365800506520c14346803f028e014c008821b1eb203a4010800304ee0baa010c02104b1012e054800304a100fe1b092a500f608fc4ab851d15b603da006c1671226052c002830504061e940068167002200fc9dd832e807f01242a0821b206900460a581630ade02e443d8053009215040a7400d8f4a0a140434005809600fc32b807702ce00fc025809b099a11ac11f800d003a00fc025809b08be003400887870a8a00140cd879d12cd00762738048801b059c00e803f009601dc04d8055099a11ac236818500c600341ba8157167609dc0e684b0801b00fc025807701361334235846d00aa000c006401d807e012c03b805502ce026c14284cd08da015c00e855f043a09dc1bc84b080af026c2358207013611ac02b800c80ab01540278055007e012c03280c880ab00fc025807701361334235846d030a018c1d7805480cb02c402a4063858e2f0c11e405788d613d202ac27504a20b1a028c73909c60b6201fc05100aa0ff401f84cc80ab014402a803f07f90156025806326e6014603b80c700960cf40008050809305b43e4804880a31334031404b9062012c00084cc809701dc3c5878900a20014670804b00b2166419581e880a3052c06389a50285012e8018ce104b501263dd8c6e808b4bcc46480f2807f179c000403d8a5a4bea01ac36b000100ce18a8c3d0646305a018c82d25a100a63b080290fae0a22014c7c518c5007e25d81fd19a1004608587a50122030414c809b010a007c008845f09990096423823e803f1e341a64011a4c2186c2bc85010a41002e03b809a800f06ac5a087c5064d0016365804b0f490006002800102ce002c04f8353045a0a6430883d50032001c4e7865f287e004400f89ab007a040c19b8033005235546458ea9006200940648253095a153408b4031866e02e41ce83070626044408d827c80530cdc02e944300520e741dd8159060d00a6064876c800f0004002800b013e0a640b38019045a184432c805d000e005c14c822d0c2209dc0548d550682322c985820500521b2a003c00b013e059c02e8007040a1b2a003c00502ce000400c8007210a00c413b80a900523a8a018c00b013e000400282990cb208b43088016800f00140b3800b0002027c14c801912e20d4c01f88410196088c00387170062150401a403f84ee02a401840178142005a01cc277015205c2019c2512886097200cc16700160b240928162802b04ec47f400d813609dc00c82c68017059c0008005002a002c04d846b08da00cc07a800d04ea09dc3a98002801b00cc00a8001000a002c04d845f08da11ac0b382c703de05dc0064033802a0004002800b0136117c236846b02ce017400e83db16760b1c0f7893504b208042ac400b802a0a140b38001000a017433281e32006002c0948133003a00e431e803304a205c406b812302ba11b422f8933126a0aec1a04033847600940528eff02e200ac12c8267150629243518a90803b09d413b93db0005002e801816700020014005827504ee073400180a106e6055c25880328017400c00081e3002a0a140b3800500161b2c01c863d003a05c4128823b004a157c0158b5b055e096201cd0030cc21844019400ba00600040f18015050a059c00280c70a6a007433093130c22002c3be829f01ae1b341f68258803b400c00e803380b20a7a00ec63d0bb6400c07a8b5b0682322c2af92a9003a00e41284015850a059c0008005045a0a640198b5b008e070c13b8014806700040028299045a1844330863d050a059c094801504ea09dc9ed807e802b00040028299045a1844330863d2006078c0b3801500660094128403d86724f1c1a04037813e01c2013c2530f8a07aa00fc011066e0ce404f805d04ea0e6c140935b0ae20252008c0110002001404f801f004e273c347855d006e09d413b803d14ba344c2428d1c807b345452e4037806e00f40f6808f1d420e0c287403d890a1b6474f40379d5206e40df81b31d023bd41c18e94804f0c841928c64803f0004002809f1d663ac44e78ebb004e121474d86d918c6099412c4011813e0004002844b0a4e004413a8277006e08a41118eb11d66007c71b8e89090e18d418483ef291a21d40f881f71122221c20e40378a4e00040028eb10022149c000802784ea027c2258eb31d761214316801f07de21d444886d50839007e02b80511d12088471b40118a4e004412e802b04b2099c54d825928821f3419d401180023a6a007d0f7049a440a000c28500020104013800f02ce09d4128803c801f003c03b80050082009c21983d1135e00041b093492686096410f8121006e032c008803f008a510412787a5178a2ef40e48541091100464d7843304ea09c41d7801128821e5c3d280e5003d00de00783610242000410f802700ee001402089af26864d242198037008a09d413883af28821e9407d801f052a1d62022cf891ea63e144f881070a2e1c3c18086ca807f)))) (q (q (ReplayFast.packedGroup 6 0x13549d888370fde069a016ca5d0005006616481670d76002400c8163003622f40b38a91074200142a286d328d629e418d9132803300bc004802d02ce1b7c02e80190af2118411f401989be0062016c00903b5009e29e8180804300240b1401780c24c3a00ac061054d004e37a80e6801f0e2c1dc400d894a51ca004c167001e005c00a800d018e1b2c05c800902461d64009810f041604241928f548027003400b8013015a1aea009c02900590026004802d0012005c00686bb015a00a2004c013002e0e4c0068021102e24143db8027002e0e4c0098021102e24143db86ab001e0e6c00480750475002600480170726004c0108817120a1edc355800d001e005406380b90ae20bdc6178f9b0d1e161c17c827705d9002606386cb002e003400981090566003c00a8f610012191c99292888043005c1c980c727d61b2a004c0c70011004e00780170726005400680c70d9602e42ce873d0e7e004c0ca82ff04c21cac14382fb0736058412981791f1a09cc35d82b3288205f49db4013802e0e4c006859d0026040401981530042205435591d50fd61aec01a935f280a015201ac0c70d961cfc39e800f002e00343e482890956070424a8c59013e16e2019c0c70d961cfc016c017001a02e435d80ad04ae1f249af40218f62003c06386cb1f4614547d74013818e1b2c39f873d001e005400680b9002600b4065825302f2008428d8fa2805b29ec2ae40218172032c12981791ebd004e39e8015018e1764365400f802a003406386cb0172032491a855f1dfe004c016822f26620884119822b0ef200842c08a7b06c6157412e800e805b004c00a80c701723bfc17f80218026031c05c8eff014a005c00a800d0d960a0c40b890500420c2c08c80332055008600b8393001a031c3e4818b05121ab43db4013818e003400a875901723bfc06480130736193c01082390432000c13b4013802a031c0068759017203241e0855f033e06741109343287e181c0094021817203240638759073608cc0fc4017801a02e40034015802a0084042802d002e0912016c0c701da1aca010c00d056600342b88fd3005a4a2430a837d010a003406386cb017200d419c820d0e3a1a3403d934305f200fc2cf823b0a3a09440104035a51202140168015001a031c36580b90ade010c56d809d01ee0ac4975929301fe48d40d686ba805b003411f82b2802f005c944823f06fa011200bc00d018e00ec3654015801a0acc00688b30671003606380b90aca15b400a8195002e00b401a8005007200340918eff00d21cac130936f1f320b842f791eb00ea1c3c20f817d056900360168035010a003201cc005084e00f40064035805a0054063803526e6083c213830c806b00b400b8015080a1e5c1518505010a10f2016c017002a031c2b785650ada18ec2008ce10842479c212850700d21e2c05a84f724b205f200bc015018e005c01680350c7610043c5842123ce01a401c4035802a00b400b80c7010a00d432286f3000219ba01ac085006a015c01ec0c701720be201ac017018e02e40428015087a00f40ae8069006a315201ec08500ad00b6063801b800a0d9a00bc015018e005c670805e802f005401680b92512031c3658085002e18ec21091e700d200f409d8049028e006a01ec0c70d9615bc2b2847902fa01242a08ede807302142b78565016a13dc23c817c802f005404280b90f2e1e3401e8016805b021406393730802083c46d4015810a031c026801527060a6403b804d002a1bcc01680c7270600044e04015818e1b2c00a804d005a02e40cb817d00ae1e2c01c822d0546011c361813d0cb202cc02481470a82399a01cc015018e1b2c02b802d032e05f42b7854f00ee05a432c8141014202cc01c86d280af00343ca404da512005406386cb0ada01343c8819702fa1a0c000404d8e7a00b406386cb0172012408a8052805b005406386cb017215b404292a5005a1514026816502761b4c0a390351cce3c4c2f980cf1eb5013606386cb002a021401692a5009a4e0c0cb86d303fa12ec18b8c62809b021432b802d8172031c3658015010a4a942b7856d10f605f40cb8147206a00b49c187870866408c282812f1f7d00b607c8017085e1e2427b4017801a1e5a00ac0c701720be40268063018e02e4091815d00ca015c4cb829907a61964035878b002a070c00b87192525005606380b91dfe05740168277002a09640928267068230bc47f401581520054467406b8ada0b2c0004057813e015c62a878d05d21e5a032c04d00c6021421a4063818e02e40ae85a500c60214116406396b61b0c02f404d8172031c091815d112e018c2d2804d00ca0214002822d05320bf41ec85052852005a032c0850172031c09180630b4a05740268897254a08b414c82fd07b2141406380b90b4a00140918791027a01bc31c82ef05ea1bfc139404d800a031c3658545254a15b49dd804d0386021414c92770da63b7c7278eb51cf612ec14840638172031c17c80b9018e048c44b92a50ada4eec2b2835302fa018c285808508760624096406386a605f42b693bb018e02e477f812302ba30bc031808502d64f1c4df406386a605f444b92a5018e1b2c05c857105c20ba416d8085027a10ec2dc835d12e20754074405f800a1e5a02bc42b214d0156000811c807f019c02f826e80434e0c0b84011a142) (ReplayFast.packedGroup 6 0x6142800b000a51ac033800102ce00342899289254a08fc38f871500120b7c0018541019607ac06481991f5d002e000800b0f920472005c7c9001500263cc80790eba00f400480130145002e002946b001a144c22a828525124a9411f87010cf20c640058003008602ac0ef803f09060e1c00c400b800a51ac22a831906be059c00685130196032410f82c30122156c24185411f5d00160028167003a00040be828500a601340158082800b059c00e800104260a14029800500fe3202002c167003a00342d3828500a601340008213088205f404488150fd6124c0f588111102206409c851311b2019426a84d700924eec00187bb015500061428001002200840068017074200342898021003600440058167009214f4000800522660e8c885805d0396009c0288ddf0b5600cc24c8083009a20547cf87eb019248d4110822509220cd421f84e30079000600080110016059c024800d0a26008400d8015074214f402c917280170034289802100360174019801f00be002c392845f114e141427d8062803f0034010854502ce007c31b807700b23bb200fc021000a0714330401d802a005e3e48684802b319c3dd8c6280230084002805d00664cfc008872110d202fc02f879108c218e4038401180ba00cc020800d0a26008400d805d00660094a208167012e09dc06b400d803e00440108005001a4cfca2081670d964a94054946b0f320a1411f837d091e1a4423782e701660ecc02a80f704f21e542af863b013a09dc1994011802a008c00f800d015213340b3946b25120044218878b009609dc1908e9a8023008c01780110f92005a00cc60506b5004600f800d00c21e640b386cb003a0064978879501521334213823f002a01e42fa867128d6022c1be8010805f007c00680610f32059c365801d00324bc43ca80a9099a109c1f3823f002a01e42fa867125121c04011946b01160df41428499254a00bc01c8011812600442504039870e00e4241808d01e21c8c13d87c9111d00e6041804d0b5e20548d887eb10ba12441ad8441006a0472017c7c908a900660068799003e059c3658061003a021400c801501521334952946b0762026c09380f6802f007c0068285254a51ac22a888f1656330407880c2802b007c00680a9099a059c36592a528d61e6403080150d26047c18e801712e202041d983f50075008e00f800d02ce008c08e802f16ce059c63180a9093251ac1428003161e2e8c0f580ea805f008c08e801f02ce00349528c6b0b06318c05484990f32018401f8285047e00745878679007a13544444023801a008c00f800d015213340b386cb254a51ac0178be518ba00e400a8693023e0c7400b897107ea1d344e88535060a04041428b0901e20e4c2d888008073059c0178b61003e059c627803f001a51ac0368be4805f007c00680a9099a059c36592a528d600bc26f84e100720054349811f12e20fd43a6803b8a6a0ec400c80f70136016c49c4039805e135400f800d015212640b392a528d60a142d6803916be2c1c026839300e900e62d6807f08822bc42418ad90b0600ec01f836511060d1419f834303c900be006879900c200f400ec01f001a4a94a35823f115213e494d400d803e059c365800d003a01a4142816700a601342d78045007201ac3fe814d005d01160b3805300fe084a00ec7c9001b059c00e8685008a00841428053070a011c006404582ce00743428045050a013a022c04d0089013e00e816700a605f4141802b902a200c0238056803b059c631801d02fa084c0158ba30f5e0116142805280570074109817d003e059c6408c63050a014c026807310222054440880300ca2d9c1a3802b00ad00760b38c6300420074142816703fa16b4029804d0726025c053401d803a007c0b38c63004207f4142805307260d1c037401d803e008400281670d96318c0658ba303d6011400e80c902aa013c0b9401d9c863ebc125801c80df00ac056406982ce078200fc167003d00068ea8000803f0acc0b386cb050a007a01bc07b26bd007e3cc806919a231fc5a085af009a0e140379441006e023c00f80a680df31fc6688083102a1fac401804d0b5e0474037817b187a094c04ac02d011e02545c64069816205f4003807b0726013403488151006021a058d441006e007c0478007072602b403dc7c905110156a35807b034a03dc93281a080a31f243df8c3e808700d402a80aa80334a94021400d801a0062025c04b003100260048050815f0adc00c40ada8e6006200fc01f003102a60048130814f4edc00c40a5892a0062050c0bb0031027606680188133095c00c409781520062015c02b0031025606c801881230a2c00c408f854a0062046c1d1003102268bc8018810f0efc00c4085801252f2041d45900310206004894280ff070400c407da79a006203ac6c5003101ce2b0801880e300241d5406fa80a0062036c089003101ae40e801880d34fcc00c4065a7da0062031c0092419015e06d801880ab097c00c404d815a0062023c265003101160578018807f023400c403d801215e201dc263003100e61348018806b09ac00c403380120252017c0090e5a000200cc2c902ce00641428a488033002416481670d761b4ca358a7902621e64030801900fa096409c85b1254a4a2411f8a930e2a19e4548813f0006296c03c875d0af2)) (q (ReplayFast.packedGroup 3 0x1342d782b30726002c006802103fa0974053400d96ce00140398815100607fc03e811c80171e640029441005a07fc08e81eb08820282004c7c50001001600081670051000e3b08001850a00040b3803702ce000400380090882059c002800d0b4e019c01980030932020c40a88030fd6124c0438167000205ec61e82b304a61e6404a400982ce001400685a700ce00cc00184990002002408e8b41013e0e142a280a7074600c2004c16700ce00cc0018001006a001c1c380ae800b0004026800680071264000800d18ca31fc04c8b1125a2205443e87eb0006316404f85450742029436780bc80070004632807f18fd) (q (ReplayFast.packedGroup 1 0x16bc09c81490012002c447871b285e204440988191102202409a82b3047e00843d0867903fe047422a8441116631ac2c1800f09d24ec2005c003000a) (ReplayFast.packedGroup 0 0xb3800300020a14003400182ce00143e08000800b000c0008325000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33212 : (runProg 6 (evenMask 217) (s33212,get4 s33212 0) p33212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h72 h76 h78 h80 h84 h103 h108 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33212 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3394,Z7314,(R u1 Z4 1)⟩,⟨Z1144,(R Z4623 u103 103),Z1144,Z1144⟩,⟨(R Z1814 u103 103),(R Z5639 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2526 49),Z6656,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,Z7520,(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R Z4836 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,(R Z5748 u120 120),Z1976,Z1976⟩,⟨Z2749,(R Z6802 u4 4),Z2749,Z2749⟩⟩,⟨⟨Z512,Z3881,Z7639,Z512⟩,⟨Z1411,Z5255,Z1411,Z1411⟩,⟨Z2179,(R Z5960 u4 4),Z2179,Z2179⟩,⟨Z2946,Z6885,Z2946,Z2946⟩⟩,⟨⟨(R u20 Z896 20),Z4378,(R Z7799 u108 108),(R u20 Z896 20)⟩,⟨(R u29 Z1554 29),Z5491,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),Z6288,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3071 64),Z7107,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,Z7344,(R u65 Z29 65)⟩,⟨Z1180,Z4681,Z1180,Z1180⟩,⟨Z1847,Z5670,Z1847,Z1847⟩,⟨Z2574,(R Z6721 u4 4),Z2574,Z2574⟩⟩,⟨⟨(R u78 Z293 78),Z3724,Z7540,(R u78 Z293 78)⟩,⟨Z1337,(R Z4863 u72 72),Z1337,Z1337⟩,⟨Z2035,Z5786,Z2035,Z2035⟩,⟨(R Z2782 u120 120),(R Z6821 u4 4),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4013 u72 72),(R Z7669 u108 108),(R Z560 u76 76)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5282,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2215,(R Z6024 u4 4),Z2215,Z2215⟩,⟨Z2984,Z6951,Z2984,Z2984⟩⟩,⟨⟨Z981,(R Z4454 u120 120),Z7835,Z981⟩,⟨Z1606,Z5537,Z1606,Z1606⟩,⟨(R u45 Z2384 45),Z6436,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3169 64),Z7139,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7384,(R u65 Z67 65)⟩,⟨Z1200,(R Z4712 u120 120),Z1200,Z1200⟩,⟨(R u45 Z1873 45),Z5705,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),(R Z6742 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z3764,Z7569,Z343⟩,⟨Z1359,(R Z4884 u72 72),Z1359,Z1359⟩,⟨Z2052,(R (R Z5819 u103 103) u120 120),Z2052,Z2052⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6839 u4 4),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4038 u72 72),Z7709,(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1477 29),(R Z5307 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2246 12),Z6124,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u63 Z3006 63),Z7014,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),Z4519,(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u64 Z2449 64),(R Z6508 u108 108),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z7181 u108 108),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3616,Z7502,(R u65 Z125 65)⟩,⟨Z1216,(R Z4806 u72 72),Z1216,Z1216⟩,⟨Z1953,(R Z5727 u103 103),Z1953,Z1953⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6769 u4 4),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,Z7599,(R u1 Z408 1)⟩,⟨Z1392,Z5224,Z1392,Z1392⟩,⟨(R u109 Z2122 109),Z5845,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2854 64),(R Z6857 u4 4),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4239 u120 120),(R Z7749 u108 108),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1502 29),(R Z5456 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2310 45),Z6204,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,Z7066,Z3052,Z3052⟩⟩,⟨⟨Z1117,(R Z4560 u103 103),Z1117,Z1117⟩,⟨Z1761,Z5595,Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z6580,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,Z7227,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,Z7318,(R u1 Z12 1)⟩,⟨Z1148,(R (R Z4636 u103 103) u120 120),Z1148,Z1148⟩,⟨Z1819,(R Z5647 u120 120),Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z6676,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z250,Z3684,Z7525,Z250⟩,⟨(R u93 Z1293 93),(R (R Z4845 u72 72) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1987,(R Z5757 u120 120),Z1987,Z1987⟩,⟨Z2756,(R Z6807 u4 4),Z2756,Z2756⟩⟩,⟨⟨(R u12 Z519 12),(R Z3983 u72 72),Z7647,(R u12 Z519 12)⟩,⟨(R u20 Z1415 20),(R Z5260 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2184 u108 108),(R Z5980 u4 4),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2962,Z6903,Z2962,Z2962⟩⟩,⟨⟨Z928,Z4402,Z7806,Z928⟩,⟨(R u29 Z1564 29),Z5500,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6368,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3087,(R Z7111 u108 108),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,Z7349,(R u65 Z34 65)⟩,⟨Z1184,(R Z4694 u120 120),Z1184,Z1184⟩,⟨Z1854,(R (R Z5683 u103 103) u120 120),Z1854,Z1854⟩,⟨(R u49 Z2578 49),(R Z6725 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z306,Z3735,Z7544,Z306⟩,⟨Z1345,(R Z4869 u72 72),Z1345,Z1345⟩,⟨Z2039,(R Z5794 u103 103),Z2039,Z2039⟩,⟨(R Z2786 u120 120),(R Z6825 u4 4),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4019 u72 72) u103 103),Z7674,(R u12 Z568 12)⟩,⟨Z1443,(R Z5287 u103 103),Z1443,Z1443⟩,⟨Z2232,Z6052,Z2232,Z2232⟩,⟨Z2988,Z6956,Z2988,Z2988⟩⟩,⟨⟨(R Z986 u84 84),Z4462,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u80 Z1640 80),(R Z5543 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6456,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R Z3206 u128 128),Z7148,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z7489,(R u65 Z71 65)⟩,⟨Z1204,(R Z4773 u72 72),Z1204,Z1204⟩,⟨(R Z1920 u103 103),(R Z5713 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),(R Z6752 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3773,Z7573,(R (R Z350 u72 72) u103 103)⟩,⟨Z1370,(R (R Z4890 u72 72) u120 120),Z1370,Z1370⟩,⟨Z2067,(R Z5825 u103 103),Z2067,Z2067⟩,⟨(R u64 Z2842 64),(R Z6843 u4 4),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z724,Z4194,(R Z7714 u108 108),Z724⟩,⟨(R u93 Z1484 93),Z5425,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2255 12),(R Z6144 u108 108),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3028,Z7039,Z3028,Z3028⟩⟩,⟨⟨(R u29 Z1044 29),Z4527,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1734,Z5570,Z1734,Z1734⟩,⟨(R u80 Z2476 80),Z6524,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7204,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,Z7506,(R u65 Z129 65)⟩,⟨(R u20 Z1220 20),(R Z4811 u72 72),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1960,Z5733,Z1960,Z1960⟩,⟨Z2681,(R Z6773 u4 4),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R Z7612 u108 108),(R u65 Z446 65)⟩,⟨Z1396,Z5230,Z1396,Z1396⟩,⟨Z2145,(R Z5853 u120 120),Z2145,Z2145⟩,⟨(R u64 Z2858 64),(R (R Z6863 u4 4) u108 108),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4246,Z7761,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),Z5461,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z6220,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3057 64),Z7085,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1122,(R Z4576 u120 120),Z1122,Z1122⟩,⟨Z1770,Z5603,Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z6596,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,Z7240,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7326,(R u65 Z21 65)⟩,⟨Z1167,Z4652,Z1167,Z1167⟩,⟨Z1824,Z5656,Z1824,Z1824⟩,⟨(R u113 Z2551 113),Z6696,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z3691,Z7531,Z270⟩,⟨Z1321,(R (R Z4851 u72 72) u103 103),Z1321,Z1321⟩,⟨Z1999,(R Z5770 u120 120),Z1999,Z1999⟩,⟨Z2768,(R Z6812 u4 4),Z2768,Z2768⟩⟩,⟨⟨Z550,(R Z3998 u72 72),Z7658,Z550⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5265,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R Z2188 u108 108),(R Z5992 u4 4),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2970,Z6921,Z2970,Z2970⟩⟩,⟨⟨(R Z932 u84 84),Z4410,(R Z7819 u108 108),(R Z932 u84 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5506,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2360 109),Z6404,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7120,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3530,Z7364,(R u1 Z42 1)⟩,⟨Z1192,Z4699,Z1192,Z1192⟩,⟨Z1863,(R Z5689 u120 120),Z1863,Z1863⟩,⟨(R u49 Z2589 49),(R Z6734 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z320,Z3741,(R Z7549 u108 108),Z320⟩,⟨Z1349,(R Z4873 u72 72),Z1349,Z1349⟩,⟨Z2044,Z5804,Z2044,Z2044⟩,⟨Z2797,(R Z6830 u4 4),Z2797,Z2797⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4027 u72 72),Z7694,(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R Z1461 u84 84),Z5293,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R Z2237 u108 108),Z6072,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2993,(R Z6964 u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u20 Z993 20),Z4494,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1654 u128 128),Z5554,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6472,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z7155 u108 108),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,Z7493,(R u1 Z101 1)⟩,⟨(R u20 Z1208 20),(R Z4779 u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1936,Z5718,Z1936,Z1936⟩,⟨(R u20 Z2644 20),(R Z6759 u4 4),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z363,Z3799,Z7579,Z363⟩,⟨Z1382,(R Z4896 u72 72),Z1382,Z1382⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5832 u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2846,(R Z6848 u4 4),Z2846,Z2846⟩⟩,⟨⟨(R Z748 u16 16),Z4210,Z7719,(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),Z5429,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2261 12),Z6164,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3035,Z7054,Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4539 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1749,Z5578,Z1749,Z1749⟩,⟨(R u49 Z2492 49),(R Z6544 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3278 64),(R Z7208 u108 108),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3642,Z7510,(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4821 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1967,Z5738,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6777 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3852,Z7625,(R u12 Z475 12)⟩,⟨Z1403,Z5236,Z1403,Z1403⟩,⟨Z2156,(R Z5858 u120 120),Z2156,Z2156⟩,⟨(R u49 Z2895 49),(R (R Z6867 u4 4) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4322,(R Z7776 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),Z5474,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),Z6252,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,Z7089,Z3061,Z3061⟩⟩,⟨⟨Z1133,Z4593,Z1133,Z1133⟩,⟨Z1789,Z5612,Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z6616,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3372,Z7285,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7335,(R u65 Z25 65)⟩,⟨Z1173,Z4666,Z1173,Z1173⟩,⟨Z1832,Z5660,Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R Z6717 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z3710,Z7535,Z283⟩,⟨Z1330,(R (R Z4855 u72 72) u120 120),Z1330,Z1330⟩,⟨Z2030,Z5780,Z2030,Z2030⟩,⟨Z2778,(R Z6816 u4 4),Z2778,Z2778⟩⟩,⟨⟨Z556,(R Z4006 u72 72),Z7663,Z556⟩,⟨(R u12 Z1425 12),(R Z5273 u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2199,(R Z6008 u4 4),Z2199,Z2199⟩,⟨Z2976,Z6947,Z2976,Z2976⟩⟩,⟨⟨(R u20 Z941 20),(R Z4438 u103 103),(R Z7824 u108 108),(R u20 Z941 20)⟩,⟨(R u93 Z1582 93),Z5526,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6420,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7125,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z7375,(R u65 Z63 65)⟩,⟨Z1196,Z4703,Z1196,Z1196⟩,⟨(R Z1868 u108 108),Z5699,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2603 113),(R Z6738 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z324,Z3760,Z7559,Z324⟩,⟨Z1355,(R (R (R Z4879 u72 72) u103 103) u120 120),Z1355,Z1355⟩,⟨Z2048,(R Z5811 u120 120),Z2048,Z2048⟩,⟨Z2810,(R Z6834 u4 4),Z2810,Z2810⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4032 u72 72),Z7702,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5300,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2241,Z6088,Z2241,Z2241⟩,⟨Z2997,(R Z6985 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u20 Z1000 20),Z4502,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6488,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7174,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7497,(R u65 Z115 65)⟩,⟨(R u20 Z1212 20),(R Z4799 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1943,Z5722,Z1943,Z1943⟩,⟨Z2662,(R Z6765 u4 4),Z2662,Z2662⟩⟩,⟨⟨(R Z377 u16 16),Z3814,Z7583,(R Z377 u16 16)⟩,⟨Z1388,Z5211,Z1388,Z1388⟩,⟨(R u109 Z2110 109),Z5840,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2850,(R Z6852 u4 4),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z757 80),Z4226,Z7725,(R u80 Z757 80)⟩,⟨(R u93 Z1495 93),Z5441,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),Z6188,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3048 u127 127),Z7060,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z1095,Z4547,Z1095,Z1095⟩,⟨Z1755,Z5584,Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z6560,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3284 64),Z7212,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3649,(R Z7515 u108 108),(R u1 Z195 1)⟩,⟨Z1254,(R Z4827 u72 72),Z1254,Z1254⟩,⟨Z1972,(R Z5743 u120 120),Z1972,Z1972⟩,⟨Z2734,(R Z6798 u4 4),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z503 78),Z3861,Z7635,(R u78 Z503 78)⟩,⟨Z1407,Z5247,Z1407,Z1407⟩,⟨Z2161,Z5866,Z2161,Z2161⟩,⟨(R u113 Z2933 113),(R Z6874 u4 4),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4358,Z7789,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5483 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6272,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3067,Z7093,Z3067,Z3067⟩⟩,⟨⟨Z1139,(R Z4607 u120 120),Z1139,Z1139⟩,⟨Z1801,Z5623,Z1801,Z1801⟩,⟨Z2522,(R Z6636 u108 108),Z2522,Z2522⟩,⟨Z3384,Z7310,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,Z7315,(R u1 Z5 1)⟩,⟨Z1145,(R Z4627 u103 103),Z1145,Z1145⟩,⟨Z1815,(R Z5643 u120 120),Z1815,Z1815⟩,⟨(R u49 Z2527 49),Z6660,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,Z7522,(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R Z4838 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1978,Z5750,Z1978,Z1978⟩,⟨Z2750,(R Z6803 u4 4),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z513 12),Z3884,Z7641,(R u12 Z513 12)⟩,⟨Z1412,Z5256,Z1412,Z1412⟩,⟨Z2180,(R Z5964 u4 4),Z2180,Z2180⟩,⟨Z2947,Z6887,Z2947,Z2947⟩⟩,⟨⟨Z908,Z4382,(R Z7801 u108 108),Z908⟩,⟨(R u29 Z1555 29),(R Z5495 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z6352,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3072,Z7108,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,Z7345,(R u65 Z30 65)⟩,⟨Z1181,Z4682,Z1181,Z1181⟩,⟨Z1848,Z5675,Z1848,Z1848⟩,⟨Z2575,(R Z6722 u4 4),Z2575,Z2575⟩⟩,⟨⟨(R Z296 u72 72),Z3726,Z7541,(R Z296 u72 72)⟩,⟨Z1341,(R (R Z4864 u72 72) u120 120),Z1341,Z1341⟩,⟨Z2036,(R Z5791 u103 103),Z2036,Z2036⟩,⟨(R Z2783 u120 120),(R (R Z6822 u4 4) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4014 u72 72),(R Z7670 u108 108),(R Z561 u76 76)⟩,⟨(R u12 Z1432 12),Z5283,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2229,Z6032,Z2229,Z2229⟩,⟨Z2985,(R Z6952 u108 108),Z2985,Z2985⟩⟩,⟨⟨(R Z983 u84 84),(R Z4455 u120 120),Z7840,(R Z983 u84 84)⟩,⟨(R u64 Z1624 64),(R Z5538 u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6440,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3176,Z7141,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,Z7386,(R u65 Z68 65)⟩,⟨Z1201,(R Z4714 u120 120),Z1201,Z1201⟩,⟨(R u109 Z1905 109),Z5708,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),(R Z6744 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3765,Z7570,(R Z347 u72 72)⟩,⟨Z1360,(R (R Z4885 u72 72) u120 120),Z1360,Z1360⟩,⟨Z2053,(R Z5820 u103 103),Z2053,Z2053⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6840 u4 4),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4039 u72 72),Z7710,(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1478 29),(R Z5308 u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u12 Z2249 12),Z6132,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3011 63),(R Z7016 u108 108),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R Z4522 u103 103),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨(R u64 Z2452 64),Z6512,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7182,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,Z7503,(R u65 Z126 65)⟩,⟨Z1217,(R Z4808 u72 72),Z1217,Z1217⟩,⟨Z1954,(R (R Z5728 u103 103) u120 120),Z1954,Z1954⟩,⟨(R Z2678 u84 84),(R Z6770 u4 4),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3824,Z7602,(R u65 Z434 65)⟩,⟨Z1393,Z5225,Z1393,Z1393⟩,⟨Z2133,(R Z5847 u120 120),Z2133,Z2133⟩,⟨(R u64 Z2855 64),(R Z6858 u4 4),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4240 u120 120),(R Z7751 u108 108),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1504 29),Z5458,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6208 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3054,Z7082,Z3054,Z3054⟩⟩,⟨⟨Z1118,Z4564,Z1118,Z1118⟩,⟨Z1762,Z5598,Z1762,Z1762⟩,⟨(R u113 Z2510 113),Z6584,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,Z7230,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,Z7320,(R u1 Z18 1)⟩,⟨Z1154,(R Z4639 u103 103),Z1154,Z1154⟩,⟨Z1820,(R Z5648 u120 120),Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z6680,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z259,Z3688,Z7526,Z259⟩,⟨Z1304,(R Z4847 u72 72),Z1304,Z1304⟩,⟨Z1990,(R Z5763 u103 103),Z1990,Z1990⟩,⟨Z2757,(R Z6809 u4 4),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z522 12),(R Z3990 u72 72),(R Z7653 u108 108),(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),Z5261,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2185 u108 108),(R Z5981 u4 4),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2965,Z6906,Z2965,Z2965⟩⟩,⟨⟨Z929,Z4404,Z7808,Z929⟩,⟨(R u29 Z1565 29),Z5501,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z6372,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3093,Z7112,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z35,Z3512,Z7351,Z35⟩,⟨Z1186,(R Z4696 u120 120),Z1186,Z1186⟩,⟨Z1856,(R Z5684 u103 103),Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z6729 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z308,Z3737,(R Z7546 u108 108),Z308⟩,⟨Z1346,(R Z4870 u72 72),Z1346,Z1346⟩,⟨Z2040,(R Z5798 u120 120),Z2040,Z2040⟩,⟨Z2787,(R Z6826 u4 4),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z569 12),(R Z4022 u72 72),Z7678,(R u12 Z569 12)⟩,⟨Z1446,(R (R Z5288 u103 103) u120 120),Z1446,Z1446⟩,⟨Z2233,Z6056,Z2233,Z2233⟩,⟨Z2989,Z6957,Z2989,Z2989⟩⟩,⟨⟨Z988,Z4470,Z988,Z988⟩,⟨(R u80 Z1644 80),Z5544,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2395 45),Z6460,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3207 u128 128),Z7150,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3570,Z7490,Z88⟩,⟨Z1205,(R Z4775 u72 72),Z1205,Z1205⟩,⟨Z1924,Z5714,Z1924,Z1924⟩,⟨Z2626,(R Z6753 u4 4),Z2626,Z2626⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3793,Z7575,(R (R Z351 u72 72) u103 103)⟩,⟨Z1376,(R Z4892 u72 72),Z1376,Z1376⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5828 u103 103) u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2843,(R Z6844 u4 4),Z2843,Z2843⟩⟩,⟨⟨(R Z745 u16 16),Z4198,(R Z7715 u108 108),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),Z5426,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2257 12),Z6148,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3029,Z7041,Z3029,Z3029⟩⟩,⟨⟨(R u29 Z1057 29),Z4534,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1735,(R Z5573 u120 120),Z1735,Z1735⟩,⟨(R (R Z2482 u108 108) u128 128),Z6528,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7205,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7507,(R u65 Z130 65)⟩,⟨Z1221,(R Z4815 u72 72),Z1221,Z1221⟩,⟨Z1962,(R Z5734 u120 120),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z6774 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,(R Z7615 u108 108),(R u65 Z447 65)⟩,⟨Z1400,(R Z5231 u120 120),Z1400,Z1400⟩,⟨Z2150,Z5854,Z2150,Z2150⟩,⟨Z2859,(R (R Z6864 u4 4) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4247,(R Z7769 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5462,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2316 109),Z6224,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3058 64),Z7086,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z1125,(R Z4590 u103 103),Z1125,Z1125⟩,⟨Z1786,(R Z5604 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2514 113),(R Z6604 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,Z7244,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,Z7330,(R u65 Z22 65)⟩,⟨Z1169,Z4654,Z1169,Z1169⟩,⟨Z1826,Z5657,Z1826,Z1826⟩,⟨(R u113 Z2552 113),(R Z6713 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3694,(R Z7532 u108 108),(R Z272 u14 14)⟩,⟨Z1322,(R Z4852 u72 72),Z1322,Z1322⟩,⟨Z2001,Z5771,Z2001,Z2001⟩,⟨Z2769,(R Z6813 u4 4),Z2769,Z2769⟩⟩,⟨⟨Z551,(R Z4000 u72 72),(R Z7660 u108 108),Z551⟩,⟨(R u20 Z1422 20),Z5266,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2189,(R Z5996 u4 4),Z2189,Z2189⟩,⟨Z2972,(R Z6925 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R Z933 u84 84),Z4414,(R Z7820 u108 108),(R Z933 u84 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5516,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2361 109),Z6408,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3102 u108 108),(R Z7121 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z7367,(R u1 Z44 1)⟩,⟨Z1193,Z4700,Z1193,Z1193⟩,⟨(R Z1865 u108 108),(R Z5694 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2590 49),(R Z6735 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z321,Z3756,(R Z7550 u108 108),Z321⟩,⟨Z1350,(R Z4874 u72 72),Z1350,Z1350⟩,⟨Z2045,(R Z5807 u120 120),Z2045,Z2045⟩,⟨(R u63 Z2802 63),(R Z6831 u4 4),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4028 u72 72),(R Z7698 u108 108),(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1462 u76 76),(R Z5294 u120 120),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2238 u108 108),(R Z6076 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2994,Z6972,Z2994,Z2994⟩⟩,⟨⟨(R u20 Z994 20),Z4496,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5555 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),Z6476,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u63 Z3228 63),(R Z7156 u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R Z7494 u108 108),(R u1 Z102 1)⟩,⟨Z1209,(R (R Z4780 u72 72) u120 120),Z1209,Z1209⟩,⟨Z1937,Z5719,Z1937,Z1937⟩,⟨(R u20 Z2647 20),(R Z6760 u4 4),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z369,Z3810,Z7580,Z369⟩,⟨Z1383,(R (R Z4898 u72 72) u120 120),Z1383,Z1383⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5833 u103 103) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2847,(R (R Z6849 u4 4) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z750,Z4211,Z7720,Z750⟩,⟨(R u93 Z1490 93),Z5434,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2262 12),Z6172,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3045,Z7056,Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4540 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1750,Z5579,Z1750,Z1750⟩,⟨(R u49 Z2496 49),Z6548,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3279 64),Z7209,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3644,Z7512,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4822 u72 72) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1968,(R Z5739 u120 120),Z1968,Z1968⟩,⟨(R u113 Z2719 113),(R Z6793 u4 4),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z491 78),Z3854,Z7630,(R u78 Z491 78)⟩,⟨Z1404,Z5238,Z1404,Z1404⟩,⟨Z2157,Z5860,Z2157,Z2157⟩,⟨(R u113 Z2921 113),(R Z6869 u4 4),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4326,(R Z7778 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5476,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),Z6256,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3062,Z7090,Z3062,Z3062⟩⟩,⟨⟨Z1134,Z4595,Z1134,Z1134⟩,⟨Z1791,Z5615,Z1791,Z1791⟩,⟨(R u113 Z2518 113),Z6620,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3373,Z7307,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7336 u108 108),(R u65 Z26 65)⟩,⟨Z1175,Z4668,Z1175,Z1175⟩,⟨Z1835,Z5661,Z1835,Z1835⟩,⟨(R u113 Z2556 113),(R Z6718 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3713,Z7536,(R u78 Z290 78)⟩,⟨Z1333,(R Z4856 u72 72),Z1333,Z1333⟩,⟨Z2032,Z5781,Z2032,Z2032⟩,⟨Z2779,(R Z6818 u4 4),Z2779,Z2779⟩⟩,⟨⟨Z557,(R Z4007 u72 72),Z7664,Z557⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5277 u103 103),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2209,(R Z6012 u4 4),Z2209,Z2209⟩,⟨Z2978,Z6948,Z2978,Z2978⟩⟩,⟨⟨Z962,(R Z4439 u103 103),(R Z7825 u108 108),Z962⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6424 u108 108),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7126,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R Z7377 u108 108),(R u65 Z64 65)⟩,⟨Z1197,Z4704,Z1197,Z1197⟩,⟨(R Z1869 u108 108),Z5700,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2604 113),(R Z6739 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z325,Z3761,Z7564,Z325⟩,⟨Z1356,(R (R Z4880 u72 72) u103 103),Z1356,Z1356⟩,⟨Z2049,(R Z5812 u120 120),Z2049,Z2049⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6835 u4 4),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4034 u72 72) u120 120),Z7703,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1470 29),(R Z5303 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,Z6096,Z2243,Z2243⟩,⟨Z2998,Z6989,Z2998,Z2998⟩⟩,⟨⟨(R u20 Z1002 20),Z4506,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z6496,Z2435,Z2435⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7176,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z7498,(R u65 Z116 65)⟩,⟨(R u20 Z1213 20),(R Z4802 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1945,Z5723,Z1945,Z1945⟩,⟨Z2668,(R Z6766 u4 4),Z2668,Z2668⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z3816,Z7584,(R (R Z378 u4 4) u16 16)⟩,⟨Z1389,Z5217,Z1389,Z1389⟩,⟨(R u109 Z2115 109),Z5841,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2851 64),(R Z6853 u4 4),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4227,Z7730,(R u80 Z758 80)⟩,⟨(R u93 Z1497 93),Z5449,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z6192,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3049,(R Z7061 u108 108),Z3049,Z3049⟩⟩,⟨⟨Z1096,Z4548,Z1096,Z1096⟩,⟨Z1756,Z5587,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z6564,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z7213,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3651,Z7516,(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z4830 u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z5744,Z1973,Z1973⟩,⟨Z2742,(R (R Z6799 u4 4) u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u78 Z504 78),Z3866,(R Z7636 u108 108),(R u78 Z504 78)⟩,⟨Z1408,(R Z5250 u103 103),Z1408,Z1408⟩,⟨Z2170,(R Z5869 u120 120),Z2170,Z2170⟩,⟨(R u113 Z2934 113),(R Z6875 u4 4),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,Z4362,Z7792,Z883⟩,⟨(R u93 Z1535 93),(R (R Z5484 u103 103) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,Z6276,Z2329,Z2329⟩,⟨Z3068,Z7095,Z3068,Z3068⟩⟩,⟨⟨Z1140,(R Z4608 u120 120),Z1140,Z1140⟩,⟨Z1811,(R Z5627 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2523 49),(R Z6640 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,Z7311,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3397,Z7316,(R u1 Z6 1)⟩,⟨Z1146,(R (R Z4634 u103 103) u120 120),Z1146,Z1146⟩,⟨(R Z1817 u103 103),Z5644,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2528 49),Z6664,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3677,Z7523,(R Z244 u77 77)⟩,⟨(R u93 Z1287 93),(R (R Z4841 u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1983,(R Z5753 u103 103),Z1983,Z1983⟩,⟨Z2754,(R Z6804 u4 4),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z517 12),Z3885,Z7644,(R u12 Z517 12)⟩,⟨Z1413,Z5258,Z1413,Z1413⟩,⟨Z2182,(R Z5968 u4 4),Z2182,Z2182⟩,⟨Z2958,Z6890,Z2958,Z2958⟩⟩,⟨⟨Z926,Z4384,Z7803,Z926⟩,⟨(R u29 Z1556 29),Z5496,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),Z6353,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,Z7109,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z7346 u108 108),(R u65 Z31 65)⟩,⟨Z1182,Z4686,Z1182,Z1182⟩,⟨Z1850,(R Z5676 u120 120),Z1850,Z1850⟩,⟨(R u49 Z2576 49),(R Z6723 u4 4),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3729,Z7542,Z300⟩,⟨Z1342,(R Z4866 u72 72),Z1342,Z1342⟩,⟨Z2037,(R (R Z5792 u103 103) u120 120),Z2037,Z2037⟩,⟨(R Z2784 u120 120),(R Z6823 u4 4),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4015 u72 72),(R Z7671 u108 108),(R Z562 u76 76)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R Z5285 u103 103),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨Z2230,Z6036,Z2230,Z2230⟩,⟨Z2986,Z6953,Z2986,Z2986⟩⟩,⟨⟨(R Z984 u84 84),(R Z4456 u120 120),Z7844,(R Z984 u84 84)⟩,⟨(R Z1627 u16 16),Z5539,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2386 45),Z6444,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3202,Z7143,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z7390,(R u65 Z69 65)⟩,⟨(R u20 Z1202 20),(R Z4716 u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z1906 109),(R Z5709 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),(R Z6746 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3767,(R Z7571 u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1368,(R Z4887 u72 72),Z1368,Z1368⟩,⟨Z2055,(R Z5823 u103 103),Z2055,Z2055⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6841 u4 4) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4042 u72 72),(R Z7712 u108 108),(R u78 Z715 78)⟩,⟨(R u29 Z1480 29),Z5310,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u12 Z2251 12),Z6136,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 Z3018 63),Z7029,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R Z4523 u103 103),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1723,(R Z5568 u120 120),Z1723,Z1723⟩,⟨(R Z2457 u16 16),Z6516,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z7202,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7504,(R u65 Z127 65)⟩,⟨(R u20 Z1218 20),(R (R Z4809 u72 72) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1956,(R Z5729 u103 103),Z1956,Z1956⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z6771 u4 4),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R Z7605 u108 108),(R u65 Z440 65)⟩,⟨Z1394,Z5228,Z1394,Z1394⟩,⟨Z2136,(R Z5848 u120 120),Z2136,Z2136⟩,⟨Z2856,(R Z6859 u4 4),Z2856,Z2856⟩⟩,⟨⟨(R u80 Z813 80),Z4242,(R Z7752 u108 108),(R u80 Z813 80)⟩,⟨(R u29 Z1505 29),Z5459,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z6212,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3055,Z7083,Z3055,Z3055⟩⟩,⟨⟨Z1119,(R Z4574 u120 120),Z1119,Z1119⟩,⟨Z1763,(R Z5600 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2511 113),Z6588,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R Z7231 u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7321,(R u65 Z19 65)⟩,⟨Z1155,(R Z4643 u103 103),Z1155,Z1155⟩,⟨Z1821,Z5653,Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z6684,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z3689,Z7527,Z263⟩,⟨Z1307,(R Z4849 u72 72),Z1307,Z1307⟩,⟨Z1996,(R (R Z5764 u103 103) u120 120),Z1996,Z1996⟩,⟨Z2758,(R Z6810 u4 4),Z2758,Z2758⟩⟩,⟨⟨Z524,(R Z3994 u72 72),Z7655,Z524⟩,⟨(R u20 Z1418 20),Z5262,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2186 u108 108),(R Z5984 u4 4),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2967,Z6918,Z2967,Z2967⟩⟩,⟨⟨(R Z930 u84 84),(R Z4406 u120 120),Z7810,(R Z930 u84 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5503 u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2358 109),Z6380,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7114,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,(R Z7355 u108 108),(R u1 Z40 1)⟩,⟨Z1187,Z4697,Z1187,Z1187⟩,⟨Z1857,(R Z5685 u103 103),Z1857,Z1857⟩,⟨(R u49 Z2587 49),(R Z6731 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z309,Z3738,(R Z7547 u108 108),Z309⟩,⟨Z1347,(R Z4871 u72 72),Z1347,Z1347⟩,⟨Z2041,Z5800,Z2041,Z2041⟩,⟨(R u63 Z2795 63),(R Z6827 u4 4),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4023 u72 72),Z7680,(R u12 Z575 12)⟩,⟨Z1452,(R Z5289 u103 103),Z1452,Z1452⟩,⟨Z2235,Z6064,Z2235,Z2235⟩,⟨Z2990,Z6959,Z2990,Z2990⟩⟩,⟨⟨(R u20 Z990 20),Z4474,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u80 Z1646 80),(R Z5547 u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6464,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R Z3208 u128 128),(R Z7152 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,Z7491,(R u1 Z99 1)⟩,⟨(R u20 Z1206 20),(R Z4777 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1925,Z5715,Z1925,Z1925⟩,⟨Z2628,(R Z6756 u4 4),Z2628,Z2628⟩⟩,⟨⟨Z356,Z3794,Z7576,Z356⟩,⟨Z1380,(R (R Z4894 u72 72) u120 120),Z1380,Z1380⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5829 u103 103),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2844,(R Z6845 u4 4),Z2844,Z2844⟩⟩,⟨⟨(R Z746 u16 16),Z4202,(R Z7716 u108 108),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5427 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2258 12),Z6156,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3033,Z7042,Z3033,Z3033⟩⟩,⟨⟨(R u93 Z1070 93),Z4536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,Z5574,Z1736,Z1736⟩,⟨(R u49 Z2490 49),Z6536,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3275 64),Z7206,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3637,Z7508,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1229,(R Z4816 u72 72),Z1229,Z1229⟩,⟨Z1963,Z5735,Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R Z6775 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3848,(R Z7616 u108 108),(R Z455 u77 77)⟩,⟨Z1401,Z5232,Z1401,Z1401⟩,⟨Z2151,Z5855,Z2151,Z2151⟩,⟨(R u64 Z2860 64),(R (R Z6865 u4 4) u108 108),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4314,Z7770,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5469 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3059 64),Z7087,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1128,(R Z4591 u103 103),Z1128,Z1128⟩,⟨Z1787,Z5605,Z1787,Z1787⟩,⟨(R u113 Z2515 113),Z6608,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R Z7250 u108 108),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z7332,(R u65 Z23 65)⟩,⟨Z1170,(R Z4658 u120 120),Z1170,Z1170⟩,⟨Z1829,Z5658,Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R Z6714 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3707,Z7533,(R u78 Z281 78)⟩,⟨Z1328,(R Z4853 u72 72),Z1328,Z1328⟩,⟨Z2002,Z5772,Z2002,Z2002⟩,⟨Z2770,(R Z6814 u4 4),Z2770,Z2770⟩⟩,⟨⟨Z554,(R Z4002 u72 72),Z7661,Z554⟩,⟨(R u12 Z1423 12),Z5270,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2197,(R Z6000 u4 4),Z2197,Z2197⟩,⟨Z2973,Z6926,Z2973,Z2973⟩⟩,⟨⟨Z934,Z4422,(R Z7821 u108 108),Z934⟩,⟨(R u93 Z1580 93),(R Z5517 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6412,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7122,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,(R Z7370 u108 108),(R u1 Z45 1)⟩,⟨Z1194,Z4701,Z1194,Z1194⟩,⟨(R Z1866 u108 108),Z5695,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2591 49),(R Z6736 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z322,Z3758,Z7552,Z322⟩,⟨Z1353,(R (R Z4877 u72 72) u103 103),Z1353,Z1353⟩,⟨Z2046,Z5808,Z2046,Z2046⟩,⟨(R u63 Z2805 63),(R (R Z6832 u4 4) u108 108),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4030 u72 72),Z7699,(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5296,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R Z2239 u108 108),Z6080,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2995,(R Z6975 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u20 Z996 20),(R Z4498 u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5556,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2412 109),Z6480,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u63 Z3229 63),Z7160,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z7495,(R u1 Z103 1)⟩,⟨Z1210,(R Z4781 u72 72),Z1210,Z1210⟩,⟨Z1940,Z5720,Z1940,Z1940⟩,⟨(R u20 Z2648 20),(R Z6761 u4 4),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z3811,(R Z7581 u108 108),(R (R Z374 u4 4) u16 16)⟩,⟨Z1384,(R (R Z4899 u72 72) u120 120),Z1384,Z1384⟩,⟨Z2083,(R Z5835 u103 103),Z2083,Z2083⟩,⟨(R u64 Z2848 64),(R Z6850 u4 4),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4216,Z7721,(R u80 Z755 80)⟩,⟨(R u93 Z1492 93),Z5438,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2263,Z6180,Z2263,Z2263⟩,⟨(R Z3046 u127 127),Z7057,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u93 Z1083 93),Z4542,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1751,(R Z5581 u120 120),Z1751,Z1751⟩,⟨(R u49 Z2498 49),Z6552,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3281 64),Z7210,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3645,Z7513,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4823 u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1969,Z5740,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z6794 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3855,Z7633,(R u78 Z492 78)⟩,⟨Z1405,Z5242,Z1405,Z1405⟩,⟨Z2158,(R Z5863 u120 120),Z2158,Z2158⟩,⟨(R u113 Z2927 113),(R Z6870 u4 4),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4350,(R Z7779 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5477 u120 120),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2323 109),Z6260,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3063 64),Z7091,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1136,Z4599,Z1136,Z1136⟩,⟨Z1799,Z5620,Z1799,Z1799⟩,⟨(R u113 Z2519 113),Z6624,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3375,Z7308,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7337,(R u65 Z27 65)⟩,⟨Z1177,(R Z4679 u120 120),Z1177,Z1177⟩,⟨(R Z1843 u4 4),Z5666,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2557 113),(R Z6719 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3719,Z7537,(R u78 Z291 78)⟩,⟨Z1335,(R Z4857 u72 72),Z1335,Z1335⟩,⟨Z2033,(R Z5783 u120 120),Z2033,Z2033⟩,⟨Z2780,(R Z6819 u4 4),Z2780,Z2780⟩⟩,⟨⟨Z558,(R Z4010 u72 72),(R Z7667 u108 108),Z558⟩,⟨(R u20 Z1428 20),Z5278,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2211,(R Z6016 u4 4),Z2211,Z2211⟩,⟨Z2979,Z6949,Z2979,Z2979⟩⟩,⟨⟨Z979,Z4450,(R Z7830 u108 108),Z979⟩,⟨(R u93 Z1591 93),Z5530,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7137,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,(R Z7379 u108 108),(R u65 Z65 65)⟩,⟨Z1198,(R Z4710 u120 120),Z1198,Z1198⟩,⟨(R Z1870 u108 108),(R Z5702 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2605 113),(R Z6740 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z326,Z3762,Z7567,Z326⟩,⟨Z1357,(R (R Z4881 u72 72) u103 103),Z1357,Z1357⟩,⟨Z2050,Z5814,Z2050,Z2050⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6836 u4 4),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4035 u72 72) u120 120),(R Z7705 u108 108),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1473 29),Z5304,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,Z6116,Z2244,Z2244⟩,⟨Z2999,Z7003,Z2999,Z2999⟩⟩,⟨⟨(R u20 Z1004 20),Z4515,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5562 u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u64 Z2441 64),Z6500,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7177,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z7499,(R u65 Z117 65)⟩,⟨(R u20 Z1214 20),(R Z4803 u72 72),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1948,(R Z5725 u103 103),Z1948,Z1948⟩,⟨(R Z2675 u120 120),(R Z6767 u4 4),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z3818,Z7591,(R (R Z379 u4 4) u16 16)⟩,⟨Z1390,(R Z5218 u120 120),Z1390,Z1390⟩,⟨(R u109 Z2116 109),(R Z5843 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,(R Z6854 u4 4),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z759 80),Z4234,Z7739,(R u80 Z759 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5454,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2303 45),Z6196,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3050 u127 127),Z7062,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z1111,Z4554,Z1111,Z1111⟩,⟨Z1759,Z5593,Z1759,Z1759⟩,⟨(R u113 Z2507 113),Z6572,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z7215,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3656,Z7517,(R u65 Z226 65)⟩,⟨(R u29 Z1266 29),(R Z4833 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1974,Z5745,Z1974,Z1974⟩,⟨Z2743,(R Z6800 u4 4),Z2743,Z2743⟩⟩,⟨⟨Z505,Z3868,Z7637,Z505⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨Z2171,Z5922,Z2171,Z2171⟩,⟨(R u113 Z2939 113),(R Z6876 u4 4),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u20 Z894 20),Z4370,Z7794,(R u20 Z894 20)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5489,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2330 45),Z6280,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3069 64),Z7096,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z1142,Z4611,Z1142,Z1142⟩,⟨(R Z1812 u103 103),(R (R Z5628 u103 103) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2524 49),(R Z6644 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,Z7312,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3399,Z7317,(R u1 Z8 1)⟩,⟨Z1147,(R (R Z4635 u103 103) u120 120),Z1147,Z1147⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z6668,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3682,(R Z7524 u108 108),Z247⟩,⟨(R u93 Z1292 93),(R Z4844 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1984,Z5754,Z1984,Z1984⟩,⟨Z2755,(R Z6806 u4 4),Z2755,Z2755⟩⟩,⟨⟨(R u12 Z518 12),(R Z3982 u72 72),Z7646,(R u12 Z518 12)⟩,⟨Z1414,Z5259,Z1414,Z1414⟩,⟨(R Z2183 u108 108),(R Z5976 u4 4),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2959,(R Z6894 u108 108),Z2959,Z2959⟩⟩,⟨⟨Z927,(R Z4390 u103 103),Z7804,Z927⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5499 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2337 45),Z6356,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3082,Z7110,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,Z7347,(R u65 Z32 65)⟩,⟨Z1183,Z4687,Z1183,Z1183⟩,⟨Z1851,(R Z5681 u103 103),Z1851,Z1851⟩,⟨(R u49 Z2577 49),(R (R Z6724 u4 4) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z303,Z3733,Z7543,Z303⟩,⟨Z1343,(R (R Z4868 u72 72) u103 103),Z1343,Z1343⟩,⟨Z2038,(R Z5793 u103 103),Z2038,Z2038⟩,⟨Z2785,(R Z6824 u4 4),Z2785,Z2785⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4018 u72 72) u103 103),Z7673,(R Z563 u76 76)⟩,⟨Z1440,(R Z5286 u103 103),Z1440,Z1440⟩,⟨Z2231,Z6048,Z2231,Z2231⟩,⟨Z2987,Z6955,Z2987,Z2987⟩⟩,⟨⟨(R Z985 u84 84),Z4458,Z7846,(R Z985 u84 84)⟩,⟨(R u80 Z1638 80),Z5540,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2393 45),Z6452,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3205 u128 128),(R Z7145 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,Z7395,(R u65 Z70 65)⟩,⟨Z1203,Z4722,Z1203,Z1203⟩,⟨(R u109 Z1917 109),Z5712,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),(R Z6748 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3769,Z7572,(R (R Z349 u72 72) u103 103)⟩,⟨Z1369,(R Z4889 u72 72),Z1369,Z1369⟩,⟨Z2056,(R (R Z5824 u103 103) u120 120),Z2056,Z2056⟩,⟨Z2841,(R Z6842 u4 4),Z2841,Z2841⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4043 u72 72),(R Z7713 u108 108),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5420,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u12 Z2252 12),Z6140,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3023,Z7037,Z3023,Z3023⟩⟩,⟨⟨Z1042,Z4526,Z1042,Z1042⟩,⟨Z1733,Z5569,Z1733,Z1733⟩,⟨(R u80 Z2470 80),Z6520,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7203,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7505 u108 108),(R u65 Z128 65)⟩,⟨(R u20 Z1219 20),(R Z4810 u72 72),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1957,(R Z5730 u103 103),Z1957,Z1957⟩,⟨(R (R Z2680 u84 84) u120 120),(R (R Z6772 u4 4) u108 108),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3842,Z7606,(R u65 Z441 65)⟩,⟨Z1395,Z5229,Z1395,Z1395⟩,⟨Z2138,Z5850,Z2138,Z2138⟩,⟨(R u64 Z2857 64),(R Z6861 u4 4),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4243,Z7757,(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1507 29),(R Z5460 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z6216,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3056,Z7084,Z3056,Z3056⟩⟩,⟨⟨Z1121,(R Z4575 u120 120),Z1121,Z1121⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6592,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,Z7239,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z7325 u108 108),(R u65 Z20 65)⟩,⟨Z1158,Z4651,Z1158,Z1158⟩,⟨Z1823,Z5654,Z1823,Z1823⟩,⟨(R u113 Z2550 113),Z6692,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3690,Z7529,(R Z269 u14 14)⟩,⟨Z1315,(R Z4850 u72 72),Z1315,Z1315⟩,⟨Z1998,Z5769,Z1998,Z1998⟩,⟨Z2760,(R (R Z6811 u4 4) u108 108),Z2760,Z2760⟩⟩,⟨⟨Z531,(R Z3996 u72 72),Z7657,Z531⟩,⟨(R u12 Z1419 12),(R Z5264 u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2187,(R Z5988 u4 4),Z2187,Z2187⟩,⟨Z2969,Z6919,Z2969,Z2969⟩⟩,⟨⟨(R Z931 u84 84),(R Z4408 u120 120),(R Z7818 u108 108),(R Z931 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5504 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6396,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3100 u128 128),Z7116,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,Z7362,(R u1 Z41 1)⟩,⟨Z1191,Z4698,Z1191,Z1191⟩,⟨Z1860,Z5688,Z1860,Z1860⟩,⟨(R u49 Z2588 49),(R Z6732 u4 4),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z310,Z3739,(R Z7548 u108 108),Z310⟩,⟨Z1348,(R (R Z4872 u72 72) u120 120),Z1348,Z1348⟩,⟨Z2043,(R Z5803 u120 120),Z2043,Z2043⟩,⟨(R u63 Z2796 63),(R Z6829 u4 4),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4024 u72 72),Z7692,(R u12 Z581 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5290 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R Z2236 u108 108),Z6068,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2991,Z6962,Z2991,Z2991⟩⟩,⟨⟨(R u20 Z991 20),(R Z4482 u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u80 Z1649 80),Z5552,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2397 45),(R Z6468 u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3209,(R Z7154 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,Z7492,(R u1 Z100 1)⟩,⟨(R u20 Z1207 20),(R Z4778 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1930,(R Z5717 u103 103),Z1930,Z1930⟩,⟨(R u20 Z2635 20),(R (R Z6757 u4 4) u108 108),(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨Z357,Z3795,Z7578,Z357⟩,⟨Z1381,(R Z4895 u72 72),Z1381,Z1381⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5830 u103 103),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u64 Z2845 64),(R Z6846 u4 4),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4206,Z7718,(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),Z5428,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2260 12),Z6160,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3034,(R Z7046 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4538 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1737,(R Z5577 u120 120),Z1737,Z1737⟩,⟨(R u49 Z2491 49),Z6540,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3276 64),Z7207,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3639,Z7509,(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4817 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1966,Z5736,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z6776 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z3850,Z7618,Z459⟩,⟨Z1402,Z5233,Z1402,Z1402⟩,⟨Z2152,(R Z5857 u120 120),Z2152,Z2152⟩,⟨Z2893,(R (R Z6866 u4 4) u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4318,Z7774,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5471,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2319 109),Z6248,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3060,(R Z7088 u108 108),Z3060,Z3060⟩⟩,⟨⟨Z1131,(R Z4592 u103 103),Z1131,Z1131⟩,⟨Z1788,Z5606,Z1788,Z1788⟩,⟨(R u113 Z2516 113),Z6612,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,(R Z7275 u108 108),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7334,(R u65 Z24 65)⟩,⟨Z1172,(R Z4659 u120 120),Z1172,Z1172⟩,⟨Z1830,(R Z5659 u120 120),Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z6715 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3708,Z7534,(R u78 Z282 78)⟩,⟨Z1329,(R Z4854 u72 72),Z1329,Z1329⟩,⟨Z2003,(R Z5779 u120 120),Z2003,Z2003⟩,⟨Z2777,(R Z6815 u4 4),Z2777,Z2777⟩⟩,⟨⟨Z555,(R Z4004 u72 72),Z7662,Z555⟩,⟨(R u20 Z1424 20),Z5272,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2198,(R (R Z6004 u4 4) u108 108),Z2198,Z2198⟩,⟨Z2975,Z6946,Z2975,Z2975⟩⟩,⟨⟨Z936,Z4426,(R Z7823 u108 108),Z936⟩,⟨(R u93 Z1581 93),Z5518,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z6416,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7124,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,Z7371,(R u65 Z62 65)⟩,⟨Z1195,Z4702,Z1195,Z1195⟩,⟨Z1867,(R Z5698 u120 120),Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R Z6737 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z323,Z3759,Z7553,Z323⟩,⟨Z1354,(R (R Z4878 u72 72) u103 103),Z1354,Z1354⟩,⟨Z2047,Z5809,Z2047,Z2047⟩,⟨(R u63 Z2807 63),(R Z6833 u4 4),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z4031 u72 72),Z7700,(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5299 u120 120),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R Z2240 u108 108),Z6084,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2996,Z6979,Z2996,Z2996⟩⟩,⟨⟨(R u20 Z998 20),(R Z4500 u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z6484,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7165,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7496,(R u1 Z104 1)⟩,⟨Z1211,(R Z4782 u72 72),Z1211,Z1211⟩,⟨Z1941,(R Z5721 u120 120),Z1941,Z1941⟩,⟨Z2649,(R Z6762 u4 4),Z2649,Z2649⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z3813,Z7582,(R (R Z375 u4 4) u16 16)⟩,⟨Z1385,(R Z4901 u72 72),Z1385,Z1385⟩,⟨(R u45 Z2084 45),(R Z5839 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2849 64),(R Z6851 u4 4),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4222 u103 103),Z7724,(R u80 Z756 80)⟩,⟨(R u93 Z1493 93),(R Z5439 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z6184,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u127 127),Z7059,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1091,Z4546,Z1091,Z1091⟩,⟨Z1752,(R Z5582 u120 120),Z1752,Z1752⟩,⟨(R u49 Z2502 49),Z6556,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3282 64),Z7211,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3647,Z7514,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4824 u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1971,Z5741,Z1971,Z1971⟩,⟨Z2731,(R Z6795 u4 4),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z502 78),Z3856,Z7634,(R u78 Z502 78)⟩,⟨Z1406,(R Z5243 u120 120),Z1406,Z1406⟩,⟨Z2159,(R Z5864 u120 120),Z2159,Z2159⟩,⟨(R u113 Z2928 113),(R Z6872 u4 4),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4352,Z7785,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5478,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6264,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3066,Z7092,Z3066,Z3066⟩⟩,⟨⟨Z1137,(R Z4606 u120 120),Z1137,Z1137⟩,⟨Z1800,(R Z5621 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2521 113),(R Z6632 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3382,Z7309,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,Z7341,(R u65 Z28 65)⟩,⟨Z1179,(R Z4680 u120 120),Z1179,Z1179⟩,⟨Z1845,Z5667,Z1845,Z1845⟩,⟨(R u113 Z2558 113),(R Z6720 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3722,(R Z7539 u108 108),Z292⟩,⟨Z1336,(R Z4859 u72 72),Z1336,Z1336⟩,⟨Z2034,(R Z5784 u120 120),Z2034,Z2034⟩,⟨(R Z2781 u120 120),(R Z6820 u4 4),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4012 u72 72),(R Z7668 u108 108),(R Z559 u76 76)⟩,⟨(R u12 Z1429 12),(R Z5281 u120 120),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2212,(R Z6020 u4 4),Z2212,Z2212⟩,⟨Z2983,Z6950,Z2983,Z2983⟩⟩,⟨⟨Z980,Z4452,Z7833,Z980⟩,⟨(R u93 Z1593 93),(R Z5534 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z6432,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,(R Z7138 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,(R Z7380 u108 108),(R u65 Z66 65)⟩,⟨Z1199,(R Z4711 u120 120),Z1199,Z1199⟩,⟨Z1871,(R Z5703 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R (R Z6741 u4 4) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z3763,Z7568,Z340⟩,⟨Z1358,(R Z4883 u72 72),Z1358,Z1358⟩,⟨Z2051,(R Z5817 u103 103),Z2051,Z2051⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6837 u4 4),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4036 u72 72) u120 120),Z7706,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1475 29),Z5305,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2245,Z6120,Z2245,Z2245⟩,⟨(R u63 Z3005 63),Z7012,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u20 Z1007 20),Z4516,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5563 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2446,Z6504,Z2446,Z2446⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7180,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7501,(R u65 Z118 65)⟩,⟨Z1215,(R Z4804 u72 72),Z1215,Z1215⟩,⟨Z1951,(R Z5726 u103 103),Z1951,Z1951⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6768 u4 4),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z406,Z3821,(R Z7598 u108 108),Z406⟩,⟨Z1391,Z5220,Z1391,Z1391⟩,⟨(R u109 Z2121 109),Z5844,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2853,(R (R Z6856 u4 4) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R Z776 u77 77),(R Z4238 u120 120),Z7746,(R Z776 u77 77)⟩,⟨(R u29 Z1501 29),Z5455,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),Z6200,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3051 u127 127),Z7064,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z1114,Z4556,Z1114,Z1114⟩,⟨Z1760,(R Z5594 u120 120),Z1760,Z1760⟩,⟨(R u113 Z2508 113),(R Z6576 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z7216,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3671,Z7518,(R u65 Z227 65)⟩,⟨(R u29 Z1267 29),(R (R Z4834 u72 72) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,(R Z5747 u120 120),Z1975,Z1975⟩,⟨Z2748,(R Z6801 u4 4),Z2748,Z2748⟩⟩,⟨⟨(R Z509 u76 76),Z3875,Z7638,(R Z509 u76 76)⟩,⟨Z1410,(R Z5254 u120 120),Z1410,Z1410⟩,⟨Z2172,(R Z5956 u4 4),Z2172,Z2172⟩,⟨Z2942,(R Z6878 u4 4),Z2942,Z2942⟩⟩,⟨⟨(R u20 Z895 20),Z4374,(R Z7797 u108 108),(R u20 Z895 20)⟩,⟨Z1553,(R Z5490 u120 120),Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6284,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3070 64),Z7099,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z1143,(R Z4622 u103 103),Z1143,Z1143⟩,⟨(R Z1813 u103 103),(R Z5634 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2525 49),(R Z6648 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3393,(R Z7313 u108 108),Z3393,Z3393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33212 ok33212)
