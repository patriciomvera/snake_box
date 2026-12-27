import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 82473304375316) (lf 57349)) (node (lf 86441664369572614550798350) (lf 819754099167117364) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11511025036863824265240) (lf 864776894657396764) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778267) (lf 792710508485935116) (lf 778267) (lf 778267))) (node (node (lf 79790579942186610048679940) (lf 3424585) (lf 828753594659684384) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 864774695634010128) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575583) (lf 7895990176750040891422) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 1071946881670430756) (lf 1990885) (lf 1990885))) (node (node (lf 18143082815497) (lf 85766403489808) (lf 7305793449980110340134) (lf 18143082815497)) (node (lf 91276186993368266130636814) (lf 918833285130780688) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12101532530700077023240) (lf 116556688949288) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 130307497500845) (lf 666607513789169672) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532435) (lf 954852741669879836) (lf 130857453863016) (lf 118208171532435)) (node (lf 64325255864357) (lf 83571339755544) (lf 64325255864357) (lf 64325255864357)) (node (lf 663569) (lf 7822320306140008218676) (lf 663569) (lf 663569)) (node (lf 135805189939383) (lf 936825693675978764) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 8781442893991406600212) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 954863182198366262) (lf 53330676293663) (lf 53330676293663)) (node (lf 499755) (lf 810733703289798684) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 891797947900542990) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476770955) (lf 3473749) (lf 13153894432) (lf 11476770955)) (node (lf 57727649128457) (lf 954848888546885648) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115624272048) (lf 7527136360068471586846) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852564549) (lf 1044931880975925296) (lf 7852564549) (lf 7852564549))) (node (node (lf 10134659219) (lf 112155286855696) (lf 107763951239216) (lf 10134659219)) (node (lf 131403384938639) (lf 1008911876090232848) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249731208) (lf 7527136367765052981292) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976913) (lf 1044909887320227848) (lf 7449976913) (lf 7449976913))) (node (node (lf 31337759301641) (lf 864780749256523806) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702322458773) (lf 783709906502271000) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 900819989488533558) (lf 14430150867) (lf 14430150867)) (node (lf 16376496348) (lf 9002803818478277361676) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 13221601413) (lf 3440943) (lf 10066591766) (lf 13221601413)) (node (lf 1368227) (lf 107215269642304) (lf 1368227) (lf 1368227)) (node (lf 1400987) (lf 900805695837372444) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 1044920335634071572) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049477) (lf 3375457) (lf 7305658340891777351716) (lf 95118293049477)) (node (lf 59926672416805) (lf 94560953106448) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713432342661) (lf 963857190132301854) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1071964473856475204) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339658901) (lf 107212584583192) (lf 108863999754296) (lf 99516339658901)) (node (lf 35737416622097) (lf 702645107438092312) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871693) (lf 7084360467899201519662) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047094321) (lf 8781478916191355863048) (lf 7047094321) (lf 7047094321))) (node (node (lf 84122707067016) (lf 107212987940894) (lf 84122707067016) (lf 84122707067016)) (node (lf 93696104703966975552176150) (lf 7822284261949826400280) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 954868682575216704) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227907) (lf 792711602964267022) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 108861718052886) (lf 11208302727)) (node (lf 30239724216359) (lf 116556688949315) (lf 30239724216359) (lf 30239724216359)) (node (lf 12684992669) (lf 954849988058611742) (lf 12684992669) (lf 12684992669)) (node (lf 6510223393) (lf 107756703186971) (lf 6510223393) (lf 6510223393))) (node (node (lf 783713206178758790) (lf 3342711) (lf 114360215797796) (lf 783713206178758790)) (node (lf 103915728511117) (lf 954857684640038928) (lf 103915728511117) (lf 103915728511117)) (node (lf 963880284776317062) (lf 1008905279020367912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047028777) (lf 1108013062084804712) (lf 7047028777) (lf 7047028777))) (node (node (lf 30238650343447) (lf 734173611149213724) (lf 130855037943876) (lf 30238650343447)) (node (lf 105564995961004) (lf 7379409281792660979736) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449698375) (lf 918829989951537198) (lf 7449698375) (lf 7449698375)) (node (lf 2007253) (lf 639588115048153100) (lf 2007253) (lf 2007253))) (node (node (lf 85837127537679366701088780) (lf 954857684640227372) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9076653869361651925158) (lf 1008889887871205400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 96767426125872) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162383) (lf 96766553096206) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 936830091722489876) (lf 1204357)) (node (lf 999903581552459926) (lf 954862087988478004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101717107974297) (lf 7084324429206577840156) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 10403020812) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869320014209030) (lf 3440973) (lf 1071947978161569824) (lf 79791760605869320014209030)) (node (lf 57727649128487) (lf 963853888912556048) (lf 57727649128487) (lf 57727649128487)) (node (lf 864796144030826654) (lf 7379508364282998194206) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990887) (lf 882796796832153638) (lf 1990887) (lf 1990887))) (node (node (lf 44532435656717) (lf 10939072528) (lf 8781587019075087368230) (lf 44532435656717)) (node (lf 91277957943850287122137102) (lf 98964502642704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035271) (lf 7084333445201925619756) (lf 128107132035271) (lf 128107132035271)) (node (lf 1040495) (lf 6051207670890045292552) (lf 1040495) (lf 1040495))) (node (node (lf 6715326495144419672198) (lf 1008892084880957468) (lf 135255768875116) (lf 6715326495144419672198)) (node (lf 93091568025198314593337364) (lf 7379472332187444281368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448785) (lf 8265060178308352278580) (lf 5436448785) (lf 5436448785)) (node (lf 16577798329) (lf 6493992581253686394892) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 8560172037099036901396) (lf 4630585349)) (node (lf 35736342732817) (lf 918839888039215168) (lf 35736342732817) (lf 35736342732817)) (node (lf 1007679) (lf 8264961085922410414108) (lf 1007679) (lf 1007679)) (node (lf 6241820701) (lf 1071941932995690510) (lf 6241820701) (lf 6241820701))) (node (node (lf 1155085) (lf 3408215) (lf 1044943972181000224) (lf 1155085)) (node (lf 1400875) (lf 86864103194640) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 864777998329970718) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 936849887965347896) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161207443) (lf 123156241842192) (lf 8560226095687728234544) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 1008916274136809488) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 864785694911365164) (lf 13758980235) (lf 13758980235)) (node (lf 7449944113) (lf 6494001586253917896712) (lf 7449944113) (lf 7449944113))) (node (node (lf 31338296188937) (lf 900827138461597726) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002839869819446395028) (lf 7527082313574408159256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 8265096208204882935862) (lf 1744981) (lf 1744981)) (node (lf 134156258083004) (lf 107761535320076) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1105927) (lf 3391797) (lf 6493992586751244533782) (lf 1105927)) (node (lf 29139809902597) (lf 109959619084355) (lf 29139809902597) (lf 29139809902597)) (node (lf 4362575917) (lf 7896161312436369653788) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 792718756635082774) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828891447050372) (lf 3514795) (lf 96768029491236) (lf 918828891447050372)) (node (lf 90673421238059478307651620) (lf 105557411561488) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 963864884028997672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 1071965573368102982) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 819738699561877528) (lf 127555697705016) (lf 117110136316053)) (node (lf 26941055115281) (lf 7084252369413516525592) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306155323533) (lf 810743598894448686) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 108860778528776) (lf 16577896691) (lf 16577896691))) (node (node (lf 101165338624136) (lf 95668450738216) (lf 101165338624136) (lf 101165338624136)) (node (lf 101717107957911) (lf 7822320290746845429784) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 918844283602698312) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3482023) (lf 1044913185855111182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 127553416003606) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 117660831432790) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 6641602572536254922782) (lf 4362592311) (lf 4362592311)) (node (lf 15101313244) (lf 114359611818016) (lf 15101313244) (lf 15101313244))) (node (node (lf 95668115988614) (lf 3416479) (lf 135250937036836) (lf 95668115988614)) (node (lf 8707709976289488486564) (lf 810743593928343568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 1008906378532012072) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 6493884492663606050824) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47832447049751) (lf 107212853018652) (lf 8781695121958818873412) (lf 47832447049751)) (node (lf 3691421747) (lf 8264852997332330070040) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423588385046542) (lf 1008901982499110958) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443416757) (lf 8781289767206029213708) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386137229) (lf 864786796906020910) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653868811560468630) (lf 6641539521041959993372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 747682759421771784) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3408145) (lf 7674674275065304383502) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 8707601874500905631764) (lf 1204359)) (node (lf 18144022470673) (lf 1008913530995081268) (lf 18144022470673) (lf 18144022470673)) (node (lf 12416639129) (lf 774704906270769180) (lf 12416639129) (lf 12416639129)) (node (lf 1827027) (lf 698139315632504846) (lf 1827027) (lf 1827027))) (node (node (lf 83572078723204) (lf 3408207) (lf 1044931877552914464) (lf 83572078723204)) (node (lf 31339370061861) (lf 85764591550480) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362543137) (lf 810734802801426462) (lf 4362543137) (lf 4362543137)) (node (lf 1925315) (lf 1044926383417786406) (lf 1925315) (lf 1925315))) (node (node (lf 44533509398537) (lf 95668450738192) (lf 135251071254566) (lf 44533509398537)) (node (lf 105015240155303) (lf 954863182198259728) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455598217) (lf 7084360466799689891884) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040935654) (lf 738665108095631368) (lf 16040935654) (lf 16040935654))) (node (node (lf 7896026205551489900678) (lf 89620801191966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 99517816152213) (lf 8264916047727113371672) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223377) (lf 954862085505450036) (lf 6510223377) (lf 6510223377)) (node (lf 16510779576) (lf 8781388846397831544844) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 129752305074196) (lf 4630683653)) (node (lf 53328528744465) (lf 954868679756505152) (lf 53328528744465) (lf 53328528744465)) (node (lf 1548467) (lf 7822284264148849655836) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 675621316220600340) (lf 1843421) (lf 1843421))) (node (node (lf 42333143965709) (lf 3539287) (lf 15570108448) (lf 42333143965709)) (node (lf 11611234443) (lf 819741997224149008) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 8265042151815214858270) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1107986673805738040) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190509587) (lf 8456265744) (lf 130853695766576) (lf 46731190509587)) (node (lf 1450033) (lf 112158642372624) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 900814491930394668) (lf 42336231399437) (lf 42336231399437)) (node (lf 893033) (lf 8560036922513145774088) (lf 893033) (lf 893033))) (node (node (lf 10330428896601853558792) (lf 954849988058832926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424767508519) (lf 7084369463003828371480) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879316) (lf 7822320312737077985344) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1040449) (lf 127552744914956) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4764803079) (lf 3522869) (lf 96767089967126) (lf 4764803079)) (node (lf 99517413499013) (lf 963882476215304259) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094009373) (lf 963856090620674076) (lf 4094009373) (lf 4094009373)) (node (lf 1040479) (lf 10403102742) (lf 1040479) (lf 1040479))) (node (node (lf 1171471) (lf 3309929) (lf 101166076067876) (lf 1171471)) (node (lf 97318390292645) (lf 117653515862032) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172895966150788) (lf 864786790262095912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1071971070926241872) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230220957885309074) (lf 918817891968114712) (lf 8781695115361749106744) (lf 7822230220957885309074)) (node (lf 3288702993) (lf 7895909108658213191704) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 7527136368864564609070) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108019665060905138) (lf 127552476479496) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 221203) (lf 105564055535656) (lf 221203) (lf 221203)) (node (lf 135802102669463) (lf 7822338305145354944536) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 8265096220299510841420) (lf 65426781003799) (lf 65426781003799)) (node (lf 3211529) (lf 90169483231246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 8781695096670051434518) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 123158389571680) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228309039) (lf 7822194193255813709854) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 747687708499165220) (lf 843877) (lf 843877))) (node (node (lf 26939175854093) (lf 3441023) (lf 7674638259462424887334) (lf 26939175854093)) (node (lf 8707709976289488437388) (lf 918829986595848208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 1008911876090232872) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 639585916024897544) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 810737553593761820) (lf 129755660517446) (lf 118207768879251)) (node (lf 12282388627) (lf 810731499300388888) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 819754096684089396) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 6493920523659648335884) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282651873428) (lf 900815587818102830) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 31339772813337) (lf 7526983236581629083676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 1044920334828765192) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3522833) (lf 114358739402766) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3178789) (lf 8707610881700160389140) (lf 1335435)) (node (lf 35736342749209) (lf 864791194952532022) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526425) (lf 7084360458003596869660) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 747682759824424974) (lf 1728667) (lf 1728667))) (node (node (lf 109961364447364) (lf 3539279) (lf 12348489760) (lf 109961364447364)) (node (lf 57728185999397) (lf 819740897712504848) (lf 57728185999397) (lf 57728185999397)) (node (lf 869299194305118384) (lf 7896026205547059920926) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 882802294390292528) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 82209907429036952849072136) (lf 105557613084688) (lf 101166881374256) (lf 82209907429036952849072136)) (node (lf 131404458762415) (lf 900825483422728208) (lf 131404458762415) (lf 131404458762415)) (node (lf 936859236700815496) (lf 7379517379178834346028) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040902830) (lf 882780298318970888) (lf 16040902830) (lf 16040902830))) (node (node (lf 13745439023113) (lf 810737553727979550) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702591025317) (lf 7527055291976643887128) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034097868) (lf 864791192469504054) (lf 15034097868) (lf 15034097868)) (node (lf 1040507) (lf 96766418878476) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 8781713109969049321492) (lf 11074084997)) (node (lf 303139) (lf 1008911876090257472) (lf 303139) (lf 303139)) (node (lf 1564843) (lf 7527172387765978988572) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 792714906532446228) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 16509747232) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 954849988058529808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926090784102505085681668) (lf 918821193858514974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 936856482887630916) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801187861) (lf 734173610880778264) (lf 8781695110963702595632) (lf 46732801187861)) (node (lf 3288719405) (lf 1008923970718318608) (lf 3288719405) (lf 3288719405)) (node (lf 100344827885064449117683724) (lf 8265096202707324796972) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 892977) (lf 8560081958509419560968) (lf 892977) (lf 892977))) (node (node (lf 101715094462613) (lf 1008893184392585246) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424633159703) (lf 8264961083723387158552) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 7896125303430559924288) (lf 134704470319301) (lf 134704470319301)) (node (lf 3162371) (lf 6493929531958414721038) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3473719) (lf 8781478923887937257494) (lf 4764917767)) (node (lf 1026915284114751620) (lf 112163273293900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581245) (lf 810734797835272222) (lf 1581245) (lf 1581245)) (node (lf 15101321375) (lf 91269867290656) (lf 15101321375) (lf 15101321375))) (node (node (lf 3154370575) (lf 3482023) (lf 107763145932836) (lf 3154370575)) (node (lf 130303739125925) (lf 810742494416699408) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023060679) (lf 95665967710248) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 16375832692) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 1008889885857701912) (lf 114362363281476) (lf 1237015)) (node (lf 4362477585) (lf 6420178589958019465240) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898083468) (lf 864786794422992942) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1675403389523623988) (lf 135249057988616) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1269899) (lf 783720904101576748) (lf 1269899) (lf 1269899)) (node (lf 135802505322663) (lf 7896161310237346398232) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672278) (lf 1008918475173527628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195149) (lf 7674593210272011567118) (lf 3195149) (lf 3195149)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 11006148640) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 774702701744422928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341871) (lf 7084333437505344225310) (lf 8523341871) (lf 8523341871)) (node (lf 942187) (lf 882795697320525860) (lf 942187) (lf 942187))) (node (node (lf 44531361898505) (lf 3178881) (lf 101166210285606) (lf 44531361898505)) (node (lf 61026184060943) (lf 95665967710224) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 109959619084328) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 7674485120582419595272) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615582834823) (lf 864776894858919964) (lf 127557308317776) (lf 100615582834823)) (node (lf 31339638579237) (lf 918817891967893528) (lf 31339638579237) (lf 31339638579237)) (node (lf 663625) (lf 7896071253637961613364) (lf 663625) (lf 663625)) (node (lf 16577880247) (lf 738667307118886924) (lf 16577880247) (lf 16577880247))) (node (node (lf 18144022421519) (lf 954870335063883822) (lf 18144022421519) (lf 18144022421519)) (node (lf 35737953542185) (lf 711654511487467548) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 85221546655756) (lf 761931) (lf 761931)) (node (lf 3424537) (lf 130851414065166) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 738671705165398036) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 864790095440904244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11511056563710617518104) (lf 1008892084880736284) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 680011) (lf 882790748511567884) (lf 680011) (lf 680011))) (node (node (lf 79791760533807327459983364) (lf 3457353) (lf 936839987327189024) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 900803493189845008) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292335) (lf 8264925058224903012382) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1107975678689460260) (lf 1876163) (lf 1876163))) (node (node (lf 26939175837705) (lf 107212852920336) (lf 8707745999584586399782) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 954862082686615568) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455614661) (lf 1008923970718318632) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906480301) (lf 6051198663690790535176) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615985488007) (lf 954848888547205148) (lf 135255500439656) (lf 100615985488007)) (node (lf 64324987297813) (lf 6420241640352802766872) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 7896107282434980642868) (lf 5436448841) (lf 5436448841)) (node (lf 1112522164304265398) (lf 1062926485121400844) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1089541) (lf 3326245) (lf 101165002326036) (lf 1089541)) (node (lf 18143888220177) (lf 100064014393398) (lf 18143888220177) (lf 18143888220177)) (node (lf 1007677) (lf 7084369465202851627036) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 936833944174329870) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3490133) (lf 1044942872669356064) (lf 11476787339)) (node (lf 57728185999369) (lf 963856087935844368) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115490054320) (lf 7822284265248361283614) (lf 106115490054320) (lf 106115490054320)) (node (lf 7852564517) (lf 1071953478740197424) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 112163272884240) (lf 8707746005082144538672) (lf 12013707411)) (node (lf 131404458745999) (lf 105561572507664) (lf 131404458745999) (lf 131404458745999)) (node (lf 630859) (lf 7822284272944942678060) (lf 630859) (lf 630859)) (node (lf 7449976881) (lf 1071931485487104008) (lf 7449976881) (lf 7449976881))) (node (node (lf 18143619751945) (lf 864777994370547742) (lf 18143619751945) (lf 18143619751945)) (node (lf 6936804533563976614036) (lf 6715425574329711493144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 7896125297933001785398) (lf 16309215443) (lf 16309215443)) (node (lf 16376496316) (lf 7674674273965792755724) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 1044917583901622294) (lf 11074183301)) (node (lf 1400995) (lf 918844280247222307) (lf 1400995) (lf 1400995)) (node (lf 855787295240175770) (lf 7822338307344378200092) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338135) (lf 1071941933398343700) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552966797) (lf 3408225) (lf 91270471270436) (lf 112711552966797)) (node (lf 59926672416781) (lf 95660598951952) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377215173) (lf 1008893186406088734) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798663) (lf 936857584546742342) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525703317) (lf 774708756306296856) (lf 8560226100085774745656) (lf 117108525703317)) (node (lf 4362477615) (lf 6346382606463792283672) (lf 4362477615) (lf 4362477615)) (node (lf 121510062301381) (lf 7527082325669036064814) (lf 121510062301381) (lf 121510062301381)) (node (lf 663601) (lf 107761266884616) (lf 663601) (lf 663601))) (node (node (lf 101165338640532) (lf 94568939094056) (lf 101165338640532) (lf 101165338640532)) (node (lf 93696104730989123407757334) (lf 7896071238244798824472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 8265105220901695832128) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293443) (lf 828740400520101902) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 114359276273686) (lf 13355786375)) (node (lf 30239321546759) (lf 116561319805012) (lf 30239321546759) (lf 30239321546759)) (node (lf 1548461) (lf 963857187447570462) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600452128) (lf 107762541953056) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 86871016292486) (lf 3449251) (lf 127554355527716) (lf 86871016292486)) (node (lf 130304007577741) (lf 963864884028997648) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035937878814244998) (lf 98964502642728) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 1108016360619688046) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830836387863) (lf 711654507528044572) (lf 134153572876356) (lf 47830836387863)) (node (lf 12886352046) (lf 7526983234382605828120) (lf 12886352046) (lf 12886352046)) (node (lf 7449862215) (lf 8265096203806836424750) (lf 7449862215) (lf 7449862215)) (node (lf 2007221) (lf 6051171644292049518604) (lf 2007221) (lf 2007221))) (node (node (lf 85837127663781805736280084) (lf 1008900880973979692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9076653869361651925142) (lf 711654505716105244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 130852286586990) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 8560081961807954444302) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 9932374036) (lf 1335429)) (node (lf 999903581552459918) (lf 954862082686738484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12416639157) (lf 7379472334386467536924) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1044920335097200652) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869320014209028) (lf 3457357) (lf 828759092217905184) (lf 79791760605869320014209028)) (node (lf 31338833174537) (lf 1008889885857349648) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 7822230222052832739358) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 891803996086911014) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398541) (lf 13086556176) (lf 127554489745446) (lf 44533509398541)) (node (lf 97318524510375) (lf 864791188308672528) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 7379481350381815316524) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735087) (lf 6493929528659879837704) (lf 8523735087) (lf 8523735087))) (node (node (lf 7895918115861830975622) (lf 89620667678748) (lf 134156391448686) (lf 7895918115861830975622)) (node (lf 93091568025196665124454420) (lf 7527046284777389129752) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223433) (lf 918833288486420532) (lf 6510223433) (lf 6510223433)) (node (lf 16443580601) (lf 6789140486433576091660) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 108861583835156) (lf 2483134469)) (node (lf 53328528777233) (lf 918839882200670272) (lf 53328528777233) (lf 53328528777233)) (node (lf 417835) (lf 819740902544556060) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 1071934784895041550) (lf 6241755165) (lf 6241755165))) (node (node (lf 42332338626571) (lf 3424599) (lf 1062958370958917664) (lf 42332338626571)) (node (lf 3154485291) (lf 774706000279355408) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 7527172388865490616350) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 12349300792) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161436819) (lf 123151745310736) (lf 8781587024572645507120) (lf 14161436819)) (node (lf 8781505959783715651726) (lf 109959619084304) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 7527172396562072010796) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909393) (lf 6789149491433807593480) (lf 909393) (lf 909393))) (node (node (lf 84626873552489231146975240) (lf 918821190502998046) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9002857885867424645268) (lf 7896017195049270280216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 963870384271835190) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800687) (lf 8560172032700990390284) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 90170020102166) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 109964250038344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575901) (lf 8265096193911231774748) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 828747553654112278) (lf 778327) (lf 778327))) (node (node (lf 918828892453707914) (lf 3539297) (lf 8560081973902582349860) (lf 918828892453707914)) (node (lf 90673421184014633310388236) (lf 109955994943504) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 1008900880973791272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 1107994370387132486) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136348821) (lf 864774695835664408) (lf 129754720993336) (lf 117110136348821)) (node (lf 3288703017) (lf 7379400274593406222360) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 7379517380278345973806) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 8781541966586139164680) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 107214061027368) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 7896107267041817853976) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 954873080621727816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 1071934784021987342) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 129752439291926) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 123153758814243) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 7084324430306089467934) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 1269792) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 783713206178758790) (lf 3359103) (lf 8707908128071660404772) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 819750793317302288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453701) (lf 100064014286888) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 7674476113383164837896) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517546404981246148614) (lf 878296495806578716) (lf 9003074065242245660740) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 711652312464211992) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407054862) (lf 7084369478396991160372) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443547829) (lf 666609712812425228) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572181645) (lf 864786790463569966) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515577) (lf 6715326497336932417564) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 792718755695558664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3440913) (lf 8781478919489890746382) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 8781388850795878055956) (lf 1335431)) (node (lf 35736342749213) (lf 98966986276916) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288703129) (lf 7084333436405832597532) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 698140415144149006) (lf 1827019) (lf 1827019))) (node (node (lf 900803497552822404) (lf 3440975) (lf 1062946276330831904) (lf 900803497552822404)) (node (lf 26940786647049) (lf 774704900767711248) (lf 26940786647049) (lf 26940786647049)) (node (lf 96716463925156082222497824) (lf 7084369466302363254814) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925283) (lf 1071947981182058534) (lf 1925283) (lf 1925283))) (node (node (lf 44533509529617) (lf 107214061027344) (lf 8707908129171172032550) (lf 44533509529617)) (node (lf 97318524477583) (lf 963870381587218448) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 7527082324569524437036) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877742) (lf 747672307484590088) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551422750854) (lf 107212987236382) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702322573461) (lf 774702707247513624) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 1008905281033994292) (lf 123709085556937) (lf 123709085556937)) (node (lf 135256306679992) (lf 6789149493632830849036) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 130851816718356) (lf 4630814725)) (node (lf 53330676293657) (lf 963875884313002048) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548459) (lf 7896071240443822080028) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 738675560972320788) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217707533) (lf 3359067) (lf 15838576672) (lf 42334217707533)) (node (lf 15772000427) (lf 864777994168942608) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 900806795349000222) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 891820488761327684) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 13087260688) (lf 134152230699056) (lf 29139004497941)) (node (lf 26941189365801) (lf 963886874261880848) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535388872717) (lf 7822338316140471222316) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726417) (lf 6789194527430081380360) (lf 7315726417) (lf 7315726417))) (node (node (lf 10330428900450345598984) (lf 963859941058854942) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 65424767508503) (lf 7379517368183718068248) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308434414017740820) (lf 8265042170506912530496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523620417) (lf 129751768203276) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 8560081966206000955414) (lf 1543626759)) (node (lf 125906229502117) (lf 1008918473160097859) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 1008892086894460956) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 1044920335768289302) (lf 778271) (lf 778271))) (node (node (lf 25840603766799) (lf 3244397) (lf 8707691955289546227748) (lf 25840603766799)) (node (lf 97318390292621) (lf 123151745089552) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 954858784151683112) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 15570526312) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230218758660702340) (lf 918841536568459288) (lf 8781713129760258621496) (lf 7822230218758660702340)) (node (lf 35737416572945) (lf 8264843990133075312664) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707800064226900869260) (lf 7822284274044454305838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 129751499767816) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 107215269134376) (lf 1286299) (lf 1286299)) (node (lf 100617327796375) (lf 7896125281440327368728) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 954875279644983372) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260681) (lf 8560027918612425900046) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3293509) (lf 747687700647411744) (lf 1122313)) (node (lf 819750800901554310) (lf 702645106632753168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228309023) (lf 8264916051025648255006) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 792723697592205339) (lf 942181) (lf 942181))) (node (node (lf 44531361898509) (lf 3473791) (lf 96768163708966) (lf 44531361898509)) (node (lf 1433647) (lf 954858784151683088) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 105561572507688) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 6051171642093026263048) (lf 7315497005) (lf 7315497005))) (node (node (lf 87421443301511) (lf 819744752848519196) (lf 130855172161606) (lf 87421443301511)) (node (lf 16308953267) (lf 819738698689347608) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 7379562419573154644020) (lf 6510223437) (lf 6510223437)) (node (lf 13798700558169410289718) (lf 81373255860236) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 990895282651873420) (lf 918829992434565166) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953558569) (lf 7822131141761518780444) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 1071941932593037320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3358995) (lf 8781587005880947834894) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 8781397857995132813332) (lf 1597579)) (node (lf 53328528793625) (lf 864791188510081078) (lf 53328528793625) (lf 53328528793625)) (node (lf 864792845495992472) (lf 7379508363183486566428) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 792718756098211854) (lf 1663131) (lf 1663131))) (node (node (lf 1138699) (lf 3375445) (lf 1044936275599491104) (lf 1138699)) (node (lf 57727112224777) (lf 864776894657298448) (lf 57727112224777) (lf 57727112224777)) (node (lf 869299194305118384) (lf 8264961087021922041886) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 891809493645049904) (lf 1876069) (lf 1876069))) (node (node (lf 82209907429036952849055752) (lf 107215269134352) (lf 8560118009296671146032) (lf 82209907429036952849055752)) (node (lf 131403519221903) (lf 918839882200645648) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560226109437932765320) (lf 8264961094718503436332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407344877742) (lf 891787497707929608) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759301653) (lf 810734798842003486) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702591025301) (lf 7822203197156533583896) (lf 134702591025301) (lf 134702591025301)) (node (lf 15034097864) (lf 7527172402059630149686) (lf 15034097864) (lf 15034097864)) (node (lf 1007731) (lf 8560081960708442816524) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 738672804677025814) (lf 13221568645)) (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 1564827) (lf 7822320292945868685340) (lf 1564827) (lf 1564827)) (node (lf 1810637) (lf 891797948303196180) (lf 1810637) (lf 1810637))) (node (node (lf 95118293049483) (lf 3490139) (lf 1071984262045827104) (lf 95118293049483)) (node (lf 1417261) (lf 963857187447488528) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 7896161313535881281566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 13153894427) (lf 1892455) (lf 1892455))) (node (node (lf 86321931657363) (lf 711652308504789016) (lf 7305793459875714990136) (lf 86321931657363)) (node (lf 35737416622121) (lf 117656200593424) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939109294114947084) (lf 954857687458938924) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315529777) (lf 8781442887394336833544) (lf 7315529777) (lf 7315529777))) (node (node (lf 101715094462601) (lf 1008913529518686238) (lf 101715094462601) (lf 101715094462601)) (node (lf 93694038668630720082395158) (lf 819738703521300504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 8265060184905422045248) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 82472901722126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 107762206408726) (lf 4765048839)) (node (lf 1026919682161262724) (lf 963886874261880899) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12685058221) (lf 864777994169024542) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 96760244731931) (lf 14967038111) (lf 14967038111))) (node (node (lf 81604190059559036492267526) (lf 3277173) (lf 8707745998485074772004) (lf 81604190059559036492267526)) (node (lf 130303739125901) (lf 864785690750451728) (lf 130303739125901) (lf 130303739125901)) (node (lf 127007083520135) (lf 819754091852234792) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 16510050422) (lf 15503777959) (lf 15503777959))) (node (node (lf 17044108140563) (lf 1008913529116033048) (lf 8707800059272789360708) (lf 17044108140563)) (node (lf 106114751783085) (lf 6641539518842936737816) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747527) (lf 7896107279136445759534) (lf 7449747527) (lf 7449747527)) (node (lf 2007283) (lf 8707908112678497615880) (lf 2007283) (lf 2007283))) (node (node (lf 1286173) (lf 810742501865848876) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 8265096191712208519192) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104419007622332438) (lf 963886876946251860) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244301) (lf 8560036925811680657422) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3293511) (lf 1044925280483049504) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 783709901133381648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 7379481342685233922078) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 891802896575283236) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26940249612303) (lf 89620398407696) (lf 8560118003799113007142) (lf 26940249612303)) (node (lf 25841409253391) (lf 819754091852234768) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 1008918473160097832) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 78074452492296) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118207768879239) (lf 878307490923020316) (lf 129756331606096) (lf 118207768879239)) (node (lf 31339638579221) (lf 954846689523728408) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436416017) (lf 8265006135112823734324) (lf 5436416017) (lf 5436416017)) (node (lf 16577781975) (lf 747674506507845644) (lf 16577781975) (lf 16577781975))) (node (node (lf 86440483642843358226989070) (lf 1008901980485607470) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35737953542169) (lf 774704900767809564) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 738675560435449868) (lf 1007709) (lf 1007709)) (node (lf 3490073) (lf 135249460641806) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1106053) (lf 3473693) (lf 747678904554356756) (lf 1106053)) (node (lf 855771350710796430) (lf 900818886352986164) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11511056563710483300376) (lf 85770363011100) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 679963) (lf 891797947766325260) (lf 679963) (lf 679963))) (node (node (lf 79791760605864921497911300) (lf 3375437) (lf 11140382752) (lf 79791760605864921497911300)) (node (lf 31339370061863) (lf 918817891967762448) (lf 31339370061863) (lf 31339370061863)) (node (lf 12819292319) (lf 783713205037154334) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 792724804284579878) (lf 1876131) (lf 1876131))) (node (node (lf 44531361882121) (lf 86865915133968) (lf 108862791794726) (lf 44531361882121)) (node (lf 91277957880799342247591950) (lf 963869282075574288) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147973) (lf 117656200593448) (lf 128106595147973) (lf 128106595147973)) (node (lf 1067481769849749676) (lf 81372987424776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171532423) (lf 963856087936163868) (lf 130857722298476) (lf 118208171532423)) (node (lf 93089501971846011145191444) (lf 6641602569237720039448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 900818889976905780) (lf 6510223437) (lf 6510223437)) (node (lf 16577896681) (lf 1071933684510359564) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 872488965) (lf 3162407) (lf 8781478922788425629716) (lf 872488965)) (node (lf 35736342732825) (lf 900825483422752832) (lf 35736342732825) (lf 35736342732825)) (node (lf 516147) (lf 7379517370382741323804) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 10403037198) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624270987) (lf 3539285) (lf 936857579513495584) (lf 13624270987)) (node (lf 89464347826477860678582280) (lf 1008892084880637968) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 565315) (lf 7896071241543333707806) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1107982275759226928) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161191059) (lf 116559171977232) (lf 108863462883376) (lf 14161191059)) (node (lf 7010555477762724118670) (lf 918844280247222288) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7181279307) (lf 7896071249239915102252) (lf 7181279307) (lf 7181279307)) (node (lf 909417) (lf 6493992579054663139336) (lf 909417) (lf 909417))) (node (node (lf 31338296188949) (lf 878307491057238046) (lf 31338296188949) (lf 31338296188949)) (node (lf 9002857885867424759972) (lf 7084360455804573614104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 8265060179407863906358) (lf 14430134419) (lf 14430134419)) (node (lf 16376365244) (lf 8781478918390379118604) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 1071939182068498454) (lf 13221666949)) (node (lf 1466531) (lf 918844288233209928) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 8265060165114212745244) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 738675561106538518) (lf 794719) (lf 794719))) (node (node (lf 774704907278172292) (lf 3440993) (lf 8707610890496253411364) (lf 774704907278172292)) (node (lf 59926403915789) (lf 98959536488464) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 783720896249823272) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 13288824902) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190661) (lf 810737553325326360) (lf 8707800052675719594040) (lf 99516071190661)) (node (lf 3288719377) (lf 6420169582758764707864) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 7822230230848925761582) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577299093589848621104) (lf 8707745983091911983112) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 828746454143238280) (lf 107213926793256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730988573316399126) (lf 8265006119719660945432) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990909030104334484) (lf 963875881829974080) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3350935) (lf 936826793187606542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 8781587010278994346006) (lf 10134610055)) (node (lf 88858040197222780681601030) (lf 117658683949142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548445) (lf 1008893184392364062) (lf 1548445) (lf 1548445)) (node (lf 123709958095056) (lf 107760394469408) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95667109314694) (lf 3187075) (lf 129753378816036) (lf 95667109314694)) (node (lf 130303739076749) (lf 1008900880973791248) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 864791188308672552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 5460866824533992112136) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832447000599) (lf 878288799225069596) (lf 135253084520516) (lf 47832447000599)) (node (lf 12886352044) (lf 7822131139562495524888) (lf 12886352044) (lf 12886352044)) (node (lf 7449665551) (lf 954858786970566702) (lf 7449665551) (lf 7449665551)) (node (lf 16443547861) (lf 6493893502061884063756) (lf 16443547861) (lf 16443547861))) (node (node (lf 85837127663781805736280076) (lf 94568939765804) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9076626847213796245654) (lf 6346391615862070296604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 698134917183275016) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244303) (lf 8781442890692871716878) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1071938082556870676) (lf 1597573)) (node (lf 8191210140077751713934) (lf 963869287243235380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 7895981168451274506268) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 1071933684510318604) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370119) (lf 3539277) (lf 936845484885409824) (lf 110511187370119)) (node (lf 57728185999399) (lf 83571339624464) (lf 57728185999399) (lf 57728185999399)) (node (lf 35737953509409) (lf 7896017198347805163550) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892515) (lf 936839992360697894) (lf 1892515) (lf 1892515))) (node (node (lf 26940249612297) (lf 94568939094032) (lf 129753513033766) (lf 26940249612297)) (node (lf 97318524510351) (lf 900819985864507408) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147913) (lf 8264925065921484406828) (lf 128106595147913) (lf 128106595147913)) (node (lf 909359) (lf 82472499068936) (lf 909359) (lf 909359))) (node (node (lf 7896026205551489900690) (lf 85770363232284) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93091568025198314593222676) (lf 7822194189957278826520) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750363153) (lf 7896161325630509187124) (lf 53331750363153) (lf 53331750363153)) (node (lf 16510779624) (lf 90169349013516) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 114359142055956) (lf 4630618117)) (node (lf 53330676293661) (lf 918841539252813888) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178124558540946620442) (lf 7379562406379015110684) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 1098963530759962638) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957888523) (lf 3473751) (lf 13959299104) (lf 24740957888523)) (node (lf 90068884478223274941366282) (lf 783713199668314128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 7822320294045380313118) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1044936279022436408) (lf 15638241445) (lf 15638241445))) (node (node (lf 7748434236364146507923) (lf 123158389325840) (lf 127555160834096) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 954875276826345488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 7896107278036934131756) (lf 1679437) (lf 1679437)) (node (lf 909361) (lf 7674593206973476683784) (lf 909361) (lf 909361))) (node (node (lf 10330320810210796666888) (lf 918841536971112478) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1499191) (lf 8264952076524132401176) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 1008906380545622070) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 115457101795695841518534718) (lf 108861046964236) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543577607) (lf 3473717) (lf 91269531746326) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 954875282128011340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 954848891365916700) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 891797948437413910) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046286980775231620) (lf 3162467) (lf 8707655926492527198244) (lf 7527046286980775231620)) (node (lf 90673421238059478307651596) (lf 112155286634512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 94566456066088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 13959913552) (lf 15638257863) (lf 15638257863))) (node (node (lf 6641530511650192507012) (lf 900803493190197272) (lf 130854232637496) (lf 6641530511650192507012)) (node (lf 35737416605713) (lf 7526974227183351070744) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629901) (lf 8264961095818015064110) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880243) (lf 114358336749576) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 98966985670696) (lf 237595) (lf 237595)) (node (lf 101717107859607) (lf 8265042148516679974936) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653250196) (lf 963880279876485192) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3547567) (lf 6125057700878335901710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 130851950936086) (lf 13355901063)) (node (lf 100617059360903) (lf 123156242088032) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 7379472335485979164702) (lf 4362592287) (lf 4362592287)) (node (lf 15101313232) (lf 127553751547936) (lf 15101313232) (lf 15101313232))) (node (node (lf 9346855575561) (lf 3383707) (lf 8781695104366632828964) (lf 9346855575561)) (node (lf 8707709976289488486540) (lf 864786790262095888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 900825483422728232) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 76974940848136) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421443301523) (lf 783715955829489692) (lf 114362497499206) (lf 87421443301523)) (node (lf 12148170899) (lf 774702701744554008) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407022094) (lf 7379517383576880857140) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443416757) (lf 6051198665889813790732) (lf 16443416757) (lf 16443416757))) (node (node (lf 846763051944411276) (lf 900815587817930787) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953558581) (lf 7084261378811794538524) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 828747552714588168) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3457297) (lf 107761669537806) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 9076536755975767752724) (lf 1597575)) (node (lf 53328528793629) (lf 98964502765620) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953526453) (lf 8264925057125391384604) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 85221680873486) (lf 1826971) (lf 1826971))) (node (node (lf 109960357789828) (lf 3457359) (lf 1071953475719790624) (lf 109960357789828)) (node (lf 57727649128485) (lf 783712100156669968) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691389105) (lf 7379517371482252951582) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 1107976778201088038) (lf 1990851) (lf 1990851))) (node (node (lf 82209907356971112272592904) (lf 98966985670672) (lf 8781695105466144456742) (lf 82209907356971112272592904)) (node (lf 131403519221927) (lf 1008906378532012048) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 8264952087519248678956) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407344877742) (lf 792708304429383688) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1253401) (lf 774708756708950046) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 7084333434206809341976) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 7379562420672666271798) (lf 123159329734856) (lf 123159329734856)) (node (lf 16510681272) (lf 6789194529629104635916) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 135249863294996) (lf 9463472261)) (node (lf 53330676293649) (lf 963875879145463872) (lf 53330676293649) (lf 53330676293649)) (node (lf 1548443) (lf 8265006121918684200988) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 747682760227078164) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217805837) (lf 3391835) (lf 15972810784) (lf 42334217805837)) (node (lf 11745452171) (lf 900806791724777488) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 7822338308443889827870) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 936856480001851419) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190542357) (lf 734172511369134104) (lf 135251742343216) (lf 46731190542357)) (node (lf 35737416622125) (lf 1008922871206674448) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 8265060173910305767468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315726385) (lf 7674638242969750470664) (lf 7315726385) (lf 7315726385))) (node (node (lf 10330428900450345582600) (lf 963857187447791646) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 65424633258023) (lf 7527091320773662916632) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726246480931749908) (lf 900825487046672448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 794689) (lf 130851279847436) (lf 794689) (lf 794689)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 8781442895090918227990) (lf 2617368583)) (node (lf 810742502000967812) (lf 112161125810252) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559213) (lf 774706000279437342) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 1071941933532561430) (lf 8523603999) (lf 8523603999))) (node (node (lf 2080514063) (lf 3285391) (lf 8781478931584518651940) (lf 2080514063)) (node (lf 130304007577771) (lf 8456044560) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839069255) (lf 963865983540641832) (lf 5839069255) (lf 5839069255)) (node (lf 16040911015) (lf 15838961772) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957683957892) (lf 954852741401444376) (lf 108864805060676) (lf 7822230220957683957892)) (node (lf 4362477609) (lf 702645113209454616) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132620) (lf 7896071250339426730030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1675403390463279156) (lf 130851011411976) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1302683) (lf 123158389325864) (lf 1302683) (lf 1302683)) (node (lf 135801968418983) (lf 8265060162915189489688) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672326) (lf 8265105227498765598796) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293449) (lf 8781388847497343172622) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852209159) (lf 3342661) (lf 792723697592205344) (lf 40133852209159)) (node (lf 1035927981531652258) (lf 711652306021711888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341879) (lf 774706005782396958) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 792723704772952100) (lf 827459) (lf 827459))) (node (node (lf 18143082831881) (lf 3506559) (lf 8560081975002093977638) (lf 18143082831881)) (node (lf 26941189316623) (lf 963865983540641808) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 963880277192015912) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 6124958618387998687240) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615985504407) (lf 819740898585133084) (lf 134153707094086) (lf 100615985504407)) (node (lf 8929043885775664726162) (lf 864774695634141208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 663629) (lf 7527136372163099492404) (lf 663629) (lf 663629)) (node (lf 113039213249465437307715638) (lf 8781316788803793485836) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 8117414155484147122316) (lf 918841538044854318) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953558553) (lf 7895918118056491204636) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 698136016963354636) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 127552879132686) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335443) (lf 3227941) (lf 9076545763175022510100) (lf 1335443)) (node (lf 35736342749201) (lf 900819985864613942) (lf 35736342749201) (lf 35736342749201)) (node (lf 516157) (lf 7896017197248293535772) (lf 516157) (lf 516157)) (node (lf 999920077649821850) (lf 828747553117241358) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1006739467) (lf 3391829) (lf 1071957873766367264) (lf 1006739467)) (node (lf 31339370061833) (lf 900805692213133328) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115624304824) (lf 819742002056183838) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258181) (lf 936845489918836784) (lf 7047258181) (lf 7047258181))) (node (node (lf 1543675923) (lf 109955995164688) (lf 8707691961886615994416) (lf 1543675923)) (node (lf 96218744414351) (lf 954868679756480528) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044945627757707400) (lf 819749698637578284) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976937) (lf 936823494652723208) (lf 7449976937) (lf 7449976937))) (node (node (lf 18143619768329) (lf 819744752982736926) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996881045) (lf 7895990173451506008088) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 7896107283534492270646) (lf 123159329734856) (lf 123159329734856)) (node (lf 1007723) (lf 8707655913298387664908) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 792716001010778134) (lf 10000375941)) (node (lf 352291) (lf 105564056043584) (lf 352291) (lf 352291)) (node (lf 1466539) (lf 7896107269240841109532) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 936833944576983060) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093899) (lf 3539291) (lf 6494001601647080685604) (lf 112710479093899)) (node (lf 59926403964965) (lf 1008893184392282128) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115941660810297348) (lf 8265096195010743402526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 13154607172) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190675) (lf 878288798956634136) (lf 7674728341350577111096) (lf 99516071190675)) (node (lf 26941189333009) (lf 123153758814224) (lf 26941189333009) (lf 26941189333009)) (node (lf 100344827939109294114897932) (lf 963864886713696300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 860241) (lf 101164197019656) (lf 860241) (lf 860241))) (node (node (lf 101715094446217) (lf 89620801896478) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407855654) (lf 7379562404179991855128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 918839885556187200) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195139) (lf 738668406630514702) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 8560172038198548529174) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 900806791724859422) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 96767425511456) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911371) (lf 3252619) (lf 108862657576996) (lf 96217938911371)) (node (lf 97318390243469) (lf 900814488306286608) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023044231) (lf 864790088797028392) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 1071984265065775208) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238247673875) (lf 83571339976728) (lf 127556503011396) (lf 30238247673875)) (node (lf 105564995961004) (lf 6715326495137909162008) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436399631) (lf 900815591442022446) (lf 5436399631) (lf 5436399631)) (node (lf 16443662517) (lf 8781695088973470040072) (lf 16443662517) (lf 16443662517))) (node (node (lf 18143888187405) (lf 864785697394393132) (lf 18143888187405) (lf 18143888187405)) (node (lf 135801968320663) (lf 954846692342661144) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248573974) (lf 1008922873220038740) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260685) (lf 6789194530728616263694) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40134926016521) (lf 3375433) (lf 1062939679260966944) (lf 40134926016521)) (node (lf 26940786663461) (lf 810731499300257808) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575607) (lf 7527055295275178770462) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 11007123492) (lf 1892581) (lf 1892581))) (node (node (lf 44532435656719) (lf 107212584452112) (lf 8707691956389057855526) (lf 44532435656719)) (node (lf 34637770711055) (lf 864790088797028368) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874249) (lf 112158642372648) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 8559928836122088685576) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782161559) (lf 900805692213452828) (lf 130855843250256) (lf 118209782161559)) (node (lf 29140480991253) (lf 963853888912687128) (lf 29140480991253) (lf 29140480991253)) (node (lf 794705) (lf 864790092957876276) (lf 794705) (lf 794705)) (node (lf 16577781943) (lf 792710503452639244) (lf 16577781943) (lf 16577781943))) (node (node (lf 86441664234464075638292494) (lf 95668451393582) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 31339638497305) (lf 783712100156768284) (lf 31339638497305) (lf 31339638497305)) (node (lf 778323) (lf 747682759690207244) (lf 778323) (lf 778323)) (node (lf 3522841) (lf 8781695092272004923406) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1138821) (lf 3490077) (lf 792714901499150356) (lf 1138821)) (node (lf 999886538786652302) (lf 918833290969448500) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719541) (lf 6641602571436743295004) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 936833944040112140) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79791760605869319544422404) (lf 3391821) (lf 1044926379994693664) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 954846689523597328) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819226783) (lf 7084360459103108497438) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 828753601303609382) (lf 1925351) (lf 1925351))) (node (node (lf 26940249612301) (lf 107212987154448) (lf 8560226090190170095654) (lf 26940249612301)) (node (lf 91277957943850287122169870) (lf 1008905279020367888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 123153758814248) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 675614713043927048) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 1008895937198424092) (lf 134156257230956) (lf 118209782210711)) (node (lf 93091568025198314593337380) (lf 7084324427007554584600) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395921) (lf 7896125296833490157620) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896633) (lf 1098955282677235724) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 107762072190996) (lf 2483101701)) (node (lf 53328528777241) (lf 900827140743299136) (lf 53328528777241) (lf 53328528777241)) (node (lf 516139) (lf 7896026204447548293148) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 1044920335231418382) (lf 6241820749) (lf 6241820749))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 13288128544) (lf 7453250302387237781643)) (node (lf 89464347826477860678565896) (lf 85770362912784) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 581699) (lf 8265006123018195828766) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 891813891691561016) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 116553870237712) (lf 114361021104176) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 963880277192015888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 8265006130714777223212) (lf 15772262603) (lf 15772262603)) (node (lf 7449944145) (lf 90169080578056) (lf 7449944145) (lf 7449944145))) (node (node (lf 31337759285257) (lf 900806791725080606) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424759956) (lf 7379508360984463310872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 918834387998048310) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15839494332) (lf 9076626823570268815372) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 13221798021) (lf 3522863) (lf 1107967979624333334) (lf 13221798021)) (node (lf 29140078370853) (lf 954873077803057219) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 918820094346887196) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 747682760361295894) (lf 8523620447) (lf 8523620447))) (node (node (lf 918820095354028164) (lf 3473761) (lf 6789194542823244169252) (lf 918820095354028164)) (node (lf 90671650296583557193433100) (lf 100059182333968) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 864785690750451752) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 1044943975603830854) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 810731500307120152) (lf 8781587028970692018232) (lf 117108257235077)) (node (lf 35737416605737) (lf 6641530511643681980440) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724033677) (lf 8264952088618760306734) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986913395) (lf 8781532959386884407304) (lf 7986913395) (lf 7986913395))) (node (node (lf 101165338640520) (lf 95660598951971) (lf 101165338640520) (lf 101165338640520)) (node (lf 101717107957927) (lf 864774699795087384) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 1008911878103760960) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3449251) (lf 9529720846) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 9076734915458884042774) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 117656200593475) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 86869874638878) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 108862053597216) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95668115988618) (lf 3219847) (lf 130852890460196) (lf 95668115988618)) (node (lf 6936768500368374268044) (lf 94566456066064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575395639430) (lf 963870381587218472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241481) (lf 630578716770140168) (lf 15638241481) (lf 15638241481))) (node (node (lf 30238650327059) (lf 89620666974236) (lf 8707908145663846449220) (lf 30238650327059)) (node (lf 1466419) (lf 7895918115857467949080) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054918) (lf 963865986225324078) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443547829) (lf 7674485122781442850828) (lf 16443547829) (lf 16443547829))) (node (node (lf 85837127663780156267462668) (lf 94566456254508) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076653869361651826838) (lf 6420178592157042720796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 85221278220296) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375377) (lf 9076590795872761413646) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 6493992585651732906004) (lf 1138823)) (node (lf 18144022470681) (lf 1008905283517022260) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526455) (lf 8264916049926136627228) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 1071941932861472780) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370117) (lf 3359055) (lf 11811553312) (lf 110511187370117)) (node (lf 57727112241161) (lf 711654505045000208) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362543153) (lf 8264952079822667284510) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 11141341222) (lf 1990891) (lf 1990891))) (node (node (lf 44532435656713) (lf 94562496643088) (lf 130853024677926) (lf 44532435656713)) (node (lf 131403519221931) (lf 918834384642424848) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035269) (lf 783720901618548780) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735087) (lf 8781325793804024987656) (lf 8523735087) (lf 8523735087))) (node (node (lf 7896026202252887867526) (lf 107212853723164) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973740197) (lf 7895981166252251250712) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436416017) (lf 8265096207105371308084) (lf 5436416017) (lf 5436416017)) (node (lf 135256306679992) (lf 8707601870102859120652) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 127553281785876) (lf 2483200005)) (node (lf 35736342700049) (lf 954868685058244672) (lf 35736342700049) (lf 35736342700049)) (node (lf 1564861) (lf 7527136358968959959068) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1107970730014720014) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957921293) (lf 3490135) (lf 1071971067906097184) (lf 24740957921293)) (node (lf 11745468587) (lf 810734797835190288) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 7896107270340352737310) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1071957876786708536) (lf 16443613413) (lf 16443613413))) (node (node (lf 1220629) (lf 10939777040) (lf 129754184122416) (lf 1220629)) (node (lf 8781505959233624260750) (lf 1008918473160097808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 8265042159511796252716) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 91268592222216) (lf 7449747505) (lf 7449747505))) (node (node (lf 10330428900450345598996) (lf 954852741804097566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772698647) (lf 810731504266543128) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200348022960848916) (lf 7527172407557188288576) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1040481) (lf 114358605185036) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 7674638250666331865110) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 954875276826345539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 8265105201110486532124) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 936833944711200790) (lf 6376054815) (lf 6376054815))) (node (node (lf 918828892453707908) (lf 3211625) (lf 8781442902787499622436) (lf 918828892453707908)) (node (lf 90673421238059478307602444) (lf 116553870016528) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670170696942895236) (lf 810743593928343592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 1044949473161969744) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822122132367603810436) (lf 918823944382414872) (lf 8707908139066776682552) (lf 7822122132367603810436)) (node (lf 4362477613) (lf 7822122132363240767512) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 819750798149206062) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16309182643) (lf 8560226073697495678984) (lf 16309182643) (lf 16309182643))) (node (node (lf 253979) (lf 100066497314856) (lf 253979) (lf 253979)) (node (lf 135802102669479) (lf 900803496814116888) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1008916276150272072) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 6493992582353198022670) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 135249997512726) (lf 13356032135)) (node (lf 127005875364007) (lf 123153758814275) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523358271) (lf 7527046288075924013086) (lf 8523358271) (lf 8523358271)) (node (lf 15101296848) (lf 130852286480416) (lf 15101296848) (lf 15101296848))) (node (node (lf 18143082831885) (lf 3408255) (lf 6789194543922755797030) (lf 18143082831885)) (node (lf 8707709974640019669132) (lf 900815587817930768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 40136939708425) (lf 918839882200645672) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 8781280757807751200776) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615582834835) (lf 878297595318222876) (lf 127556637229126) (lf 100615582834835)) (node (lf 16308936883) (lf 783709901133512728) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879004368910) (lf 8264961099116549947444) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543))) (node (node (lf 990878240020267148) (lf 900815593925050414) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 31339772813353) (lf 7379409283991684235292) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108003719927611542) (lf 10402988040) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3490065) (lf 108861181181966) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3277089) (lf 8560036929110215540756) (lf 1204363)) (node (lf 18144022437905) (lf 107214464335924) (lf 18144022437905) (lf 18144022437905)) (node (lf 12416622745) (lf 783712105525526556) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715))) (node (node (lf 109961364447366) (lf 3490127) (lf 936849882931986464) (lf 109961364447366)) (node (lf 31338833158153) (lf 810733698323546128) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 7822239229252087496734) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 828759098861748272) (lf 1990819) (lf 1990819))) (node (node (lf 82209907429036952849072140) (lf 105564055535632) (lf 7674674293757002055728) (lf 82209907429036952849072140)) (node (lf 105015240155279) (lf 100064014286864) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249747652) (lf 810742499382820908) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040935598) (lf 828737101985218568) (lf 16040935598) (lf 16040935598))) (node (node (lf 18143619768341) (lf 878297595452440606) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 7379481339386699038744) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027423944) (lf 8265006136212335362102) (lf 14027423944) (lf 14027423944)) (node (lf 16376463544) (lf 7674638245168773726220) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 9076843000750429503508) (lf 10000343173)) (node (lf 87045020344130017658339344) (lf 1008911880586788928) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1564851) (lf 864776898818342940) (lf 1564851) (lf 1564851)) (node (lf 1810645) (lf 792718756500865044) (lf 1810645) (lf 1810645))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 16375513120) (lf 80999653353768227677749252)) (node (lf 15772016811) (lf 918821190502694928) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 8265060166213724373022) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 936856485035114564) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801155093) (lf 702645109250031640) (lf 8707908134668730171440) (lf 46732801155093)) (node (lf 26941189365777) (lf 116556688949264) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344237589254090412032012) (lf 918828890439909420) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893009) (lf 96766150443016) (lf 893009) (lf 893009))) (node (node (lf 84122774184073) (lf 1008895937332641822) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424633258007) (lf 7822239225953552613400) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262509764628) (lf 7822338327135587500096) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 211114689036352) (lf 6051198666989325418510) (lf 211114689036352) (lf 211114689036352)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 101165136543766) (lf 2617434119)) (node (lf 1026919682631049378) (lf 112158642372675) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953559197) (lf 783713199668396062) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 90170355646496) (lf 15101321431) (lf 15101321431))) (node (node (lf 3154255887) (lf 3457393) (lf 7305793448880598712356) (lf 3154255887)) (node (lf 95119232770189) (lf 783720896249823248) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 1008901980485435432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 15973179502) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309060) (lf 954846689523949592) (lf 8781541999571487998020) (lf 7822230220957885309060)) (node (lf 3288670225) (lf 711652306692849688) (lf 3288670225) (lf 3288670225)) (node (lf 8707854107422429315212) (lf 8265006131814288850990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1675403390463148084) (lf 134149546344456) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1269907) (lf 8456265768) (lf 1269907) (lf 1269907)) (node (lf 105015642742935) (lf 918817895323631640) (lf 105015642742935) (lf 105015642742935)) (node (lf 12617996332616565440534) (lf 963882478899740748) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3178765) (lf 6494001589552452780046) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852209157) (lf 3162439) (lf 828752495148040224) (lf 40133852209157)) (node (lf 1035923583015338118) (lf 83565568262160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228243487) (lf 6641611579735509680158) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 828752501791981604) (lf 843843) (lf 843843))) (node (node (lf 26939175854089) (lf 3539327) (lf 7674674288259443916838) (lf 26939175854089)) (node (lf 61026184060967) (lf 1008901980485435408) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 1008916274136809512) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726093) (lf 6493893499862860808200) (lf 15906726093) (lf 15906726093))) (node (node (lf 118208171548823) (lf 864780749122306076) (lf 8781695123058330501190) (lf 118208171548823)) (node (lf 1482805) (lf 900803493189976088) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 7822284277342989189172) (lf 5436448785) (lf 5436448785)) (node (lf 16577880279) (lf 675616912067182604) (lf 16577880279) (lf 16577880279))) (node (node (lf 1302559) (lf 954858784151855150) (lf 1302559) (lf 1302559)) (node (lf 31339772715033) (lf 8264852999531353325596) (lf 31339772715033) (lf 31339772715033)) (node (lf 761939) (lf 698140415009931276) (lf 761939) (lf 761939)) (node (lf 3408153) (lf 129751902421006) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597587) (lf 3260709) (lf 6789194534027151147028) (lf 1597587)) (node (lf 53328528793617) (lf 918834384642531382) (lf 53328528793617) (lf 53328528793617)) (node (lf 499763) (lf 8264952078723155656732) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 882790748645785614) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3424597) (lf 891820483057057824) (lf 9597722763)) (node (lf 57728186064937) (lf 918820090991050768) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115624304816) (lf 7379562407478526738462) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258149) (lf 11812429872) (lf 7047258149) (lf 7047258149))) (node (node (lf 82814444134824463330082835) (lf 109964249595920) (lf 8781478938181588418608) (lf 82814444134824463330082835)) (node (lf 131403384971431) (lf 963875879145439248) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476249747592) (lf 7379562415175108132908) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 909421) (lf 9127067656) (lf 909421) (lf 909421))) (node (node (lf 31338296188951) (lf 819741998096760862) (lf 31338296188951) (lf 31338296188951)) (node (lf 134702859460773) (lf 8264925054926368129048) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 8265042165009354391606) (lf 5839167571) (lf 5839167571)) (node (lf 16443613373) (lf 8781442889593360089100) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 11074117765) (lf 3408175) (lf 828744798566613014) (lf 11074117765)) (node (lf 1351843) (lf 105561572532288) (lf 1351843) (lf 1351843)) (node (lf 1466523) (lf 8265042150715703230492) (lf 1466523) (lf 1466523)) (node (lf 1810589) (lf 10403086356) (lf 1810589) (lf 1810589))) (node (node (lf 112711552835723) (lf 3318163) (lf 7231871364596804927524) (lf 112711552835723)) (node (lf 26941055082509) (lf 86869874556944) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 954849990877544478) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 1044942876092203076) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657349) (lf 89620398538776) (lf 107764488110136) (lf 86321931657349)) (node (lf 3288719401) (lf 5829873772398985314328) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082885) (lf 1008900882987483180) (lf 114912724082885) (lf 114912724082885)) (node (lf 860209) (lf 8560117987306438590472) (lf 860209) (lf 860209))) (node (node (lf 828746454143238280) (lf 86869874860062) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123407855638) (lf 7527136356769936703512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 8265096213702441074752) (lf 121510330671253) (lf 121510330671253)) (node (lf 3219847) (lf 747675606019473422) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 8707745990788493377558) (lf 10134560903)) (node (lf 1368103) (lf 116559172321364) (lf 1368103) (lf 1368103)) (node (lf 1548469) (lf 918821190502776862) (lf 1548469) (lf 1548469)) (node (lf 6510321697) (lf 96765278027808) (lf 6510321697) (lf 6510321697))) (node (node (lf 96217938911367) (lf 3309943) (lf 8560181053094384680996) (lf 96217938911367)) (node (lf 130304007577765) (lf 918828887084204048) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575462789314) (lf 918833285130780712) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 1099005862830047336) (lf 1908841) (lf 1908841))) (node (node (lf 17044108140551) (lf 107212585287704) (lf 129755526299716) (lf 17044108140551)) (node (lf 11879694508) (lf 7084261376612771282968) (lf 11879694508) (lf 11879694508)) (node (lf 7449747471) (lf 8265060175009817395246) (lf 7449747471) (lf 7449747471)) (node (lf 2007269) (lf 5460875833932270125068) (lf 2007269) (lf 2007269))) (node (node (lf 85835946946058649289785356) (lf 954857689941966892) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7010591510958326464662) (lf 963853891597418520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 90170356359204) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293453) (lf 7674638246268285353998) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926082057) (lf 3408201) (lf 792724797103849504) (lf 40134926082057)) (node (lf 31338833174565) (lf 819738698689216528) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575599) (lf 7822203200455068467230) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1044925283906158628) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398543) (lf 89620666875920) (lf 8781478932684030279718) (lf 44533509398543)) (node (lf 61026049777679) (lf 900818886352863248) (lf 61026049777679) (lf 61026049777679)) (node (lf 12101424440460528091144) (lf 1008922871206674472) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906676909) (lf 8781289765007005958152) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488019) (lf 918841536836894748) (lf 129757942218856) (lf 100615985488019)) (node (lf 31339638464533) (lf 1008889885857480728) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223377) (lf 7527172400960118521908) (lf 6510223377) (lf 6510223377)) (node (lf 16577650871) (lf 828739301008474124) (lf 16577650871) (lf 16577650871))) (node (node (lf 86441664369572614550798358) (lf 107214061682734) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953443865) (lf 810733698323644444) (lf 35737953443865) (lf 35737953443865)) (node (lf 778315) (lf 792718755963994124) (lf 778315) (lf 778315)) (node (lf 3375389) (lf 675621310113693716) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p31895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc27352b990e2020a045c01701990226375870480030224000808aa56f0f3c13c52b58fde203292cc2b7088521c692c8870a56707a40aa52b184761b141dc8268a55f08ec3638268a55b1b3c2de52ab85ea099a169c2e105a6110a954c8bf10554a9e347871a8be30bdc13345ef8bde18442f852a580de47da94fc5a10bd920962568824904f0ee441347d58d86174c26b43e7917e1f521f2c3e5086e0f9a017c239005d209e11d929e8fcb036c41388dd0fc94a8e004800503114a86002818aa53f1afc02b826889bf12bc26f47f591aa1fd21d5c06909c50ea61d5843107514a76316929b8cae199a457c06f115d4a660bb865b0bd94a5e84c8191834e402a0c6c1910022063294ac23f007e09525d8c3fd07de0fe45d8419ba01642640cd9040a52704840a640bd802e02f48d6483991b220e2371c6bd0dc516ee2dd861ca5231bac389528f813e0312946c48307bd451e090818aa28b450c8a3871d22894a2e1f68bc4a513221c4748890a50f1ebc5b55285890212727cbc0b318893d9e09081529ecb3d947cb8f67020e3f7a941c09f01c94a0604f80e0a4ff027c06452798f5e2f1a918cb91042e31ca8dcc1d52372187229ec47f0a7923de256862d0c5e1342337d23124f119b633786090cd9219e47b842d10de219a93ec3bf24f723c442bc8e310ad49e693c8b5304222da293cc21704462fda93bd27724f208d410f8b5ea4f349dc5b4821d178949de10b8231045e329a0f9c1d303e548be9178235046208ac5a452758cb2199a939d273045e08741148b3ea4e749cc5a4821116bd49ce10b822317d93e5e07d80ef1f2d49c604f80c6a4df07640e980c6a4db027c0714f6581fa04240898f64a4d7090c1588020a4d329d453982151515499e23f8498a4cb004c34c48db91aa236a931c36b0885498621a844105cd497e12086d50d31497638c87cea4b7021440dc81b24b3239c3e852578022005c071489f91c6227a92ac213155112ee25284ba90ef239443b5253a4a64954843827d20f5495614a828920e5494e83a9091050641fa928c60f0c361542125c2390495493e6168bef04322d2a049c05f0125043e080810f021a3e5a926ca7504262a02925c3250e2949265448a7f02d229d2923ce6d1c82068c0cb8df100be394a922c4a50d3a13dc25d524385aa110a017c37f0d3e00bc1265241a482042c0788fc4a4833d8407f8f80a47f1db43d2523d8242053a91dc209090e1c5a067c1770cb60832065c0cb000e033a466c485119948e631a84bf0aa148de0e7847302c207fa91ac1cf08ee0364100420983aa082229ec2af06b60caa29cc5390bf214f2919c6370ec21ea2918c2310456087c59f522fa45e2d4c1148bc4a45f088c1178c34894718ec3d341578f4a1e9c3a486af0d3105460a8800902ad128611f80390d6e0e6412d4099894610bc25040978132001404b47bf808a132a3dec0030f7e1ef2915c06d2455473e1ad91cea45b23143fcc8e30ff148ae25785e70dae139a914c6ab0991489e35686e8a44b1a7c1255223848209da2dec2410b79488612086db04ed16f61e682788b7316e42de861ca43f09043678276a43b02bc666521b86d60f8290cc04502a52176906885c90bf235442f4273848209ca90bc4ad047e011c01052158b421872909c5051045233e46786e2a42338a430e48cfa41a233a907c6b9008e1332439c8bf10e54836473881aa4170fb45b852098a12208e36691fe8f8b048c22143118f8a208a053c1d9014d0c2e188830b0885481e05280e289c312bc27051ff895e138a8fbc4af23fd202e8fb880aa40b15a4901c7c9102148063758710a3ff1b6c27151fd8db209e28fdc5930ccd465e3199196a3f311840f851f791da23020f8c63903e147d631a85c4a3e71b5c8f8c4af09cd47be25786db09cd47960e991e484f7090436d827aa3db18bc2c985508fb723743ed51eb88b2127a8f1c4191701234e0e991e2911f23b4447485191ba234a3e6c7cd10a147a64738870915f1b6c13c48a791da229a44ac7ef11851f263e48894906b23a441a48ab919222ba3e3c7c71155479e45788c910b5476e0e991daa3cb18f48f1c45703e5478643988bf1041466631e9198a3bf212c4718802a3b718fc8ed51dd83aa076407151db88ca07ca8ecc2af064d475e344868f0e21475633e867f0e21474e23d8c9491af1f2446b51d19656084465951cf88aa12628e6c3e9239710f419751c98486091422151c788a202bc8ca81170bf21fc42b587cd1131471615782eca38714a430e51c188c61c0c3d451bf80ba025400380e2a37b019407151bb8f921fb408b480190da1fbe47488008f971f2c3f751b982520822424c8e9109146de1b483888bb3167c2ec51b586d646ce157845b088546c622e8141231d46be06c8ab4a35b07cc0f7845d02a523360ea81750411209635a84ce8e33239441247178e2e1a1c38c48478e1a3f2a074c0d31f81039e073800f01d11eee3e688468cf71eec466867aa35705e40e351a9860e23cc421c8d9108520f6476883ca34f0484010420b83aa082a8d2c5a10b8d468e02e80e2a34321ac8cfc8ed1015467647a88139192204a475c8ed11d5466e2298498a333074c061919788c207ca403c7cb100d46560e680af03ca464e08b9191900223a43f441f183a6050c0f8518f83a607c28c6c5270a9d) (ReplayFast.packedGroup 6 0x4d161cc825aa687011c26748bb8a0622ea9a0c69d09794aae02292aa9177010445d44bd897a12ec313859f267f14ec99ec88b10c917c636085f0a6771ab499cc39704b54cde360887a8d470e04351533580da208a999c52d26631a9425d532b8d9a4caa996c6c1004a03b499646a38d4609327dec6a51f791bbe29386eea65f0dac1f1485d90ba100213cc06f04f14cb617f808524ba099a995c50907554ca636686e8a64f01ac98c53258a121ba2168c2d108854c8e22e81ec805700ac15f824a806300c41bf824ca643227c459531f8d6e096a98ec6090bd9471633e91fe902f19f412c47dd88b64712096c171025919d60b7926a846f1ab412c40b783f2027415f802b00a608e408e81dd016e1f5c3ee87df0fc21ee440b882101b619d411b833b04954c6e3088666805f0dfc017885d08094c6636786ad262f4aec911825b236a096298ac6b904b54c4e5938a8302c62ad23edc7db00054c4601d851101294c3e35c8258a61b0b7412c48cf805e1a7c467530b80be06dc048482d80c620b2984c03b0a260252983c14108ba18f48c750e98d7e0a3c133455990aa0efa2a9c5530c1a1562825d0e920954c163ad8698a607110c050c2db0dda0282980c83908594bfe1b583a2a5fb0adc34c52fb8ed21d9c26842b98b821342050c0a105714bb6240849ea5d71da42e152c18d924a4286fc6110b893f467e892ed2582437c28690dca1bf437c97552f5a3ae1e0a86fd2f521bd4be631887a0a5eb018c87092f51fa61c9c9788fd4a5ef0f240c752f580c643842af91f10da6439a979c47f09394bc636991f0a5df18b42e248e9805a23a2976c55d21c11a8635084bc9b3b4bb465781611b394bb60b2816319294bae7e9873d21c1437e870855d0e7a437a974c48704094b9e22b918ea5cb120410252c1a5823f42874c5d321d14b0691292c121c14b8e0308094a5c3090436a92bb00424b7e1b8812ca5bb184c33352db80c2235296ac659040d4b062ae90dca5571704412522580c613828e6c063117d46b629480a6a32b39ec30e50ed890647327dec53309753d8e35386e891bb23747de80f31ef1015602a82f50d7e099a476c7410e5e43b2474c5332489239e35884cc91cb017c04a48e38cb2082a46ec0fd02123d8a46cc6110b8d235618a86d5244523261088c3e89cb1b6c27248bf8d9a13923bac6af0ee922f60e991ac8d8711448ca405980b21b0a45dc4ad25a922e601a8090916f017404848b580964b0243dc04f2555016e02d887a8fab129c3ea486f847248920c8c1a90321078e0e681e283f7073c0fd4201839e0802127c239049d093611c824c83cb07340f241e7839a079a0efc1cd03bd07860e681e08973129425c4203839e080a0ffc1cf03fd07f60e781fc84d708ec13542658476099226bc4a709ad099e11d82668f5b1e643d6481590de2052404c86f10111ff643787fc8fe321bc3f84831919220c2451c8c91145225e46488968ff723243fd47c3917e1f0a3efc8bf0fbd222e46c888a9107236444147ed91b21fb2440c8e31101212e471884a905f238c41747f391d21fca3e0c8e90f81221e474888690c723b4431411f91da047a429c8ed10a5205e46a8816855b237415647d991ce1f623dcc8e50f71181e45e8606916722dc30348659172181a431c8b30c0d20c645d86068fe722d4303442d90ca10b23e0c86308590ab641882ac823f1fcc08f40038f82000a3dcc7b900051f0e3e18002a5b31b4c26f52d78c6649d21d5c4af0755033e0ea80cea46b194c91a402f853200ba3dfc4ad0f7d473e23f91cea45312b491445bd80d616f2913c6cf244d465e0e99196825b075c09642b984860ae213ac24104e914ae258852a83db074c0f641ef83a607ba0fac1d303e9097611f825c84b708fc12d4257847e095a12cc23f04b1132e25684ca89a312b426844e5895e13921bac24506e9169e25985a684ab08fc12a420783aa081a106c1d5041908160ea8204899b12b426644c9895a13221e7c06b079d179e36b85e6a55b01ac95640a38486028a13dc06f04f5483e256920ea38318ec8e052d58a8e1332969c5a10bd10bc60b6802084ef0184120831304ed0bae175843305e14b4628391fea59f018c04a44e7895e139a966c14d2597005c06252c98da647fa2f0c6b10bc14b1e1b191b306c946d624191b4a3fb14a42aa43cf84820f748fe43c784820f3c36c827484f3090413c8277078e0c2a05ec63d01794ade12092b6a58b230c44ec8e91139200640084928b7f049430e45bb8b7e16ea25ec4a5097909a611d826881471bb405152c381da0212457c241115d17c611d85f0915f0f3445752c18d7e4aaa95bc6d9256d0f662f283d8a57f1b3427491fe8bcf12bc03685e709c94af631a85c689c712bc03184e2891b1b243744403891a100a3f0c8e50fc12186476886108594abe1878442a55708ec14392aaa5531a9c044482d895e1b3428684e28f3f090445747738ee61e7c41645cd8efe0f922e4c5c90c161732921c77f0bdd133e25684ce8bc312b402085e082d704740b548e18d161a34010487b894e0ee43ea92af255221ea46fc4af0d4e010428285e18a9613321ecc5e10c39028e18682d501460ae21eac3d507b2110a434c5050dd11e7e43488e08eeb1c143cf92428d871b0c25387d50ba621ec3ba88bf11bd4aee120827889cf)) (q (ReplayFast.packedGroup 6 0x9623ddc3070f7615aa655c0d91fc92f2e198849e971349ec3d6455982d21eb48ce8202883f18142ac8217083e2b2a57fccab060d107e59286050ab2085c56e834b0c0a156410b8cb108ae4eac5c48b0d08ae07cc927918f025e02a41fb816116ee107c5778aff08fe2ece20a849c883f11cc1558261083e0364180441f907e210441a88572802107c1dd4b898436085c3198b288ab332c43028b250ab24c4a5bbc44d2751156622b93ab176611cc31993752726463c0548bcb025e05a45bb8b89249e4e4c5e593ab17660d2c2ac53a986d20fbc123838527f20b3a2acc7a5179e1d4c3b18771174e0da41f7844d27de1562927c6f10f4d32c665886049e131acc12b4cb1a49e085c1078a9c9957204c4224c7b88ae4eaa636c45326dd31763169392956b10ac1c34605964a31b4302845117de1134644863f27d2327c22c939a8c0b32cc30287af1961181630293e9193e1164251863b0f4a1bf43788b2518da32cc55a8c7b27520aac38793ab27261d8c64a8caf191219343b8886727e207344778bef106a47940549400956b327c22c847f093a11643d2939318ba2ad422c8c6d27561d8c20c8c8904ae2d840c68097048e367403c8f088c0b32ac3028b9719614fc663d93a90e1e1eb29f5c2cf27f20e32302c6050c7e4fac5f74605964a31b49f48c9f08b2188ca038cad19661e649d58c9508ea50245b08419093a11fc63d82ab27fe1e9c3d286f10ea61d8c9f88c89106620dc1b48861113e07343028bef231e04bc2d8540984622ad2a02c6372809501e31b93e9193e501622c9398a807188c379858527e55006155833905994ffe05480b523b62fba9f8c099093a0cc423f93f105994ff623287a6a7f711940f853f9909620da9f7c83510924fba9fbc59521c14fd609785aea7e7148c29d53f1855631ea9f7c2cd08560e229f6c6af01114fa63d88cb2a77317f42d8426d84da4a32592cb2519661ec459293b917de4fa465893eb84562ad29f4cb2519664ee45f78c9f08aa18c49cb87a718f64ea43858703195618ac31887a50ea61e640e6876327564e4c3b08c89192a32bc656844f0c9a167c3b881390f5a23bc3f7889d0fe6079c29885b4a7732c9464f8b2527ce2d8455a8231277232c29f3c455276e4eea9f2c1c3006a23929f1c455276d4f863b093dca7bf1ac426748a58f9a22929e1c21d04422ca2592cb25044208745948b25043a084c9dc8a9c964b2c949e153dd88c64f6e31887a4a7874f0c23093daa7874f0c9ea53db985a084458c53d98292171a9ebc633232e463c01e80bb027600829eacdb3043e2c629e9c857101d4f4636a8274a79f019c19553cd850243d29e5c80911492ef63298bbca78b106424e4b2588aa4f145928099276e2326464821f042a2a72464c8c916514ede8ed863f276d4f260a083a6964b1064592539788aa0d6c9cb53c784c20ef29e2c455278718c43d38703172d4f063189392a77f148c2b552dda5ba15529dec06700414eee20c8098a77346645cbc5970cd92c9622a8b25172e2a0c108821f16962f349ba8633276f0b8c3d34b97964a2e5c989cbcd043e2a0a5cbcb25172e493e5a5821115052e5e22a863315062f3c24f809908fe11f45cb8bb30e16034c1a283eb08f610549c98ba716ee2f2c1b4826102d21dc41e0830910862162833c85b10262ef606c8202964b085c1078a9d04362ca40ca8bbd0c66466410c8b19164a165c3355065a40615aa592c6572626493c9da818d164e2cac5868771164a165c384857520ce419497ac6d125e94ed623e93b3881e1262927cb2b164a0d6c38b85970e12039c5778575235e3fca5dec45508c2493c5de822504262d825decbbd041e327a9d8c659119910b61b48261085a4ebe421830290cf1e643b8836910cd4eae23e93aaa75b11f422c93ab881e12729d4c47908f631ea9d3c6d709bd174606c86530f321c3c2b5889111321f243f9881511e6080c2e887aca74b194c0b484d5240a080a9d1c13303c54e862d085c2a73f17fc29d414b8296463a9cec41501314e6e3b187a4906320c447a53998ec21e92433c8670f594e5e23f849ea72b18cc97353938cae19a29c5d38b0a714e469c28536a71f04e40f3538d8c5a19a29c5d38503cd4e269018202a70f1b3c13a47bb8f7622629c2c88b10094e0e36b84e2a70314ac30e537f8fde1fda473c04511cd4df685081dd204d466e23e840723354dee0218254a6f3103c04c53778d5a095a9bac63311a54dce31981f2a6e301b4270536f88fa103424e536d8fda2042015c6a5005547360db9146a2d729ec06c8a7490bb14348e6481b8d460e0442e46a98d521aac8b541a7809603dc0404031834e00c440d800083d700f40aa81d303d618728d3c065234d4dae0918374a6d3009c081925b26914d9e41f8306a6cb0c1c421842ca6c71b248ea86e8a6c301a496446a18b561a829afc56b26bb1f24432535b88ae127217ec09d04ca036c0b387bc84d31a7c01386bf00961f443e7920d0e3221bc12688b521d209a41b4844d05f60bf49acc86110660b32953c689254d4d5e35b825690d31aac43453438d724d0a99dc04326754d5632d820aa6a7001412d535188861d2e3a58374a56700f495953178d72011c98b534f80861adc1d0825aa69b22a42ea534b8082132a9a4c69f00554d1e35c804709a14b0e012804b2585) (ReplayFast.packedGroup 6 0x484aa3cc72f1d6d484e74f840328fa37cc36694550d4e12bc30d8441086a183c909855128f21bac38282e7047e1a64a40c75b0f4951e60128e8f009e02143e787190be23b5a7ded1e11f794c967468e891ce214cc15f8d2aa427484c6f948698d9a21a26f9c40328e63a7c22081d7086a07647058df11d9e3a4408182871be63afc90b82e71cfe0afc5604df3809e0a1c08180250a6613e404287d10f9e47a438c84bb0ce221ec13394811c4d100ea3984031d3e524c3968edc99a70a747564ccf82d6394a201d4931d3e526474f840328f21104a49843b065607640eb84351be60b9c90b947b0c3618543078619199e1aec36786cd288e5294143949b19b21c249084ccfa9423a7c20194790882524c21d832b03b2075c21a8df305ce485ca3d823f28aa1a9c0e9860f0c324c949119447294e008412880430b8a5294143804f17fa333c0428cd30f9e04e438c8e43266e3842a53d44713960a1ca52ce931d16528e2b28e18a94307640eb8435088237cc173921728aa1a9c27493292915100e21a84411be60b9ca49843b080613a4913921f864e5112201d32b03b2075c21a84411be60b9c90b947b29263a7c21d8e6b288a0c9c36792bb075a528420180511d89100e30c860f0b863af4367921f0fa6217c3e891e91db2527499d946f1d56065414e8402a9431b3c95d81d70c2a10ec21f861903aa1e2c3c2934f07c617a40e4818aa8f700940148e02a43f04340428083053a067472885bd1d5537ce74f8df328f6524c220843b243e527e8ee832aa43f524c74f9445243e2b5c1a58ac2a43f487ca23549d8d4238faa4dc04b10f620ac1f39209291602126f9d4931be61cb474f5377886a10fc3679377287e4aec3b1804308160e9aa4cc72d1be5525e01380251bf500ae149802a8743010c1d05493a8e6524c76954958da61c42a47c6eb291d524e3649491a4025152a47c6c90e2152366f7948b9d7a13bc76254898e523b02a43c7291dad52160258e24a9071ca476454758d6251d2a40c2f3288951fe3a087291da151f608881031c0d51ee08681031bf151e607b81031be94d2614a9348a8ef011494954758a8a0222a39c73f1d3d51c6a3886d50da23a52a38cee30db23a4aa37c1d703a6010c0a7546d8dd6497aa35c2831ce922be1e68193115e17a2a34c6b128c5519e34387048d3f1a7434f8e99008e39d2a32c25105cd518e2a284cca8c3154438248e183ae0764470545f9c361594751545d8aca386aa2bd4571d35516e28a86e8a8b33a6c2ad8e9ca8af3a742ae8e1aa8ab515474f4adf821614cc56f40b7832e02daa2ac7391da9514e04e80f10171514676284f31d99513e0ec81d5289b0c84075544b83ba39b20b5c3cd25450136026819902d551260759210a88f511c17c82f51d25511e30d86150c1e186470c82f7242151160ec81d501d5510e74482f51c3d50fe0eb81d9287d492e220843b2495510692e8084a87f096411f8683004150f6a1e8295051239c2a1ece7f04fa3a42a1dc16303f90ed61558799059a4d6441988eb107a1eb41da8302a47f18dc22f923ea7ab08d49ea54398732095aa1bc0b503c94e162b98623016a07949c2942ca86b1ac435785c2a86718949d15431a3b600f49ff540f845a08cc53941858302061401043a18742503aa17c2b5065550b631193f2a8570d2403c811aa853121432d81870411509e32186471b895096312822b2831508e24281750409081e32d8177040d50862b487c91159507e32d81770411507624281830409506e3f888ca859f185c30985ec85970b3c21082caa833114405781e4a82f4f54a09ca9b042a2aca9eac22b043e2fb29e1c6390ec2504a54ec6330cd118162cf85b0876f0edc3028a9d27864f529fec63f27f94ffe31f93fea82b18fca09c4650f4950460a083a8a81b112419a940ca81f1adc12e51b18c7e46c2297c42b07150cb6301852f0b5d0ca619684390651503615582cc953b0edc54e8604a817167c4314a9d953a19b2a04c6332725501e31991b0a7ff11948c751d18f62368254eca9d172e46a623291db0a92128a183c70f060d2a768d48c2d043a2a728d4c21104262c62592c6310f4d232638791a90f59107e36c8274876f107c3028b25076e232422b91d0a7e31bc46ad51d188324f146b6c099164f11fc1af4aef8c5e165a1dbc3b723a2310431993750cda2e5c2a48d5a876f107c1db8add88b24dba1dbc60508f62c9420f8add076e2c341088351184a115c3199375231e02a40a08d6d089a356c37893c508fe352c155870b01a65004183883d10650ede3848b250c0a107c56e83b7164e035457793e988fe4ea622c93c49ab711643d34cf586624eea593c55919ea08449e08b2699eb156432a847b19ea23bc40687ad04061dbc0ac8c0b1ab630f48d7c47f1a5b115c9e24c0b8cae302a67ad3c1109215646ad8c3d08ae18cc8c7812f0282360c1b4844d08fe12741f58cf5048e0e121dbc6050caa11ec3cc8b25083e2b740e7833905564f046968559060e2c9c41f88451086084440988f3187a080c3d684570c66463c1db81410f8211346c14d2d8c0a034c8d74d0b8c6219a2605c6690c1617b256ecadd0422302c22b86331a624dbc9e28d1908fe342c069870b0ab24e4c69645598caa11ec3b88558a627114c209849ca49f019c139519d855603641834cb18d66))) (q (q (ReplayFast.packedGroup 6 0x379a4a0c1d303aa240c48382131235243ea0b8b20921b3af476984ed1d8923b634186850041100e74085651c2d02de358803b0a22518a041d473010502b605880d51be9020e04180ad1be202da056c0ad1c163a7c2208435047e002c12082e71cfe50f415f8402816f02b470580831d3e515422081d7086a074c0ec88ed23ba389c4868e6d121e25041738e7f016e0afc720896b006e00824a0c44103ae074c21d81d90d6600e412d88e100420cfc1aa896f12f60c948cd92ba816f03c4a1e8e7f0daa0a4405b8ead0b7a394a487d1dd1c4e03c40eb8435087607640ee8e41006e00840488355037a126448d490d815a382c04191dd1c4e515422081d7087607640ea8e6d121a0774720803711c200849488993064a07e410792bb1ca625040be91cc921b02b470580831d3e11040eb843503a607644b4802100720b9c73f82bf17f523b60568e0b01063a7ca2a88ed23ba110421d832b015a3b74a2292211c4e159476348ed9dba3afc22081d70876183c30c81d91d220c9c17b88ed287a0a14359803904b63ab401084a1072e3b7c2e58e410b5627e2476c1d703a607645fe89cb004200dc73681dd1c8102b605680831d3e5154220843508761a9c28a86e90d921b3c470832700725114173944711da336466287091c1e0afc74048ed888210ec193834b1a1e1c24740827d1d2512e62d4813528de38f2056c0ad09721b54a4847d98e52383a25cc90f1d3e12e476887291d9d12e604180ad048237c4a2a81d703b223b4359803904b6238401092bb095e466c48684b90a661f6225cc4af09712436257861b0c1e15440e981d512fe26b45168213121923b674f8083015a243c476861b0c1e09046f88551088210d41738c3915be51e476044b989723aca476c2bb1a5623b44fa4d2b807250fa522ce0b057e39fa476cc39057e23b24face07057e43824e2c9f51c05254e3678f62921f110421d80ad0d9e243a486ce6911d3399c2ad8e6e815b477421a844112a60b9c05680831d3e515421d8325148a2714a2392c113b20afc4f99349104221cc48688e928852436085890d1be127ce71382f51d21276673882f51c2d271674f8a450876110419289c5086a254c173808303a634ac34689d912da0afc05a8e7b13e64b449284d2b815a3a7c522810b0876110419289c5086a254c17380831be234ac2748ded15ae0afc73c84f71cfd37b630d86150c1e186456188231bd937c60eb81d9095a00ec0104d2b815a3a7c522810b0882271421a895305ce020c30d81d30c2a183c30c85511a5650f46f8850d1bdb37b47454df1a87a186c30a860f0c32208c9928ded84fa4652522c43b08820c944a980ad1d3e37f46fa8dfb04fa03fc17a8ac2938b02b48ee89c50882477430d8a45086a254c17380ad01063a7c3078ded0aa2290c6bf82bf15bd37b621d8441064a042c0eb81d900762384010869312221c54a234d7f8aba385a695ca91159a02d45604ccf888210ec90f4c398e82382a522c4350882254c17394550c36183c25686830d2251824fac2bf1cf1254e05680831d3e515430d844103ae10ec30781d9047e485c01c855111c200844a991dd064a27144fa9291288d27d64fa85331487157470f49c58aba37d24a9c4af010610d40e9843b03aa3814759853312fe26b473381dd041e084c71d8953145a06f424c44c1847e00e401040ad9c0e3a7c05681071cd1100e0eb81d91386271401040ada3ba3a3470380831d3e11040eb8435087607641928e2305ea244c488802100720b9c87082bf15ad020e220843b03b2075420184c10fb63b0c0568ed101060c9c07585651c45020e74f840328e6130404186cf015a110421d890fa93e488a056d4550dd63a7ca3984030982020c3648715088210ec0568131a3ba0c92056d4551d3e51cc20184c10106110421a80ad02620b9a056c6eb0d4e4aa40569250826307640eb81308fb31f647024871850a37b23edc7431d3d1f662ad8e0e898f186c22086150876183c30c81d903aa0c9ca244131a42e04c225cc55b1d8104c628c9226815b12b421a860f2902497a041c61b03ae074c30781d903aa382c6f88ecf1d8e0094a3e84f3094e01442ba84c7057e39fc11f92170aa2146c75f8c391486291405680210086390409887d1010a020c143829d032a06647488ccf1d5904c68f487bd026212e2263ce0b1be23b3c763947d0aea014427980250c36075c0e9860f03b2131c73f823f242e154428d8ebf187234ac5228021008609447208d7f026604e404188710971131e2ba805109e6009414980850fa21f64a2991dd1c4d130620194731d3e528476784c10e5e3b72260ce9f080651cca508df128fa3b3c70581d903ae12bc6f982410042008c30d81d30c1e13042a88ebf0a66131c73f80431c82512c54f44c789f23ef401544c1a8aa1baca3994a11c1607640eb84af1be6090401084031d3e110421a86b1242e0b9c73f8239057e1c140228e411be251f4705802303a614b426084c726c2389c5708a93121e012c04e945302621f6aa50cdf328aa528435384af0dd6497c21f86190f3e1de4a55c75b0ea152a61209492a94f3af427c8ecca9433a7c20187430e5a3b42a4dc3b71cc552663c485ec9be737cc6f754938d4e10fc30c86eb0d321e2c3c487509be73a7c6f982871d1d484e042925d0be137ce7048df3257e) (ReplayFast.packedGroup 6 0x7640ea92731bea023c01044b984ee3aaa07ece6b04ee110421d81d5137612e402e8061064a03f47258e971c3a3a1c07d81f905ea2ab207ec4b904ee10fc21d89bb00c20f7c02e80051cd610d424c8e4512f607540fc8d2b12d203f407d8de51d3934ae55983f3156125ee70c82851c3523b635982e504b112e6041803511da23846958e6b087609dc21a849903ae07647368021048225ec25c4e6d9cd610ec13b8435093225064a08df583a6075473749bb9cd6075c0ec805f010600d469589bb097209046f88021095e37d46f285169377017c041803511da2384735843b04ee10d424c897b8dd2075c0e986150c1e07640ea85150cce243c7368987004225ec4dd4e459c8e0a1413f8e491cf6391261cce7f04fe3a42260c4c105320a3473844c19cee0a0c74342778c2a18640ea8277037630e42608241256e37c42f68a2d1d9e139448683b71cd53b3e12081d703a607640ea808f11c2008495d840d1cd62504737c97b134a08a44b2497b842208744bd4e6d83a607549ea890e9bcb15249374a2d8d9e26de20892ba898309dc0dd86150c3228b4260949910b9130661c8a2d095e13046f2498783a607544948987042226da71dc7870bd937d60ea8095076e00ec4864a2d9872477461c8277088210ec5168df5011e23842e58e3b08320d8c388832e9c77074c0ec808324de38d638180c49beb1a9c220843b24421ba404186c908320cbc1b14a2d987209dc516808f1bca32c469580829bcb38d473e4a2d84ee28b40dd86150c3217ac61c81d703b207541db890d016e485c71a8fd0987309dc0dd81d5011a017403080631bca28b461c83b6945b28b46fa8e7b1cad30e613b81bb011a017403080631bca00140de860f0c3238ec4868c3927be12842e34de58c2a18642f5843b087e264c3c483e9072e529476286150c36183c30c81d50be63b8c73792110772174c0fc8c988be7159471243979c2617cc7264277872e09dc736805d00c2018c02f8e471c92384c72682891bc939b613b88b9010534ae1728d2a84ef0e5c0eb81d51cf609dc722805f031606241e88e6d249a3b3c37594950c2a18642f4524d8c2a186404b850b0bd13b3e7408e7f0e4e438213bc277072e0174030806300be384c7238e4d0506379672989930be7159472a4277872e39b413b85f31bca0f3471a4de58c2a186472982831bca391a2f9c1d70c2a18640ea81891ca60a0c72392b70f3e17ca13bc1d703aa062c72982831c8e4b6c72a91ef1c9a09dc13983131d9d09de96d8e551c9a493413b8ecea49b393472a81d903aa09bc0708ecf8aca384a736c1d703aa1e24736818b1ca139ee01c8cb09cdb185430c8e6d1cb217a2736c6150c3214342f44e69a4e639a272cc6a726510e5e1cb80370c2a183c3348e6b1cb235fa734d24d14e539660cb8e3e9aff07540e9866f24d10e5e1cb809091db075c0ec88ec91d310d430787050d5e1e922e5c1d703b21a443498020872f18542e588b725a2018c030839702b2110421d860f0c32075461c8993065e17ac333835f1d1e0b8c4748e071c463b4473480ef1afd23a603188e9088210ec030832f00c6074c0ea866f1cb2157456f4e5983aa38847648d7f85fe4c9261ccd7f187239642ae8e7b1d15396671382831c3135fe30a861b0c1e18648708d7f232938d676982831d1d37d672c82831cd930e674682831d9d172e1cb92d10122056430a861900ba018403184b913261e242f98fd10b9609f47468df51c31172e74e8df51c3512e6a1e8ea128d63a121cbd2d1088210ec0ea86b30942096c6588259072e0b944b4808300ba018419284b90b9630e48b58a2d1c6a065c71b5325a2d62ab40b18af4987330e470d52478da21c522e5c60f0c32144c2e393de89730b94041805d00c610ec2208061064a25a41cb84a103a6183c30c85cb264a491c4c99447152a2bcc53d8e030971491e992808300ba10ec2208061064a25a40ea8c3922d638d65169247032e0a2471a5325810601740319456a5a3025c048851500c23a3c9688cb11da60a2474f52d19cfa0a0c7694e7b9d8e0a0c73d4cb185be32c292fc6b72689496e179871904cd099601292c3013a059e0b387ce834f0a1c17a81a1075e069c92e826495b32b6405a8b00a4a30cbc1af5221806a025290fc1d703b20904037802097fb1a94019925b049519de1898bfc8983075c0ec84c082cf08ec3f0871904ce099406d867702ce1ee28cdc65504012ff60ec81d500ce03aa487c1d303aa2ff40e981d5121d3ef655e820f15493b7e74e8ed10be23a32756cea3050e3a4a720cea109ea3a6a71dc0b700c6243270ac4fb1d79380e6fa8ade9bf701bc9104df58abe15747644de5a56e17b256fc61b0c2a183c30c8e232422156c71049f983a607544fc8e5d1bca2b7a6f9c2871bdb3864749855f1d19379672e86611d392b7e56f8aa49873389c1448e1897fb2b7c547822115492b7e1168213157928b672e8e6d051239624fcc1d503a62acc54d8aed1642085406c8e1493eb27d474282a11d2127d6143828f1d41272e6ae8db506763a141308da0935b0a74743499380260054364949292df1b4c94845318a62218a4b5c6eb0daa10ec21f86a72952497c3bc83e292d325a4041896b1bfe04040778deb00ba386a4b5c10d020e03ec6f2805d1be925a60418e5d1bf203c40818e1500ba)) (q (ReplayFast.packedGroup 6 0x943ec8dfe8807020c024896900b202143e7871921d21c3476b4293810601244b48ea11c163a4476e80252425016e1328ed500b601c6360840300e23b1a02dc0551daa1bac041806500ce0994024896900b2016c1498e051d16393401280850f9e1c64874882705e6491c765429380b225a4041804904ca015403380651daa1bac02d82930e7e37fa149c059004a02143e7871910ee394476a86eb0faa0a4c87482f3248e3b6a149c73f1d09016e7638e0b1d22394c01286c700b6021477087cf24b6491a0abc7411d09015613280551d8e1cfc74d407189fa3b0c27484fb05263aca02ac265010601244b4805900e213d402a8e09004a02143e7887711da386c0ab87291c51055e0358e130e0e055a476c08300d615940ab873f1c91055e024825f1daa004c00a84350c1e1f54a388ed71db61bac0ab405580aa009470440559c4a13d4041804912d2016404287cf0e3210ec22083251d3e016402a8717294921ee34e84ba80e3020c024896900b23a847058e27004a100c04287cf0e3201c4729806b1d221b1c43d40719c4e382c041896904ca01cc0ac80710806159476e86d50092004c00a8ed50dd6009402c84350c1e02143e788770faa055c77046c1a4c239042018ec709fa13ec7618eb328ea520a201c4f51da50e5ea2f8e9a84cb25a40418059088210ec0378069064a09949308403072e2b0c19c8ac08807020c0378265087601a422083250092001402c8ed512de23b42018e911ce23a146fe86c11d1123b628194688807020c02484031d463b747408e0f1d821b0627d93688807525c9308083009225a41e3882b07ce021420182ff198a1b044e284fb14891b0675084fb1d310f1e36085f104ce0bfc70d42658876020c034844100de0c94036804912d2016476a826512de243c1e38ea31d323a1470d8ea11bfe13ec99643c780b223b41e38e290e52389a1e3c3c70f9e1c644bd88b5266e3b724bdce9112d71ca4749490f8a060a4a476ced509d20a4c33bce151da5100e71384fb1c3d09960418969072e099476984fd1d990996034806d00de012402c84031c16394c7138e9113e60992201c059009201bc03680690e82059e7118e4f1c0e3a341e38025013a0bd40b343c780024b0c20143979d421cf474e42938a8a483a07ece8d05ea388a02cced500b203f44878293079e020c3598005072e096c1cc84350c1e1e92149c2931d420a6c73a429385420a4c73f4397872e0a8c1508e96872f334c75040fd872e1b2c90080fd1bde19dc1e38ea3053a3aba1e3c0fd078e0f3c6f7867701061234037896b00ce1594476496b9d360a7475348ed9c3a0a7470d46778f120e5e33b83c7079e020c00286a704b603f46f783971d4a0a741438eb11d2a264c367840b09cd19de07e83c7079e37bc041806b00da019424689931d5a19dc2b28e9b050e3a2a33bce1b050e3862260c40b082e06321cbc0fd078e0f3c6f780830982392414e82871c96391c4c9806f00ce0e5a260c4c1087e10ec36783e9078e1a9c1e78083000a096c07e8def0d9e12341cc933b0d923ab4220843b064e1b3430786190dca10542e393df29161eac4e544c1878e0f3c04180050d4e096c07e8def0c2a18642f684c113263d8c205841509ce3ab43d5867700d23a3c14383b91d36174c6d54677888210ec1938def12d2020c30a860f00e214243328df313f1139e220843b00ce0cac13a44c18d4e0f1c1e78083000a096c00a80fd1bde08fc220843b087e18641f1848d00ce09d419586eb0d321d743a8448d891a26b4742448d850e0a2c74b43cf807e23b21e3c90f1cfa0a4c74f416b888210ec1e393cf256d016676a83cf121e01640b58e8f050239f20b5c16b0e0e016416f8cb1000a110421d91dd24a105aea478ed680b3016476b86cf11aa0c5400a806b12d609d202cc0591962001424640598d9e19dc48780590f1205ac03784e70f3d05ae30d86150c1e186461c405992a619dc30d86150c1e186402c8e171376385c284855f21c1016630a86cf12a619dc487861903aa0a5c02c84af00de1e7c28491f1243e17b40be816b1c3a157c7544059921e0a5c33b8059255a25ea02ccec5121e19dc4a984e9052e25ec3c584c10aca38bc7098e2d0f561d1c02c4c3992f60a5c70b89bb8aca46524bdce1d0aca3a9a260c677075a1b3c13a83151dae0eb43cf85f31d8912e60238cb0879f3b5407e83cf1bde3b4c1478e8e879f3b5426086b305be12e4a1c8cb1008e010c011803f01fa0f3c33b8def1ca238940258ed31d7a382471f8ed91c2a03b40cc92b92939130607e84c11bdd243e07e8dee8983130476948af85c6199e2a480ca879f075c30a861903aa01ac1e788ae89830a6c73e44b981fa37bc76982a31d55123616f9376880737e40ce8df681fb07547358403076e03f44a9824100c237c48fb890c84ef05f40e140fd9d1e10ec07e8e7b097209dc2608c390d4e100c2468f630d9610fc1f08e6b086a09fc7408e830762127424887ab1b31100e25c80fd1cf6100c747827f1cf9100e25c8e6b0c2a183c20184af0a16487c3338037011e35fc0d28e3e880703f496d8061097239ec7358d2b12f626ec30a860f121e100c28a86669a5709dc21a843b093926ee0ec81d506260382201c4030532389c76385651db9100e30d86150c1e1864201919492f7018412081d703a6) (ReplayFast.packedGroup 6 0xf3c06641578d9a4a42066c157019a1cbc75b8edf00525102066c1d303b23a04760802717fa021415d87d1019a47a4999416780b200c474f8051010625a43ed8049002a3b0c90f806d00d2059a028c051004a382402880271cfa3b54000803100a2099c01484d300e6074c0ec81d505ca03342a581cb1cc5099e013802903a6076402a947b1cf21524134426580ce49b20e5c519076d05ae5218eb682af044414940519daa014401881d303b238d40634087802a4992028ced50002523c02c8e9f00a217cc76b405180a225a404287cf0e32020c0338ed70be23a3a038c0591daa074c0ec80c7018a14b415d82e51cea1a9402dc4bb23c2092a02ac50f28d100c674f80050002110421d80310d9e015402d832b2445016e002808303aa49b202ac00100621b3c9008ed4806301540188ed50002523c0028e8b1d26333ca5140558062001404180410002016476a825f009e522ca478ccf288e01543e787190be2099c3638ec880ab008c04280f71c4900c6002808300023b54018805b0d9a010475e8041294e013c01f802300b23b5402a87d10f9e47a438c85f11d9a044403884bb1cfa3b5c2968bfd05764aa2038c03f00b23b5433886a504ce3a04179929080ab0154042403180020014904803100ab0444766403180020014041803f00aa3a3c0208059010e01c475e8e7d1d561a940184131826229f409a8a96826304e409b8a7280e3186400286cd001a3b5430a8070810f0014041803d1c7d01c695694a902d617b48f7405b8d9a14247b14055800a4afc000ced500aa000427485e10ced000676980551daa074c0ec805b010e00040118029004e0e5c03880cd08060b948704001810e016c02a800102ae072c09884af243e010475e41cb80aa016c00084af0396487c02094891d31072e02a805b010e00040ab80591daa072c2018ed10e523a720e5ce991d12072c0278e991c3e03dc132808488071ac445d42659d32511c13241579daa0e5c002926e8003021c02d805500b23b540008157000a01240348de51d3a100c74641578002016c09881568807388c07b9441116904c676a8441087604c44b74157800201640ab8e9e8623379476a41578396511c0ab804b04ca03dc04242658f9e1c64874897a839703440abc72902ad000602d8001039601bc8ee8e1b01ea39720e5c26500de03dc0e5426580de513c132429381ee388a132ce2501ee3a7a000c05500b612bc90f803f007a01bc04380591daa000471b8e331c7a1ca42a48e430dd6513c708804b17fa0aec474400180b2016c257921f00aa00fc0438ed500021f448f4920d097a1a8413280591daa39f476c886f0d5e0aec0444265a90e3a7a0e5d1dd02ae1ca470d400180de0214000804b03465214a2781570e5239720abc61b0c2a183c30c91dd2421021e3a0808700aa01042b8807303aa397429083b6810f015404381cb0526016c257921f00b209940ab42939daa074c0ec8111018a0c448f0840282af055c04242659daa1f448f487410805055e0278156839749bc02a408780aa3b543a0829280e30f3c73c405b80aa01cc76a81d500b601c404380230052009c1328571098e152c0e544c783a6076406682e51cf2147c2f04265898e3b52043c0591daa074c0ec80870e82031c6f280c5097a0aec172887504ca438225ec52d10f60e5a0e5c51b2935021e76a8059000a00f40e584bd0a5a021c8f4887b0e820e5a0e5c03f007a010400280a900b2186c30a860f0c320aec04391e9241a21bc8ca8e790396043472b40878ab6075c0ea87d110f2021404380f7021a065473386bd09ae173c8ee818b1c220664709455b83b20754028804f00963a2ca268e20897b074c06541cb8d3a129402c81cb00a21af404287cf10ee135c25e879b0f3a377c11c867a80e3016476a81d303b23a6c0288071052602143e883e723d2483446883110806033434f86e2880714b42a4854b1d3a491474c431180b23b5415d82e510de39d2149c1d303b2100a038c0511daa074c0ec840300b23b540e981d900e2031c6f280c50a5a152c74e82bb05ca3a649228e7510ea0996188886e80e31af46f080a900b2072c0e98041007e1a7c74c8e7500e2032c15d886f1032208443b887309ae12ec291864b0aee4d02038ced50a92160474e405b80aa3b5402d80711d363a8c028829300460992149cea31bca5162132c6bd1bc202a402c8ed50396074c020803f1d3239d42ad8e9d0a92032c15d886f1032208443b887309ae158c2b0934080e33b5430d86150c1e186407b81110e52484476880711bc9016e02a805b0526520c05480591daa072c0e981d900a21af404287d10f9e47a4906887709ae1ca46f186c1097a3b04132854b10de0aec06644bd8c961a743a084bd09751b066f1864b0152072c020803f1d823a0434e93310e8212f629184bc898f49bc1cbc5490a963ada149ced5004600a4013872904cb074c0ec8ec105263a0202dc05b04ca0e5a201c0230805099603391dc80b7110421d832700b63a6c751856504ca386a201c029004e3a6473a82938a9609a617280cc84cb07540734071800a477202dc05b009e0154054805903961ca46f18071000a008c01f80851d0209a426340719daa3794a3f405b92d63a1202ac08300aa019c02d807112f63a12038c05901060154033805b1daa099403882930806)))) (q (q (q (ReplayFast.packedGroup 6 0x264e95d832e92f711ac2368c82830b0614104496f874e0e94a37844292d70d648454969887a10cc22088b49223160408c490f81ba0082486c51f0a8a14723a8c36f0ea1242e1d283a700860962476c36d004123a691a847715fd2386445871491bf221c3f4463d8c7a07d2468c44305520b3245dc353069a332a437c32710de0caa45ad1c925fa110a43dc46d10f303541e0487786820d346864237807e08da43ac03f251d1f6e23587da90e7019c95b486f80ce4aea413c1f3231e00f493f481984c20cf483f47e1a4823df484680f31f811f6e2348d4c820b04147be47d981a608023eacc4b02ae37423e9c0d701aa320a3e8ccfb02ae300a1c7d1a109250b4622d838f05a11f3e02084d08f3b0d4c1a08cd68f3715242cc47699e2a1d0483f47438b0236ec2cc80b1211a0b8c7c0474180c209ca397c0d50ca6080238cc38f08851c562bb93f28ddf0acc37746e388d611a46b491b51b591b1e01f930c829711740a5461782d2193c0ff454f8c2e153a360c2eb05de0abc1b146bd8ef21df434c46a980e6046a350c0b328551a7e23993a4865b17e4196469d88a24e1213cc6db04f102f600380bc809f085c027467b8ae650b233bc227286519c611a940e8c73193ca1d461988ba4f222f9c463276d17c622793a283a3049c97b411f83a2047a156c23d0559172e22884c684cf117c13345638d6e50e22afc6a70d51157602f91cc829718e40a5455b8902238a1c9c45703e103f635980fc81070e4c04140718d6a01c228dc047261d143622c8b2489cb01bc27244e78902507a26bcab5058d131e3159436897b18ac400943689771964334443fa41e1784173440383e650c4064414988be05243b683a6880311241a68492878f18a4a0c41578c56055a1e1c46127ad0f06100936d02310e5e327816303fd0c461a886c285fb11d48e942b98a46189c30342938c1218443b493d884d305d424283de84cf1d8c3d1425d88b2092e24093c483970c9c195809f2779069e2c4811682d7045c3f387e9233e221c9cf820082cf1c0c25141578162079207ec03f05ca0972066c3c3084a0f02045c64b0b3e50842eb4085807a07a404592b28107048c3a54071808a0ae202dc0610db24c5a028c05100b60a841478fd680b73f8c1438fda80a33bd477b82891df9013e107821b1549012600291fe805712fc2904001800237bc0d380591daa075c0e981d9005613a402780831bca49bc062816b0a5a152c15d807100a2090401091dd0092242a028c04f01060754936804f0106069c76a816b005613a4937854b00e207640e980c5057614b46f280590882075c21d8325009201444ec891112260082028c059005613a476a81a7009e020c6f2816b24de14b42a581d903a6031415d807102ce016c28681571d7d0126042805b0091013e01584e9034e016476a86150c32018c030808d00ba017c2f5805112d2013c937816b0a96059c7e840518876110419281d5158629dc5548ad102c603f4724402b9d3e0164028808312d210ec030844100ba0c94561802b00c63b544f980cd159503f672382f51c25033648680b701fa13c4762402b80a2020c02c8ed5291e0334031802a819b020c02e843b00c211041929447019901460d38ed50c2a18646f2816b0bc2072c470806300c2017402f85eb1fa2059c48686c900a1059e0ec81d3018a0aec937852d00b2016c0b341cb834e072c04a405b8d4a016a0e5c1a724de3b540ec81d3018a1bec6f2806300c201749258050834f001401a808282d7074c0ec82e50189059e0b58eb282af1d0475b405b8066016a038ce751d3200cc03840fd81fa3a72066c96915850146028861b0c2a183c30c8ed11d9215749084051888210ec1938050810b3adc07f8e1e8093438407f8e16806300cc352824a80573a6c751805d28b9000676a803100560124000948b00aa5142028c1d501ce380c56f85651d85013e6f28968809300ac2748e9f0062000476a84410c2a10ec30c84af0d9a487c027808300da01a41928157288e012426f8ded0bda3b5c21d8441064a25a421f878907be2bac028855f1c9e0ebc75440519c260ebc70e4049895e00c490f8e8f00023a7c0158031009e020c03680691daa099c36684e91c4a012430a861900a21e242f684de80a339440d38eaa809f00ac2748ed50bc20004027932b294d013e76a84af0062487c000844108760c940ab8e9f0e5a3b5a015ce9f00623b5400080590882075c21d81d9009e099c01584af243e1424995832512de511c4f78021009201b46f2843b08820c94a2389ed13e225a404287d10f9e1c643f0872d0c36185430786191c1e3a4c90882fd1ca900ae76a80010062013c13380511d3e0164188808312d2012404287cf0e3200ac0338e8b0be2523c764402b8c2a0144307861b0c323b540008031009e015475983111c0a3a7c133896900b2020c02480850fa2483401591950fa6217c3e787e10e321294353844108763884a47809d1d920cac1e382f91d16036c367825b00d6139c4e383771c9a0eb420587bd1d4e056c200404f9d3e014402787431d85013e0e591dd095e00c490f80cd009e012c70c40cd887612bc018921f08820c9474f81d903ae072c010823f0b96059c0008ed511be1b3402c87150199072e0b380011daa237c2578031243e3a7c02c844108760124034832502ae) (ReplayFast.packedGroup 6 0x20f442980cc9c9f01940c44e4da50200149474e4b88f2035c1834e4988f20c1a723c07919ad38a632d81870419387623884791b5923a638688e89c0b1f4c6f14dff86be02626f9cef71fba0a5c7e74df188ee11e46614da598a602bc69f496f900a20e4165496b88f220668cf82f08ed30aac41c82c685b315dc16c439b87364ffa3a1c8050fda0b6606b8116828339043b481410e86099c378870305c637cc19883eb082e1d8c16c8cf1178a30d46dd80790b1218ac058811b1dce20647c087e9012e14442e487ef025e38d23a1c45b27fe0e6c3a1481999e22f1461a8dbf1b7601e409a8589016238d43ced19102351e3e9bf81b48dc718a437147699c82423c3a8c35906ae33c216cc7b105b10ffe45c80351b4905260a490cb279a3ce20a4ce47051e0a6c85e41419c8205243b4814107fe1d8c8e08df08e8718fc8ed82e30f510ffe3a18dff07fe33c23a1c763055e116c1b58483074a25bc16f923287ff2f141ff8750828305040a443ff99e2116c8da860f07fe01620a0c763238239048d88141186a0cc422d87430f451da60a48e4106c51b8e09a81e28ceb0a0c84042d98dc6314a0a4c45b05b205248da860f00020ffe37887630f51052616c814907fe1da4720867519e22f1470e8d968ed30abc71486a980ba018419243ff9c8205043b191c11b7633c41ab85890b3242320a4c2d9086e121c241814907fe19d66ff896a87ff39046788bc51b2e3814653414985b2121c23384371c82116c0a091b1029233c46df8dc7194e30d432a86290ec647041d38dbb025e02c40f087ff100a467c3f681ff02b239040a091b1186a02c40e383570b121aa2136c17904d90b66720845b0f3a1e3c33a908b1cba05041ff876923920dac3b1844305661d9c1d283a705b21af412882d724660f8c8ed923c85b3116c22182d907491e3e720879d086e10ec845876910321dac91f845b0ec6099ca0a83a5074e1be411f8251029e48f400f80110d7a1e3c98c83e4903339043ce908b0ed212140a08d57194e034c4fc47698ed205046ff47698f3a33c46ab8d970ed2206255acd97156a2f123cec79d19e20cf46ab4e41882a3902723cf2505063ca2722c1350c090c0622d82510601390e34586910e21385622d82511c291dae22d876b0dfe1e8a720c09908b6127421b8e3f88b61d8c13382df074938f613a93d10e821b3c79d911f054644e271bc261108538d605881e09c0b01e40b083f7207e381478b475d8c2602ec053429d853a0a8414390fa8ea30fdc6cb42ad8b461ddc3ae875080070ab40014e2d9c5a07fa719c6d90f2938be239872f1c5b20443f6891181aa2442714c45b117251940484e27896e4562712c20900ca082a711c091117200dc0f64e21a0fe3f0417f90949c3f4a0c1024ab584c20fdc8774675956a116c24c8d57147633c419e908b1cba1da41b584430cea0f8c36c922300ce50747e080d3194d19d6845876906d601ac91186cf21220a6415190751e2a094433a8e048ed3097c13a87690d9e0a8c8484ab588b612646ab845b093228ec678833d1032422c72e907f1b2e0a2c1b583df1e2a017c702816f1569387603c83f71e2d386e3b787909c33386414b828b20e53866789827f1e210e461c884429c0b116c02f8e050121385e14c90729c0b09447024e15806a0b9a421c0d305e21c2c4218810956b116c2218ab5028a49aa709c0612575382e898912d0e3a44ba6d2c00f018d27566af82611b49256e24391b287ff256c1ff89d48603030417340cd9c1610ac180830301a21eac066820c9c170eec1de81590f56083406883089c13195491b427b883e09ec139806b0bdd34ae0978d2a9c0f035432983c09c0b00dc1d14dff9bfe0ffc1fa8ce89bff2ee41f98b7e95ff1c2c57f4dfd88be4e6a695c0a903bd271e36b86988fb705dc0e141418f6205048d887da91c31bc43d147db8ec634fc62980af08be099c3d286f10c3e18ec6958dd90c332384402414188be1d8c20b8619028218fca0881f505ca1ea230cc6190ec647046ec84171396314c05887db1b5a46d49378df88fb71d8c8e0845f0f4a183c1ac8dfd0dc5186620b87db06d61d8c22f81490c320e9c1d2812f18a635a46ee844b068218a40f188051072099c3d286f10c763764058940d1a7e0b9416f8f7c8fb746c43ed876308be36b46298d691bfe34fc05782670f4a1bc44e38d2a9c071bc41664dff8682314c2258763238237640ab87ef10da124c6fec3f31a0d37d62c08df49bef16246ea4df58e5e0354522416b8b12189c0b54df380b237e460180b119f5200695a81568dc7112c6ec86e3100137c62cc8581212d200640081569bdb346c1e38da89a5718ec31b8d2a9bcb02c48c94de38b02045a6f0c0d51ec1377e21c82ee9aff124c200844b181d34ae22587d502ae0f1c69a4cd38896055a667c60b0bd530e666b80d318c92ff6435919f0e5d2c9612288ec8fb3160484642b38566110a3b3c45b04a61d9c1d242f18caa1f620b9c17305e12b7e02e80949087210c184463d818618f2565cbf701a6305255ac45b08860e8c128926a948b46ec4084a438af613542b449f981ce3f024f9c1c911cb23940e149f188ee08024f7c1d706da46ca4f6c26119e1276636f8744921f037c48749cb84a205141d449c7a81a271641c8804819b056406649bb8b3e0ae24d6c01b01c5)) (q (ReplayFast.packedGroup 6 0x45a8fbc48106fa11549d98cd706fa0cc40a08ce11806113c22a816719f61f4405887438b121d0a8d0c63727310f86215836707c1447e29185770ad53b76384870d1ad1398e09c8edc9cbf00d40634e5b86e20f8a726c455093d0df61be8cca88d311a42378dac9c9735ec5e28f7d0266447c803437d86fa33c43d88d069c53050474a8c8e880318ec2004e1b819622ec7be4e058b323e02132c43304c9380e09c8f6a9a0737d41888117084e17e43f387e9111e20d42b5871f05992f6e06a8ca69797035431c497b8ec21e4243bc7531c951f4e3be837a86fb300c1be8c65015e114474687d3084e03542c08311022e187c3f48d5b106a380a3e9c37d1d1a47bc63246198c561c521bec37d0fa602bc2288cfb0fa218ac37986188fa711fc22c8bcb0282338422c863b0f4a02bc22887d3078e077c099825d0ec22f6a3e9c4590c761e9425186f1015e114440288030fda20e4425889f059a10ac3a9847f04ba1d845bf8cff0b0204cc3148605022e0e2468180d107e238a4674437d86fa343470d8c7301a60d1443b8c0f0fa60d844fc487782823454607844f1cfa34d40ab858923251f4e22c81411a2a18ec3d29235101a1fbc0f187611a711bf622c87a486fb0df43e98e1b1906355c2368c15015e21dc6fa44018dfa1d7c3d0437d8fa6386c1bcc87706c20de456589f886f718ec25187a50dee1bf4982437990ee397c72d82ab028202bc7be8e4d1f82034c6478ca712f60df4436840106f20dea2fdc0d3015e0aac1be87e90bf61cac08b47d39c360d447318e1b02821f4c6478d470556364c57fc47715fd1f4e3e98e1b015e114422c91f7084e4684166883b0f9638128fbcc8323df02bc6fa51e988f637d23e9ce1b0fa637c438685fa9c37386c66551d38ec21e5a80fc7610f4117ee15585fb26cd392e37887a08bf702bc3f7837d0bf650621bdc0af08a20734a0c81df0bf60dea70dd1d30282386c71ccd7b0f62364a70dd1d310ee380471c8e1b23ea0aac05783eb1c9650642fd837d10da10046784e4ba3ea0aac1f587ff0fde20f443684011c96371a7cac4851c5138067008e3998a61ec461a4e019c02386e6ab87b11ad1380605781cd06c221dc15591f523ee18ec8f78e1b1c7238041bc8f949c3747d415580af039a11341e3941903be17d42fd837d11de21b48f48e1b06f70dfc1bd9301058d386e8fa84011b8e1c2c3d687611c3538e605781cd089a050440287ef107221b416682c70de21e843b092091c7204e41bf84011b7d38e680f8e3906f1482601e92cb256547de8fa82ab015e073422680cb1c023e541bc81571b761ec46ec4379889a0de28fac46b08f2371a8f7c2ab015e113443b863b09461e9437882cd1076201c1e3876123d337743d88dbea3c304cc09c8bdaa3a711648e6c4811d0d131ea0089c5098d46ee37886f30946311270ece1d1a9a11d46b451b5855602bc22881cd059a0ed441d85f5100e50628d0c6f10de6128c6af519b8de21bcc2518d88a32b116424e437d88a207343f788350f82077c1be82c69cc72fdc60a8acb1cc5097e2398853233e0eec0fd825f01a20c92735ce6b100544e61f883fb1b2d447e01e92cca1d311c4385864d10cd0de63ff880510c220e41bc43e187c2097c181437988560de416349d993b21e5a85ec07b0359426e23d872e86131acc184503f8d5a096a7f1c82f0fd50c2601c825a860b0c2421383049bf71dfc0be85cd1bf617ba0f1c44f0c5204e40f14fdd9f2a4a548634faf806e053230bc4730c2d3e5e02393149e774a9c1ba4f259006212c1c24ef782d2193c1df93d303fd3b8e425880e9dc33b846b783fd17713b861fb83ef17593b7e76f8d6f07f2365a76fc3ef07e635ea76ed1df07113b6e0ea827300224d4276cc0090022024276bc2ed05d200fe01f931e9da30d141ab8cd69d9f19540ff4ecd8032002c06346758cea426a761c45f073612720a0cec323b605046fe863b1cfa16642c08f809d97349c0578c349d9318642e54ec781f23c52761ce6702823a240654da988fe1d5a3accbb91b5239c461481351e011d5e22f8bb28ce71d643398756889311241644ec196d201e46324ebf9fe23ebc0768f4c9d7b0e9c02183a484cb0cac13283269d6f003c00280c89d67195423d81fe9d6311ec8cd4eaf890e388c06f805f04092ff65fe84929d5b032c73e8f7e9d57114c9794ea988fe4c4a753c58102353a962c480b302353a862348492917722ec7508d269d4712fc8fa4ea1869233c274fc24304820c9a74ed3d307753a6e02e926c9d3319541e04e978ee21eb231ac635097e170a74ac0d50b0229147484183830605fc0104e939d1601ac1924e9188e61cba747c03d007e0ea2746c35706a2332a745c32b064a1b5636a92ba9d1318ec6fe4e8786be127a742c63524293a0e7908f1305063c42740c00501c939fe31d87a48a9b1e942a680ca9c8f391c5cf4e7d9cde303c0588d3487370e6ca0a4e7996a601e46014e77978a01e46784e75972201e46654e71977201e46744e6f815e3e5a736c80f1cd71fe40d74e53990635a45cf8e091a991eee23c80d70e1e19442bb85230f7521de43b8e531aad399e3b194149cc70aac4744e5d825e4ffa57fc0d315fe0bc2485c3a50d66242a72bc80f0ff206aa72ac7151a69394e1a083371a4d05ae069816a9ca3271416640cd88f2) (ReplayFast.packedGroup 6 0x3340a0815105f649041ff8f010eb2391c3858261201a4f4480243ff819a1d041ff90051ed627540588c1504c230a22fdc7531cc50bee17d91e116a50bee09982fa8a9b480c88f41ab8f6206aa1eacb2709390de69ab8f090f450c3e05491da835706ac0a083791c7233842a68d6f0bf611fc6968bad1dc201e41878c8f1cba0f52187c47f282a115c0e9929127fe3abc041870908860c3c79145fb86be4a44930454d8282115c68a8ce1141e2844746847d081e4ed4696928506be2eb4647807908f619546fa80b31b1217ec0ac8e2c86f306ac746814106f233c41b28d27048e0e1ea0a935720e90de6746814108ae0de423f8c7b1a5a0e1c6658d1b1cea2e44770863f27fa468469c813707aa31cc75791db24ca160400b8f1d0a92100a1eac4750caa05841ea43879a5a115c0e98141089a18fca0a93fd23421d4c378854d048e3b841c380a903ea04bc041838d08862134154883905910e1e0a08ee1048e1134165883710960e1c1b48e71054e2ee22a6c753089a115c0e98ce916fe33fc1b483f1026e0e24426883927fe476c04180a911a10f5672b81fe854f0f541658837107620bc3e582a70e7a50aa1eac7310e6e0a9c7f1942a86f3115c746814106be4a449da8e1d282a4d5c1bc8ccb1a1a346c71b8c7286f30de41dec24720e90de666b8c6505562bfa166c75311c106ae1bc80cd1d1a05042a68e391a2a307c23f845908a202bc8d0919b1b1e01641e387ff100a214c3f6883911ae0b3416582a9084e10ac22181ab1ade0f546c48ea50b120a6c14087450f560a5c1de43d5828235bc60f8d1508b246846c780af019a3a3431d87a50e96020c00b800900220314714825d175a024403c81351dc906ae0a08459019a34548cd8c1f015e46846c783c7100a20e416587ed03560a5c75341ab881e050468a84592336307c22880af2342363c1e3880510720b3421382a90596200c3fc88d70fda1ffc8cf80cd00b2283c50881ab02b217ec0658d891d4a162414d82810e8a3e4c3d583d51f4d06ae0a081ab175a09747678c8e835701e409a81aa8a9b0de40668e8d028238042a68c351dbe0d946938ecb1b2e091c1b488071b7e1d8431b87a10de23c245bb8f89025e032c2a585c8900f113c09c8f25078d15360668459234215346078d1b1a720da41f7862903c6398c402875311161e8c3d286f10c7639f472a454d88b2468423f80cd1d1a0504123844d100e46ec6148c4b00b20da41f7854d1cde100431d82570f4a1d4c1c3884d10720b2415484430e96020c0048011232a106473c8b53012204dc781454d87de0da422c91a1189646ec2268247085a0b2c5bb8f09106e04dc4258b53070e10643a9854d1f15201e22680cd048e11648d08e8d028202bc21686f1059620dc41d884b100e07946f6861f06d20fbc3d28753070d38060668e8d02824eb41b28d271d96386c123840104ae41d22fdc459081e1f4c1bd826f07c910b622c84a30f46032c9ab8f8f0e6e0e0e2cc90e086f30d7c746814106f238e46a38d15183e11649bc870b08f2466c8da8d6e86f33a341af80cd0f3210b41bc845926f2468470e8383083238041f78d1b185235342fd8c9a9c03116406681411d5a128c31d8f090f4a431c3a982471f350e0e8d080cd02823b840a8838321150de669383791aad10b6746835f019a1e647008e1d1c9630d46938d571b2e0734227870b055610b2725c0cd0282120422c825d0936468477081510707392c7848e730f4a18ec73e80cb1ee23e241c18fa09ce71d4c3c58f9b048e403c86591e10e4a30542268e729f37303c68d8d3906d2398a739c247055639cc807842d23c230a2725c4a30f4639f4065878b1f3a1cc47cd4e018282121496d8c351a4e3b2c70084111c954b6e22c93b2a5a3111c1c452cda862243a965c2e306c14b0e8ed9431080649fca1752bf808249fa95cc1370c094ace15583370f754a9e239847b1b591f06155844d0f814a4622b92eca5171c3c88f4e539c3a0bc47295283826e4a061f88388a4d3001c00b8152a41310ac1b48c9b24123532930c1411a2a323c9308d46a4cb4ffca188152a4c30aac90447d98b321f62400c8010e5d496e2319480a4a30fb41c7524d88c6472200fc01f2497118c22150918e4a4242731c44f1cc6078a923c01900260382922c3f1077d490622a93aaa3bf477c2f8437d9abe11dc65b40cd9a0e0334920939706f949063d88cf09daf118c3818ed7238144e689c928aa47f0da41c3521f994e15646e14b8988ea33ec3b8816524f90f1623a8b890789485e7bf90970216422a6eacdd50162313a90acc1f016236223b2c5c50b8e1d9426652138d1a1a4c388401f8d2a007c1ba520d802e00240634c398f621c546dd47d1802e031a066c37d028203346018ce11872341c632844f1d6220343f791f70fa1069e1a281a6a4130d1457f4e978ea60e2a3eac44f03c61f5267dc64d1d2d0bee09b8c4a819b03341be8cfb18a635a48fb82fb1bb147de231816685f7371c1a0844b05f533ee0668cfb0f62355a67dc37d08c6059c06683450f621d0a4ddc64d13751d0e0a08c351af636ec22782fb81621d0c0ab40cd9a0e47dc674814119c20da43cc8cd708f2300c22781cd09020df422a825d02ce2dfc67d87d102660fc405887ff100a200c43087ed10960e243a987a50c123b442c480cd05f6))) (q (q (ReplayFast.packedGroup 6 0x10649d48437013238fc21c845923424e5c8fb936f0de2356c3d1860b0c1218340f5825f0e6e1cc40fd425f84e61d0403581be83f743dc87d859d0a2a07220f5d34f05de07ac01e87d0830b007c9f4801f083237fa0b5c44d06d21e6438582ab280205ac41988370c0223ac41e884b0f5a0c0c1d8838882d70aac1b4844d26ca03bc9ac415f84ba007e22c802d0faa06149cb801f282a4ff42f991db01f20e6c172849f05a611f41a291a10f1649941c3801104e6388c0a4401f805a06149cb91f70faa1164337816b03aa1204385924d093e097c153815f04c210548d081fb02a20bec1e387450df21bfc16a82e30886007c3e587a50c1238941048273024e3cec80d47cb83aa110c3ad87871db61d2c34c901d20363dbc09387710da617bc6ea4745a0324f4481c43c78902116437887311ab61e8c304878b1c4a09cc80b42a7903200b20c2ce8d005a1f541f58185282a4ff49ff91db07361d4c378812f01520a9c3a29231078e0c6c1c3474588b211fc24f839b27fe50540e9840f0106110c8d0830d24ca0484102431b848e1d12153d1db01524ffc09793fd0de250543a987d5073611643cc831b05a648c41e384790f960a9c23e8e8686370d7c9484185805a1f5422c866f030a120424f87d904be201c40c815f082a46840fd837902a20bec1238b7701de3edc384831b2025206620787d4900f1bc48dd86f30946088c5ea47d9805a11648e6866e8fab11643cc8099093a0cc4233848108fa11fc169866f054e50549fe85f327fe476c3a986f1246204bc05487cb0ec60f1a3e5c2ab06d211349ac9401039e20dc5b4884b25011ede226836926b11d1622693ea8e871d0c114821d17ed1d0e61a8211194d18f66ab822f173d17d661482111935135e6478211183d11a6601821118c910b6641821118290ffe15590e8878f323c10b8bac870f2dfc10b8c6485a7320c10b8b9e854f326c10b8bb884bf2dfc1118c0283f72eb41118c1e830b2e441118c0e82d730541118b9e82bf30a41118bb8828305ec02e81c6819b196c0c2402d828203346c98d0706ae0a9c661802d1b8e111c23683f917f902ae230863c805b03341538cc31a0e0d5c1698457070e4ff48fb86f11bb200b41c9939723b64dbc6ee8d6901524a9c0b5402da3ee37642c493fd0de2505431f845703a6330c68383570282364c5f0807907fa00b4157835b08fe110c1ff83670152046c3f380ab276636b2055c16104bd00b66838be100f216242458cc306ae29ac5378d691be2034c1e081190bfe17d43f387e9233e221c0fd85350a76057c0ad802d01561ee447c87b6870f135c169c0cd054e330c68383570282364c629844f05a647dc6ec858902ae02c440287ed01aa045a169c0cd18a6050422c8d931a0e34fc1238da506ae46842168ddd0de225bc1e342a7819a341c1ab82a70e8605040668d931a0e0e1c6e383f9088e0a9c0ea835718a647dc2318dd90b12055c05888050fde1fb4436811b092601cc03c846708d22f848d08175082216640e2911705a63e8a1c3c2a701f20a9c0668d0706ae05046c98c53089e47dc6ec858902ae02c440287ed023601e412e8be0854f033468383570282364c69f8247054e1d141b283868e8b0a9c26bc141019a364c6838d3f048e115c2c093fd06f20bc68ed879b21c10a9e0a080cd1b26341c69f824706ae36941538dc706ca0fe40d58be105e211a42088fdc85e3314c6d281411b2634fc2268d7f097a21b46ec8835109218ec165887709ad0a9e6838d3f0282364c6d2825d17c206ae123835700f20ff415340cd828203346708357035638e422a91f71b1216243e58c8f0faa074c31f941527fa1bc41788d47055e11fc1ad8d2d08864de41ff8bad0e9635bc06080790022049c0b080911e150bc632a847b06ae1c2c17880d3108620441e088d7051e1d123eac141191e362490a81a7272e351a0d3c47b05e2034c0d347cb828247dc6c484552342363c313825d01f22eb460f921500f204d408d919103c11d46058879d02ad03e62f99290819b1ec40d580cd0ea203e43a1d1f70be61f621ffc1f5269e0b9a1bec2831e9d0b366ab8cf1083638f455a40f9835647dc6dd858908c646846df8751186a073422781570162201440487ed0236045c73b80d101f22f6c3cc8487019e26ec6e1416788ea33ea07cc7510e86355a066c0cd035603e49dd9397035611549da92912412387476894150ea646840b38e711c8e3b047298aff10862034210826110922dfc9418cfe82cf3b440d584552342050478a92650022388a07cc1ab0be603360d580f908aa46849dd80cd06ae05040a882fb200d03e60d5835b08aa059c066835723420ffc20c825d059a0df470e92091076113c3ea87cb0ffe2014401883d11ae212c40383ef052e0a2c15180f91a99201e0b391a10f962064403483b819a0d5c60a8c291c6e2fda403c0cd089e1f5440388030ea6212c3d1838505c60a043cb93871f250df622a936f07fd0b36066835710761f5440c87ff100a467c3f6811b0b120df46af82f1196d03e6385847906060c1421580f907160b343a241a7a6da069a40cc7d501621ffc1be8d5f103232da3e5c7d502721f2a41dc0cd06ae311460a8bf71596162423c8e98900f1f5473187cb8ffe358c4b58cbc8eb311e417842d385a600f41b8815487ff11548d0835b02ce) (ReplayFast.packedGroup 6 0x3cba263cf27051e430a234d0e31ea20a04885442d8cba19c49178a9b044e2a02085c10b1f02040c78e410b821604447734105a11a041478a42a3885a43bc87a82a31e5110b62168f39051a3cca216c28f0516446a1ffd3d5282608b41108a8e878f0d3462a43b584fe41d219dc0b118110cd619a833a871311740e991c911da110a19ec2f905ea422219dc33b067a0e24663433b9a1233441a48aec866b0cec19a43b180ca01740e243a19f320b14864438b98b631ac1a48ab287130ccc19b8ac8866b0cd456b834715850cee1a6834106a6331219ac33506762b0219ec33d06662b6a1c3c1e3256a185a1b8c011000a0552190c64f02d2080a18ec637203d0c6e05a86f312de172a183c0b50de6131a182d41527da4ff2181c2470696403a17dc60f27e2016216dc70b0caa073c1b484750f320ce43e082ab11de203441f87ad03fe0ee418141eda52a4dec0f642d3a7f20e12166c7251f95021e92380870d310af6032818a827f030409f81ec820f043c77581071e690a9e157886e854b3df478a80ed1f8109c60038e8084bf001c00280e283e3005c00880e0810f021c00d80e083d71bfc3af87a283cf4d5c78487a082bf3df4123815e82ff1d341ba415fa52a41d2016c4731ded007e016801f14e229b40bf84650c7e50549fe943127fe476c3a986af0de204bc054815f23ee1be405d8dd903ce2f848d881f10276364c6ee80210c4e07ac6e384470e2a12444448179109646dc6d641eb82fe00b400f815f03ce4f9c5f041e7845e085c6e380f91985057e016817f27fe50c4a0a846503a6007c5368a711a7e0d440f38be1027607ac6e3821d1986057c6e38d3f2362364c22693ff282a476c054812f27fa1bc43a98d69280220dc4258491071a091c68341eb803e34fc0bf802d06a2079c5f091b11b26476c05493ff025e4ff4378846526de36b45bb8d0683cf476c05493ff025e4ff437894150ea6119411782171b8e330c94283eb0736341c18d8d9282ff007c0168c530422088c1148cc317c209746e3416b8ca2035c945401f8f62007a0afc1eb090e4b34041820508860ad40b9401f82be05ac9fe91db05b6074c231941527fe079c0418443003e365c05d8a37147650c40bf813b00421be4357863f24b61a6413884870e122f6c90f817b04bd09c600f8a3b02be05ac9fe86f9282a1abc51b863f24b61a648ed82db03a6118c9ff81e70106110c0bf91b11af6365c1b480bb286204ec0108d5709121c2c0b98cf11dbe07ec6e1825f89ba1dec2f741fb88ea1dc467d927b278d079e0af816b23b602ec00f8a37147650c49ff817f027600849fe86f9282a1abc31f817982f2104492d86bd0d3209c41f2417f803e00b493b815f02d64ff48ed82db03a6118ca0a93ff02fe020c22184871aae1c2c1a285f30ec60b320bfc1d3090a110c1b8836b234249920b5c01f02be47dc6dd858908c61e64016922f0e8630d40e680b10c5605ac6cb847502fe121ca0f86510e12148c6e18cfb11de221c3f9853b0b3e1bc49198dbe82ff007c016815f245e1d0c61a8d57068a1c2c23191f71b7602c4315816b1b2e11d42c48a37147646846df817f030a35ec3b584170ec6099c3d286f10df2182c30481e719f6370c0bb82ad0bd6271c2f641e791e6235c4ec4185889e0a920bfc4750ffe23ac41e8cfb1b86081c06889ed060905aea1188cd01a2182432087a70de21c2438a9289223d057e00f8d2703ce11940c291db015222ec9ff812f02be365c0b591b11af62ddc678416b805a007c45d8d2703ce5054232818527fe04bc8ed80a902be365c0b5808327fa1abc31f81d324ee2f1431e848724b21c2438291a10ec615049328d7b237244e41b4865b1712370a0b5c4750ea605ac3b18d7a82bf079c8ed80a9282a4ffc1d0801f1a4e11940c29431146e28ec0bf91b11af611340af81eb27fa349c45d836519e2091c5ed8fcf0b0249fc2a490e083d74ffc09d92cd2845057e69388bb1aae0d848fa82ab2802057c4198ca7107a034c183417f805a079c00f8a37147649dc24291db282a18fc23281d323421d8c9328017002205fc1b884031c3e081422187d3063a0fa20f3c01f1a4e22ec016922f0e8630d476581cd08a207ac243941f0ca21c242c08dc303f6365c23a8cfb11de20d442481e708be35ec433836904be0b2c1238cf0854b18a49c7425f88a21bc437982bd1b7618ec3d087530ec20e2c09c8dbe83cf007c0168743245e07ac243941f1b8622ec76587090b0207ec6cb847519f623bc44387ef1a4e30d42288185234236fc31481e7187204e431d939b1af507ee693942303f610c422f8d7b06ca33c4123841104d20c847cf8875219d07ee46686091a4e1e9c3d2836519e21d8c6bd8f09048e3e2433390e083d7007c6938c3508a20734765802d0e8648bc45d8d5706c247d4155815f1b2e07ac0c2842f283e370c22f83ff1af507ae155870b076a500432688331b8620f410380d1060d061637886f3094636ea0afcd570e1647d40ba9423285223340688dc30c820c1c38b884520aa160446488970ba615b200fc02d08b2007c9b78185272e38740af93e7272e10b41a2870b08b24dbc2fa84192752026421b8e3f08d2135c13083ef06d207ac0fd82e304be04040778305108220bc42b82a5278e1b7c3b7879484bf3e4c9e88fa483f7454c9e890fc83d7)) (q (ReplayFast.packedGroup 6 0x1ebc4af4b698f6a2da25c8c54923b52da63d78a408cdf19bc274859b16d12dfe341868b0dd12d4e0588a5894d3152417180c88cdf2d4c5b48b7f14d219bc2748b91172e1a4434584af0a923eb4388810122e61c244994b918d221a2c25791710e221c7c8b9466f8c6213bc25686910d1612c4259861d0cae1c448b084d50cdd2dfe25784ad2142429c2778f1e94d312bc7a48b6909d21354348868b0b2e18bc9c98a690e221c247aa4b69895e12b45b48f431e9213ac7a64b69895e12b45b484f309f245525b4c4af095a4564277916c96a712bc256948c964f121c1044aff81624e4255ac88b0a6929d6229849e9247164449142b990120ae251dd1350ba641424e7c6eb0dda0caa46dc67d28cd0206076808081ef236c4e78f1f01ee3f1a4e7c10d01f63bea46dcfe11e6e03d4847485f852a214414c911690a3450c14891288dfb18c437e44a18942206c95e481f9db2054a40ec2310cc5206e02193388cdf1c24534404f8cde013c7de8a8a8e8748bc2168a8b1642089455243ff87fe1d0c55e8b2104262a923aac77b0bd11bd69a18593268d1a8e1608f8c8cf31ad44e346739d060a6c14790728bcf04d473586e28bcb08a40ab459588be18c49cd458b8cb21204104440582c248dc1f88e6c807f0e6401f43af8bca4e9a126c5270aa908de4e789d107da2732042c2dd046d00c667287b119d500a635686a71476162c01380850d961e143c4869b0cfe1b9c355802900622074428881f10be236c12683af0bce19cc20285948ce71ce488c45e78e7244ca202c3810e7219cc3aa84b70cf21bd415d82c51f324ff408143afa1ca452c8c3912f0702123c2028033832a025a018c6cb0f0a1e2433f86ad0d4e1aac2c58029075e00c4872914b230e00cc35140318062165639c90c8806300cc01882c122321a8c89943af947609360f58364804f1aac353867f0d96009c014d15f0e3e1c448b040278d961e2433f86e70d4e021455a858b0d5a1e1401490e51ea6461c01384ef22e2179c83581a110360eb41d7879f221900a636587890cfe1a9c0428ab50b1628ec356869b0f0a00a47ab8f27070200cc39c824d0b2a3cda014c6cb0f1219fc37386a7010a2ad42c58a3b0d5a1a6c3c284ef005229d486e91750e720e0435191250b2b207440f885111b619cc3aa84b70cf2165437a4a758052179c3888a750e3e41b48c581a110360eb41d7879f221d2b5e83b908105023c5a3d1c033049d1e861b2908e8b2b0aec1b2458b810a28ec35586a70d5a1b9c3c4878504ce0c740f584010f4218c42c583550b2a1e8c3da8ad707f22bfa56bcd89096e1bcc1b291228f471e8c3da8d8e8f470fe412390d30de61ed46e845958b2a1ed469c45958b2a1ed469a45958b2a0fe43da8d148b2b12dc2c185952279162e2c58d111a46348425b9163227e0e0486c458b8b1635dc6db82470de643922c5c7a30de635d46dd82470b164fda3d1d15f096e35d412390e4810b28ec35386ad0dce1e1456b8ced27fa099c18e81eb0f4610046168d731b62347c6d78139048e02d43799011010a3e3a56bc6a70dce1e1456b87a10c621ed467b4ad78f0a1e2437386ad0d4e2b5c3da83f903d61e843188d2f15ff091c8684ad78f62099c6c24acb8c5e4e4a55ad14b0e3e1c448a64a75a1ca1c7c873410382064882538c01f151529b6030922294d74eac3c14a3b8f0a1a9c4ec4a378c5a4e824f8c62d13e128460f08a0f912a198a4f8c5c313db184433449d988b21e8a302c6210c8618144ead2c50cc5033624080cc938f18b48d249bba56a07fa4b7c5f1256a0e5a4b5c6250c422a84a0288f98f6a2a6a476c6cd09bd23a606c88e891c309d4139867d26a5235e3158e348fc33d943f040bd83a602f2421c219108507ae23181ea864311cc190467788ae4a12220c62d097510d622786768003110400086f1086a0bb20e5ce9f0395234622693ee8ba311ec2e844bd88a212f2466cf4309ee3d42464c45103c922ee0be9242912f119c2214877885e0f8a096c13d025921d632386490c863302433c6b509a121163238649157d210e2368396908301ac8a3483b825e06fa3b5c0d313e10a9624484428207003c00280c481e30a940788ef102063d8238cc54b0e3117d62fa876b1de204447e247d385360a04883474d8e9a3d0c3e98f50850f0a1c7a882891e5d20de21b842f074920be00b800901911f5611f87d4903318fc3d448079d1e49c23ecc45324cd013e32e804e854713ec8ac429d853a0a8a3a6c74d22ba13bc8b747d584860ba23e9c4ed1e911d3627a84fb22a90f1e31186211b6d0e2e1c583c706a61d321e3c3c715511f463788000825b169409647cf8c7e209a143c2870542442a3e5c6ab099d043e61b8dbd01622c8a085c6250c461884621404f8cde013c32e866f14ea089c547404f809e08545394109957e086c546410788ee353a082c105020e043c08481131dd104160858104853b0a743e58289053e3caa3e5c29d1e620a1479f436d81622f92096c36d02591dae2fa80f701fe3c723a6caab068e0e2a33ac67520ed0386003800501c11d161d483a708b6096239bd16d22f213d47a647198d621f3a078c0f701e23b9a333cfc3212e03cc7bf463d80c600e404a4601901607fa2facfc11d8e42322a0c0b3015e2fc226bc03915bd131e1ca871888d311a426382830536) (q (ReplayFast.packedGroup 6 0x46e1ab811a864b0cac4728324818f003c00280c683a3120432c8e250b16156c0ea84590a1a47ac24e80a303a1238e24388e28a7b14f40ab456d8c9615ec26a856c801b121c0064a5983f23fb22e8c1cf0ba1285e22b863326e6285c8c741818b4a06042f64a178b1625a42ad4a11815e3944a1249ff8b8e51dc2e149c18152465a006c65911c6003410449a5843211b473681fe932f18a409c8a10931f007c494497f811e02340104969813e00f400649238c621964232918f26e650c44718209013e0032489c46324b607ac3d386f90d29243e15791d9085e0ba2040c6c91ec5012e03484e0804b012c0128080920f195c96948d991b24e32300c6490c02198a38cc0410e32134435a87a8801b00348d340cd801a0332481c00d16490e26006838882f300340bc4183801a060a0b9c00d02e50dee006837a91fb003448748b5801a22d2473c00d12d1072e00681ca91cb0034a3643c3801a0f0a35ec00d0d7921ee00692e08d3300349354695801a1a62010c00d00411a468ff86870a551a2e01d84ca8d071514473456591ca025a258c6cf1c2512be38687091acd078609a81e0895b10f421983a2867b011c28d87dd2629009e36580270dd10b2e12382ca854f002495042a185420a2478941198ba6429a043c89f11110036489800d16d10056068833c801b12c4257800d10f6005415388fd0d221a2c3418695124604640438599120e3f1208cc11909590a9e4cb82a7002a12b4006887b173e03e4a0291f712fe29643f788c30c8a2072257d1f709590a9e00a800d10f608c45cf401584ba12b400a811986b60a9a00ac00d10f627fc00a800d10f6240c006887b180604643d789c082330d14006887b0b2212b423b80d3040220443f68117131e1ebc8fb8b52802b097400a800d10f61ebc5e2401b86ae01e408c40159c8612b400d801501c6003443d857d095e46642cc8fc5215e1594852485f88fa285a203c40724350cf619e8e20854f12b422a93b51c861a2c23f82a6895b003443d89a5131e15442568571172218943d7885e931f1ebc4c74b9184ce307c6fe4a17880e4cba4d2c6910d0618fc4d2863f1ab62e44256493388f60e5a43cc47b10f107460e884428cdf10c49b7455388b20f561ea8098895b12b42a8d3a9083235b2258c00d10f61ebc49944ad942e12c433784af002a12b445c8518896312c42568551183e154a337c00d10f61ebc3374a17932e1a4434187051c8645ec38f917c932f00342be887a920f265c06c80d7120d210e2428208865b0cb4431438f871e210a4afc22b0d39217e4c7895f142e191442f4c1f8d221a0c60ac63b0e09298e06a8a6a94b321ec3d7893314b2263c531895f026a235a183c451060d300e32386491381292e379869c8cdf19bc5254bc59266087c4e049658c761542481cbc51206087c4b24bc5842a2f1224cc4570931248e2c28922927b189442f48fd91fa24f4118890691fb087c10d88fc978b08ac4834b7f8dc604d43c74a4188c61e9a42fc2271481214642f885094d7189411586c2880b04dc2024a418cc6225421a480b9016198a4bfc6250c4625fa4ffc7af13fd289e05a8f6a9423078c9e585b093ab01fc0da49d38aea4fca4d2c7051ab5247e229891e925b114c49643a788be0e9a4a0c481262524b61b58407074d247e2408bb2923715f44ea4913801a21ee00f892c8a7b447c44787fe8967089c09a8a10859b08ac33140ad8272409a006c00d0cde19b4601801b002a02b407186910d161c4449982cd0f62246a166c9330e1202b448386910d061434382853d122603647fc400d8cda0b345138515001902b631884b1096629aa006c66d144e164c31882cd002a003400d80ad0cd21964071887b0192031c2f993fd282a0b9448f878b134a1ec44a049a5934a274c06a83571be5247ea0a82cd0f16026243dc01b002a038c348868b0e2218c4341810110f61c24382850d128104060808eef01ea3da2080c10101de3bfa056c66d144e164c31886910d16005425884b3015a1c4448f8a410c2a47746f78709242203b47074a418d221a2c3888631002a12c4259801b0c3a196407187091e463e140768fca923f18c400a800d096212cc00d926f0192031c30e85f30cb2038c07b40ad8cda289c2c986310d221a2c00a800d096212cc00d80ad24de03245bf861d06b20d143888659148227fc071853c815b005448f91dd03a6075452c89c1015a263a48fc631002a12c4259801b0c3a476c52c8659131e038c48f89c096ff003400d80c9018e17cc8474a2796fe0b322e8c5230aee174248fc0b11bc121ee384870d128214f44ff42cd8cde0b3443d891f144d29ae0ea8bc490f71a4425684af0a2e1a2c38886310ae2147403982cd002a006c33486410cb2038c43d87b10e12246c4d289ad81aa3fe243dca41126625044e0835910f525064998a41096212cc4a0821d0c3a19644e0491f8f62292a166c6310cd20b3432b868b0d2a11645358794859b247c60a82cd135a26a632c8d0a859b19bc2ad89a9076e03547e48e430599247e337891f182b10642578015001a12b4048851c9807164c48f4bf7852a09f48854a3b947644925f0c6570bd52f6e240935497ab104c3ec4997922603544cb49ad802a26b254ec65915392f1632c861c977318248c7466f801a005427480950cdd2eb615f8fb2973f) (ReplayFast.packedGroup 6 0x64479e81a51e0906460c881a320450e261c4819d034640021c4cf05032e3c321c0c1a9033a415a1aec62f25b909063398e83210e0a0483d423788da087439741e98c5a168471d91a481e703546f1402d8ee200b2074c77116d1015632781631349007631880130032015423293fd2786007425d866d03e6152407184030be64eec0f480e9124a03cc51740e988ca18c49c98241002600640718403242617cc19493bb01d203cc3d8892e81e709049098329043a03cc3d889fc81e70d0471040e9922e28cc51e8a2906ba27a200ec0552786007493240c9839e194c1da405580aa002c00e80c9029a03cc074823707022554099820f01d624947b580af0162277c8fb8a4c870304e41c0820f20150e06075813903ee004c00c88fb0422078c3ff919f01c60e0406a846317223d7a1c0c243048a03543978e11112d08de11b88fe81d318c43b085c701d24c6a11bc0c9126a03cc00e800b029a015410b8389130204dc80540f38c6208dc25d896081d303cc0744237803a002c064814d00aa18c43348659127226f409992130e1240ca079c31d0ec215142e440eb8016006406291f71d9903a6349868523420c742318704819318c425d80e9048609143348615046e03cc2088add070203ac24183db0886245c23180c881d728f4349868d002600644f4871b01d61c3c06c8fea870308dc1ef8631097603a40798411213103ce3189393097603cc20c838114661ec453243818c624e4c25d80f308321a3434b8783003a004c0c9823723e210341c090b90ba64102206d061214e05a450c821312e50d3682590dc846f18c425d805501d24e4c11b89610016007421791a10f4a26bc0aa8139069a1044811434d937a26cc34682410d2e08fc4ce80f30f061dc43c59015206e4074141899081d30fac02a80e9046e0d344d083f913210d36318847d272603ca11bd3a903d326843d889bc81d30d341ed863104860914334866d27521854221846301d103ce346800b0026007434b81930f06070c4bd815481d3002c00c80c5048208fc0748e1903d22424079823681d3004c00c80e30d261a34120800b048608fc04a85150e220d94929832f12120cd407443dba7520e021a6c3eb0016004c00e842f234205549e0866d038607240c983db27561e5428a8b9723ee0d341c0c38107bf084c10e88fe870325dc1088916869b10bc9d580c9122e0d3402a435d8c4e17421a6c42f2342119c1a687b10e5e24ba1a6c80d0fde0d741c081e306990e063d88a5e86bb25dc0f18a2e82fb05f42e6405586ba0fac318800b272619b45098381063a1d844f880550f2d0e0631886690cb226640e787990cda15c43208a0d1412167c1c0846527fa07cc37880a90a92281c31383b58a464cfa1c0c3b50016004c00e81550386064c56e8380876b26640058013003a25140c5815324ca066c107897086bb004c00e835d128a26a44cc93c1141a062c0b1838924ca25c41079040871318c4005801d0ec24f0c0a688d886bb18c41ae84bb13310d76318868d0026007434b81f7272628341ae8a130822106450087830326280c3b88169208e087448a435d941a07dc009801d07120d740c94389a0ae05a4500835d95ba0d721c0c7b114050d7650187b114250d363d8898a84fb164c336417583a611948e440c981e605d406489c3081e27741a987a08193270c005801912860314064827d07120d92064c00b0032031406489c30482004c11f8e19129e22e44ee930707f2276a0bac0f3048609141da81751bf20d344e8847d08b2110a1a6c0f311ba05d47bf8df9076a1a343428697048a122c1a68f7d06ba120c45a91db08be07a611f8f79001600744e6838106fe3e1c3338f6a82eb0ed446e868d0d0a002c34b8245003203140e9817503d20e241ae848308ca22d21c4c1d3081907a6845834d13a211f424c41758016006406281d3076a237434686850486004c34b8245047e253c4e8834d132a41d41ef817501d2120c45a838903d227341bf900682eb002c1218013003212140ba8389127e0fec4e643df848209141ef928d090a03a64e4924701d226424cac00b003203141b2894f88fa4d6a1dac8dd01e6002c00c8349128603140e983b5081a0d921dac3b504f9250e120823f1ef23dec13f8f7e91bb103c46e89d1069a1e8246ec40f06921e8215fc2c520fa0afc84942c5858a0b0c83a40f381e60c3c4b346678ec20552134c42f07bd03ce0798268881b11f422b91c884d323741a4908f11ba199c20682410016004c122823f04d1199e46e8667081b250c2068364928702cc005801301220d9423e8497128601e46f391c8928702a45c891e5129d2376005801311ba2b5c4ca8667173e02444a180791bce0d9423e849723912e7e1988409081a276c4ee846d088e2ff256bc2410016004c122823f173e09a656b826901212e7e24281d52392125c1b248dd86ae423a13ec241047e41dc840827d211503ce120800b0026091411f83eb1c320244134800b002608fc1208e19012a02a400c88dd0016004c11f82411c32025400c827f0532421c28a908301e6038c7df43b5848208fc1da907e91bb41cc146907b0a2a438407188dc8ccf02a4120800b002608fc00c867515ae025428a80e30ccd259e4e180af12cd2e4649a80af12852da61b4924496a715d49df4b25816602c460848e580f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x296c31789270c9a247452741d193664f04a028a5b12ae25dc0e889b092ef193423d8977135d26ce10089b31461210e4218a1a93674f041008a350c9a080c51284a7095211044d1847b0ec21c242bc856711321f2440a88f3135e059c3d6894b14361dbc2088790935f083c1cb49a58f3219343b640878c4e14dc04385ae9303129425480b10c5614da4a2c201040615ec512491d8c56129425584a9039a02c44c047318e6242aa3b6c4ab094e25122b7c76d23810806100856f0f62295c2c7c62f09750806101858f123a1604100458f8b1e1ec4498458f8b1e08063d88201043a26fa4d0c88312fd267626f84e10cfa00142664999899a28da100c9bf08da0802006c461232e02ec8c780c10019265626584c9000a4712100c0d50401264649c934c92ff1294253807b09fd258699085ae8adf1ec42ba856f282a4ff43a986f127862584530496d895228844fb80d90d3e4e4c52d4961894a12ac25486270a6a021c2d645838f6226322b7c7b10406263452485830ade24c24a8d3f5231d0c860e687f2840726a410189bf0f6226a41904945927222a42eb43218642080c4824539937e23f44c64321864219b2214c6310cd50c8610185710b2618c4214850d0de226a44d589bf0f32194419081cd12fd0c864a28651094a129c25488d301521c241908538928b080c25d89628853080c25384a9147e28ac4d187990ca21c242b38891085218ac54e89788853221c25284a9127214dc0e680a923b625e2190d2890acd080e33685930ae2080c4a289310c62073c2528321147e295c32984290a1a2584378889112fe221c4c685390152234a2b7c4a5095210943158afe8403129c2548653240a0802190c3210406129c25485710ca615ba4a2c46d0642080c25384a90ca619b42b8856f92620354902872e8643080c1908a3f043a24c2190c6310406194c13e866d0cd2295c2b8865712c224c44488899042e084406a8887102a0c820fcc1f90add080e4a2865508f618c425384a90cda15c42c9892101aa15a444c88151d62080c9c98950928b19b44b68655094a12a42b889910a1a25844a286f11122189c443853493231ec448c498f8b1214da4c5c4a7095215dc2b4496d8a5a19543cc8631039e129c254896d01aa15a44488899110e24e440a862b0c4e3ac410b821d130e4e4c1904987929628c49fd897893034cf429b497f895612a431580b1267d25de40789738f8e256a4b8ceb303fe11b451f496d8aea160449049698c5e47ea4b3c1cf10cb12ac25488650f92258625384a90ace15a406a87091261256e25584a702c6175a4aac7530df90c86252850d08b21bc429c80a926ea261449b832126de25d24a8ca5112420c840b1821d143e254456e8a2a929f15c43364945a80a249a2fbc07907fa06d22dbc45324c516ce2d985f70b6d09165fb8244928723ec106493f81621dac069834514890e9e1b583a68b7f14fc2df9218927312a425587f2926b119431f92c2925f191c3248cbe8bf70fc41b485fa8f9f11943e74929882a50140a84925924a3cf414090d0924b09fc1458f268087010c81f41f388c207ca491c2af065d245e21b91ca922b245448b8b4b02722f2248bc133026e30ea48acc1b174e04d46c0437b8d9600a4a2d400b80160dea489c00b12d12426005897e91ff002c489400d8016003247ec00b142d033600580cc8307002c0c14173801605ca47dc00b11f91af600586bc8787002c1e1469580161a52010c00b0041015e02b92b091cf2c6c54f8213156d2376319929a919f1204726489781b20aac724401d888e007243dcc150f49205e243924a8f73068478f437b88b20dea1ebc63b0f510f4e1288902847f0f5c1e98442823b08fc01082b50d32205c9114053823a014c3dc4851905e499240ccbb904110e661cc80fc8fab0a6446745078076141c96747d18c26184491c8d2b1d451e8e31481390b611c4e2328818831f0024002818e8ddf05bc43d46a590a24382349c57f0fa9078631481e08d1b07544ad417d882205f2342c0372615060632d818082eb05d4491440788fa101a2f2c6a50f45109622585e487c310e447341798df61bba009c01302f10f6e21283e08487192c52140eb8f5e340200ac0151c423f2c17b8fbe803b11b492886168017002c075801d125103ae00587af125d00663b191c08017006400587d0803300744c7400b803a002c0ba898f08fe237400c801d07b6002c0ba898f08fe491c34280d31f8d006600e83db131e087c342400b87b6116400e80eb08fe47240058897130d002e075824300160064062845908fe47246fc82fb12cd090e23f835b048503ae00e898f07b603ac342c7af137903ae1ed88dd0d261a343898897248e0f7c069880d1f961fbc342942501d63d8405887af14aa47dc4f248dd8f5e27f244bc22b043e25823eac33701ae29aa3e8c7b50f5e28f23d0c44f02ad1c6e2c48de519a500762ca801c87b707541ed469787be034c522468592da1c2c4c542c581b21c342ba8ff284c710446fd400384c2098c00142c18b3e265a15fc2bf1f060b147bc82c11ef919ce32492368ccf05642eb45d185fe0be487841df815e077a2e4c63f03dd12667eb8fe707723ee2206c70f01b215621efc649043e1daa144c21503c50916861828921c5090e121824508aa1f543e8844287b7120422c91c88323) (ReplayFast.packedGroup 6 0x2622043c0870296258c0a1897904ba06ba0a5c087028625e40a5808b1312190c0d781cf131a1e644d2896d083205640b4876f12ea11f433783e28297021c0a5858312f1052e043808b131218844b941438b06021e0d7808b0296021c495814327f60e4a0a1c08b14a612ac2538143111e229c325898b0bae034406a80d702b226e497489fa828718fc25284a9110a226c0a181f5131d050e04584a5095604bc0a185af14b9021e0d7814b010e4ffc1d38643094a12ac253812f02860e4c52785af1136227445388c30bae05642bf8663046a087c51589ab01f21f3c9724087835e052c1d38643032a129425485870c464ffc097814323b602a429b8087110e230c3318235043e07444c343a7924215cc9ff812f0286249c187808683eb022c05480b303ea11844f1439381160e4c52e862714a50e4e3108623149d06c624388fb0409052e0d7808b0296190c0d887b504071ebc51f41b1a7fa12941c993ff23b646a4097854b04060e9c0d88398874f39943308eb8840739843308eb483a309744d841b1894a12ac254862112c106be0d7808b12b21ebc4ae41af835e0e9c3d7898c835f0e9c0d781d103621ed410143998f5e2982101d3c3146106c60ac81630cd6120410282090c124b9c469803d01474a44240845703a64ff407c80a306be110c09188fa835f0e9c32181d10956129c2eb88a911621ff429c85b30cce19ac240867725220fac198941527fa03e476193ff23b61d4c1cc86f1025e02a40d781b10cbe080c50588d113c1080e9ff9415094a170410190d913ae279c1238a148cd750144d8466783a20e9c2d98667094a4ffc3da9415146217048504667846208cc48c45b3930650143da89788a73129c25586430bae22c440a821b03fa14e406a89268a73086ca028970874f07440458a5d14de022ca0287b114710c86232863f0e321724022807109a21ac438941d183a2090e045814a840719343cc84a51d7642840ce876c8403102c1d341d18f5e07440458a6f046224c20e8c98d094a12ac31f846503a2190c310891b12a107460458a6e8297007c495408b83a20c84121894f0402052c10184a7095229244c6853908ae24c406a869f0116288c0b1936f12b9021e25284ab0952021a0e8c24303a10c8612193c114ce090c190864f0b66199c0b1895c8ccf080412183210c9e16cc0b48add144516ce0a586290402129425584a70bae22a444e89550b5913fe57786688643090c4df894f0402052c25384a90ab6224c2c542438402052c25284ab0f3220ec3268243039a18a4441889b064226944b685af0b5a05643b8812f02721d4c2c5899f125a266a190c83b0c9a1e640a582430c52073449c880d11061ffc100820303ee11ec4d78321076e253430b81e3143a31b45024321848611ec41d864d0f32052c31481cd127220344d78883113621f40ed894f0402129425584a709fe26944b685af00e605640b4876f025e0c8420c81be848720ec3268799129e16cc3358967040625f410084a912c6199c2ad88ad01a224043e482428cd7210c31785b3107619344a782010296080c25284ab11fa4b9c097887f134e241433585af12762684450487f8402210c31792e7025e16cc41d814b094a12ac0e78883113616ba421c5b31085199e10084ab094e258c333858a908720ec4a782010dfa1d4c28686f10c9a052c25284ab094e12a42d6889b1142229c441888b0bae073c29a81590b1626aa2d9c83b0c9a253c25384a90b66226c44789568b6720ec326894f094e12a42d988ad0f92255a2d9c14b0c3e20ec3268201094a12ac25385d50ee2116437e87530b6604bc97393ab12e920ee3cc820102964f0441d8985123a210c3138a5110cb46a43364843a782080447e89b5039e253c432483b8f32253c0a584a7095207343148651127222444ab466b8402052c25284ab094e4b9c22b812f26de16bc44d88a7110617540e78771133d0c86100814b126e252409c885f128d08069e082010956129c2548a351086252c51f87990c9a20ec4d186592762286c3b885d5115221fc2b892d70cd625e430f832090ff080451f93c1146a210c4a5883b13464ec450d84ab094e19343b885d50f8e23c40b388ad0f9212a42b4870f01a2238c4f5483b8402210c4a58945039e4f0451a8a3f0c9a1e640a58203144a129425584a7095219b44ad87f3134a220c43f883a92b7052c10086270c5228ac8d48978928b08041018579144920ee0ac8169113613fc50d85af00e6104441d489382b203440454883895612a43cc864d10c5210e1008203144a210c4568883123225144bf4843a782080451a8a3f0c9a12ac253895b0bae268c0ac81650cb2210a0a5c8930402052c51f4893a80a224a4b6c4ab094e2642449c14b14c107469e08a6682970744100814b14624f0c4bc414b83a2052c32c88fd271a260a0a5c97703a2247425584a7112626c44b1814b08ae0e4c4cd93ab1276267c0b2847501d2479c2eb48938406224c3368571136618cc22b83931a5a4eac4b68a46936707444b9d4051305255e3848566912719b42b8897703a2247425384a90e12159c449940512ad224e4b9889292ef07449e089852786296a48ed3c10c9a19544c288fd136907460e889b30cda15c448e8203280a291c4d8863127522b744b6c47f12d9247632c8799278219b49c684bb0ae2)) (q (ReplayFast.packedGroup 6 0x49fc06a87091ff1194604391db27fe1c4c3d481d1233202ec335821d045e19445b3466b810e476c05d91990f524ffc38981d1194a085c5e18651a7f60f0c09d83210c6223fc5cb890907331b941cc430f8fde06120b5c31d12f61bdc35e4087861e05ac328871323ee021c0e883590e3219ac05787b11bea3302389c9a90f5119ae3d88d3c8a33164c25f85188ccf02bc69e46518ca20c3e6e2830f186605ac3d481d123ee19ac69280af135247a4652430f82d61ea40e88dc5153a47dc652866b08f60c3a0b5c7a902d6074433387130eda26a4043476d8b2a1db43d88c51100226a4660466782d619463d48a9d010e07441ac87b119820c3e1878df48a9b118c8d04175890e05d20b5c1d11b7205ac6528dc508430354329909b0e1215320b5c16b03a236e43d4848702ea30cc31580b10c6216546bc87a1100a222c38a86f10de61e9c2318d2482d735540e886671b721ea46e2870b0ca24acc06b816b0f76349444c84210fe214f416c89c118651ea60e884a7003d030606080208edb112c2238c1c8ebb0dd441785c88e331ec462847138f62375a37fc7af1bad06ce03c83fd03651a7e37f86f90d29129e3da84a68cdf1c345a9466b86a219aa105c229043a2fd20d8c34506ae33520b6c487055e118409f816d036223ec0b9875d041505b60b6813b103119ae1ac8d248ccf0d141ac8d5484971154125465f889e0792303c05f0325175e063926c8b831624254413f88c204fa2dac35b17a916ce3d78c508b5b035406b8c808a7314e462845838b2237da29cc7af189d14de3d78d048a6b1ec4660408788de11b4660400d8c660032029c08700a5000e04380028a5f021c3e144db810e1ef2255c133026a3632254c0d3022e1f9c3f4919f110e4e7c3b544a78f5e371220fc7af1a79101e3d78bde87b7087c1188b6687671ebc66042a182c218020e8cb3b094e26a40e84243a49e09cc03592e483a30a8455d824303a20f6c1d98b39042a4f8c55143b384860f6c1ad8af515a20ecc56e8b1304c22cec38591f70c6210642ca88ff160a2e5c37283ef0e2e1e5420f90fe87b72b8c22c83b31576073c121833103a24ea49d5846708fe2c4c59d8af507b61e641558b39042a2a8c8d891db27fa2c1405486f10f6d0f6e1d98b3b0f324ea423f8af5157611cc0e782430662165458283690f8220fc44b43b39576090c0e88a890432083c10d8b1f15462ce49ba939508ae02a409785f315c614343788243066216549d58b0516262ddc568430390be2104203424384860a8658f87b11675095624388e3041205b447d4243a776090c544939d04aa2b8c5828a89095623f455d8457276a127c589818d08fe058456881ed15ea091c199904884ab4e745828b3b0956090c47e8abb0caa11ec22b93b501324e5c58983eb15ea05841b48ad104c2419c1dd4243a776090c1508aa315122c140998ae3095607441078abb0b1619649c6809902a2103c568818f04aa0c0a150c1d115462a241078abb090229d2121caa303a22a2410788cf1575080e32984a883a312ac59d863103a2118c3d287a70f622c7c4d494050b2a2aec1218aa326ea4e5406082e3272e4eac9dd809902a6080c0c6878b00223b6481e904315a209cc1504243967612ac0e88595160a1ec458f94051666078c3ff919f04860ecc1ad8af487672cec25581d10f622c7c4d48abb280a2ccc2ca8b0503c61ffc8cf8eb311d6195423d863108c61e943a9870b0f5a0f6c58983690766398a1edcb3b095607443d88b1f13522aec23d94051666165458281e30ffe23ac32a870b0f5a1dbc8cf824315a20cc441e863108c61e943a98add081e11f454483db07fa398a121cb3b09561ec458f89a9157619549bc93bb0485074659d8ae303a21ec458f41d1967612ac3188595160a136c55181d106962b4226dc4ab0b2a2c144d48abb0a1a1bc422c9375272a02a409793ab16260b6c57a847f093e2b441988b768957129c59d44a98e1a036491a920316a5129e3d78b38894b191c2b98523246a036438790648487090c589439989b61472121d2371511080e9bc93bb1626058454441d188b2113ca028d5b0f4a2ccc3788ad10ea604e40f18247100a200c41c884b0a5e0b2205ec35b082a1f62043c2430f5e021c12180bd044e08b410a8537147d02f610180870486189422c9405017a201440188091116227c1cc8a61094a295c31d8dfd0f4a28543a981d0894b021c1218585130224c21ccc087048618940e684ab09521e643238606817b080ca0282430732080c04382430c4a129425481e3094e28541338dfd0de218ec52b85850a6a2224443889f1186021c12186250cc602f432481350a6f26fc12e895c894f1ebc1214203894e080c121437386e652aa253c7b504850f8e3bd8790874f1dec3bb869487271bfc3d441f58e1a11dc8ce41d1810e129425581390b6906be20b8790829702a409785c88287151c19040cda54617ba05ec4a5095618842d7408784861ebc043408b8cb62f6c24091db27fe244c1044087810e050c0a5846501161294255941523421d4c5378a5714ce298431085ad113a230c0e88a3f1262164405e89bf0c9206ba05ec4e7017a50c406641d181161ed453741af843e198a0a5c46527fa50548d086f10ea614b41c9808b094a12ac2548a6f14c216b42c28ab51141050e4c6808b0f5e) (ReplayFast.packedGroup 6 0xc1c57348998e121c345d0480b8e12321217ad12b22120bd47f947b981ae45aa13dc8bb04f51c6e10f880a81470974051453584521c6a0f4c65703d106460c88898873b113c29a4391873a0e422dbc47d0b6d1de620c892887b7067c3dc40e988ea03a21b9c01707b508f63bc837280bb017445c4001a39e0abc23f835b000211544674003847a000a009c1eb00251a5e10f869681d3059407448d98c5a2362493c45114210b3631282cc805f0a64017446f841e25ba235c46b08de11b464246718afe08b232dc57f150912962be87b5120a1ed425686710cb612941018dbc924b172c694465b8f3a1ed432d491d8cc6506c48e49219706172c5a2491d81660cdc16c465b90a212b432d89058f5e356232dc78f0ce2196c18387af1a51196e338865a8eab1ebc6e0465b8e1a118c8d086450c46198c46088c30fde196c3d788188cb70ab46fe869f0c16223c29186450cb6159c26987548ce321443388904923737f448cc82f02a524164828851a3b6119431f8dfd2342005c4284905a4f2089c3c748ad8c461fa43f68887118e14ec2ff8662895b1ebc6de414190a2476a00bc017272e050213dcaf901b22afa01bc039006e12b470a4141802e241427388ad028247dc47c426384c609ea482c905280a005a482c017115a11540a0865d23ee16642be88f910021204045891f0262127449490088fef1fdc3fc889d118a4ee433148f992021ebc47c49018f5e2be247ccabf04062cc221fd20f087e0ba2469c7af11751e06137878091a3374c6c887a11899233e26382e68967189425947818f020f922e2c03b006e1712465c54705d5091612290c921e60a0c89648bb81aa035c642428b9e6e446414590f291634464896828d21e522b60a0865d0afe47dc2cc90ac8d6f1e5435b879690ff22b443f82970516430a456c92521f119d633a88ad051a385a456d07b04fe421a454d0e111520a6413f91069153450c14190f6914f4cd42f44899a52e3c7a44bc6090c26155a449c6810d121ba2444d00b216e16ae2d590a08f8b075c3e248838f5e3362405c64910160f7a43fc9251e5d1ade35b83a690fb40b47a6819920c5217e1d3879481c307c4070815290870bb435982e690832e845ac842117311f363d78b808a6b0da40999280893304dc29a8662835f04dc33183850f9a232a00bc01702ef1ed43b64017a3ee15343da8017055a1d8c34f94150ef606bc1e3857f0f5e37040878c37178e191425940178afe1ed41e38141002e1ebc40c8645141d005e3da857f0cba16640a087c30c7e0c8447f80170f5e370465480d502ee05c42f784d9093105de9ff91db1f8a1c649364017a7fa1be431f87c303a6196c0bb8016907f035406b8c788a9f182c2a743a389ae0e8a36bc34315851a7e34f82668d971b5c365851e90771ebc65c481f9ba604d45eb48199b8235f40f18c36902f36c461681e31ae52056157881690031ebc59b47fd807601140e0439388c61d7c1c945a58b4a02fc01047f182622a84543813316050bbe9a193df05dd07ce3f881f315891fc61fc83f315f51f665548ac304062b320bdc461231d05c60bd81710fb1005e00b92648fb303048ed47c38c7e1dec47f47c186ea1a2495d47bd91764a940be47018c164c7237dc7010df61a522d2c5a500411ea681f8f970a391b9e37286e70d2917b624389428b47168c2f64699862617322d2c6992359005e00b85a5270112666de865d093236d2060c0bb0181081e31086231ba505060a082070f521eec10a85828f771ebc55f441388261d5c3b1826727760b7c41b47b784c20eea3d4c141040e08ac10f82218f5e2fe2103c207272e1ea4110876c8f53081c9cb8141046a087c3cec7af195116763d88abe8933167471342078282081c24c86ff8f5e042224cc231043e4a1a103d3e7040d08ce542821b156d08b62b98b30840f081c1168221828208843d98abe845b1db4103c141043e466411a8ca10b0e31e432e83450be612620a0c22d01160504103876d04661ecc5464207828208d4118927883e70fb45634141845a05dc0a087872829050609f82070fb6050409d8021013e476a0bbc13f040e05dc2f78181253201a43058021013e07ca116c6ff045a08d4115878f8f5e30da116c6ff11f21bfc116876d8f5e2c8a37fc4e70a7314e42c182270ca31ebc54645838f5e2a9a29cc22b046214de3d78b548933166489343db810e4e5c0e881b107b616cc43a83b323ee19742c186ff127e19421edc087280a074432e91f70b0606c412e849926f20cc429c83db0a6e1ebc6ed8bdf00f21e740f04499810e0974a0281d123ee06c424c865d07b614dc3d78ddb17be36ac09a807903c20fdc3c744998cba06c429c43db9baa14e405886fe836306c4043820ba77617cc2a841b18c7e021c469820b03a250147338d5b24ca06c441785490cda007c2c883db215906c6105808708b24eac0c6863f11a6356c73380fd27fe501438c9265282a07449cb82e303e202643c587871c4606c4139814918c6335467380d309311c66008800502a51c4e01b881e8cd71ebc6ed46518f5e359a29ad22d0bed082e043825d010e028ea18863f25ce501473380a324ca0484972408783a2021c3898535041630cc1088ca48a6b021c38981d10ca2087429a465183a2194438987a9194a476ca1894150ebe4ff46e288650112))) (q (q (ReplayFast.packedGroup 6 0x509c253866323422304461841d1b81046e2be893c820f041c0ea848108b2046c33b80f927fa50549ff91db28621abc93f8705040a1bb422183c90105046e40f81870c46046ca0285850f5e04d4467836d0c8620744968382826b188c2d981d1096619aa08dc187020e12040ea862306e6190c2c287af0cc6230446188c70fde22743f694050236060c20a8dfd0ec6099c53a860905aa0b7c92583a90246053c0c7820d01a204d4298801b180904d65538135166d046ea0286230892046c46884b31809042649c85ca820f061c083863f08ca50543a9839703621ebc084879d043646846fe8585076504260848585030e06c4a0a875310ea188c33188c3118e22743f68e67280a188c3db87b325721a821cbc107030e21d431181b10b0a50543a9863f0f5e0e5c3ce821b0a9a37f41d9cdc1081635f21cbc7af282a1d4c08486631182230c8cf889d072e399c2a68c91257232fa1cbd3fd282a1abc3a983970c72119c23b80d11cce15343ad83b306b60abc19243b39aca4ae46a44107830e21d408385850c461ebc29d866311861fbc47c892b08b24eac3384107830e15cc43a86230766041c3ce94050f5e14ec5fc8cbf0cc62304461841d8fde227409a41078c46086c0b186630c022304461841d08f611cc8cf87ef0d32366425580bd020d1a6623191a1248237043718c36876721d425386992482198c460919f11ae19cc1d948d78f5e36aa450c453275512ae10d860108f612aa0f0c36903c11da6199876890a3479c2ec46a196121a8467147b79b222cdc3db8d008f67345c57387b31a7518de31b88a09027242c1334767a82a1d4c72e86048a73204c47a8166821308c408444ab8a76198c300853908e630aa083d237020e0e5a242c41d02ad11c60b281631561108e2558c1d026e31220f0c4710ecd04d60e6859f0dc6078409a842285670ad4492418386d612140ea924b0562116c159818288932c2421a8aa6868f111c1a38247089210ac1c242018ec608023dbc5870462188c35084991a751d9e1fb87b68a6302c446b813511ca5014680411b8b0e08c431180790236308424c94051899046e058811a884716bc2118530881704dc302414188fe0502165c34b0595060e20587630ece3af435e8183265d14e646187ef0be214e46484699844e086c5fa44a58ee241ba119d4311ece4ffa0c3c7b5035e12b40d78187046612940c381af169a08ac54244a5830e06bc2528233811608ca252c187035e1a620c3c1af030e1ebc5eb4187835e129442880170f5e2cc469b9405030e022c6e98da7188e24dc67e48518f5e129423f81af166232e42c88649280a1d5c1038dd31b16126467e43bd86960ef234cc22704622a7a0d7c57d0d3206bc3aec7b524f106be34c81af002e1d0c0fb87af0de62a344af893e8e871ebc5c946998cba1a6400b8599128a214432e80cb0e863e04059875c86db188c553836d166d1a660d780170cba166404594050196252411889470705061e7ca818726f2103c34c43838462188c3d783829293250c3d78aa7044e292a4a3c0b31f0124b6461888728050e0e4678c1106da34ea0d7c1af094a197400b87af151a2e4c2c387b5178e11fc22c875706f22ebc5c08247070522d61a482ca835f06bc10d82310f7506be0d7879d035e005c252847f280a1d5c45a87bb01661ebc64881ab18cd22d63118aab0b0e24b20d7c0170cba06bc2c388b5128a02cc48d80cb1c09246e232863f23b650c49ff91a1123525163d787b51a5122d60d785870c92005c31184a508fe50149d68757116a1ebc379894519c6340437f8cea928b02cc2c388ad0d4122d63d78d3b1a2e1ece24c8ccc835f06bc0bb475d8eba233c05a87b315351d7656d87b315cd06be324857d002e250c252845908fe4eb40d781d327fa505473388db0ebe1d6c45a936b0eb906be22c94050c46032c24e87570ef206bc3f88a2692871ebc5734141a80a1d5c0a0492d98ea31a462a8c710c8e1262492c48324c5247654780b515551e763da879c91f3249461b46ff84361924202431b848e0c6a338c8c11186467c3f79237125914ee113821b17f114e646088c3233e1fbc91b85f11ae108ce119821f04622d8a252c4a50a72022c37f853b0f5e19c237fc4a50a72022c29d82310dfd14e629c853a903f089c11885828cf72d1c1158a7c8ce3042410f8b6a8c6f222c33d45ff912a0b3229dc53b0bfe1ebc6b045ff8a76129431194050f5e2e846b28585002e2be468784b301661bcc1a88c17115a045c04588ba8a7718dc25294050f5e081a259c58701620db609a84b303c217fc2fe88051006222c44f853b06da16c231bc7af002e23e469b8b31094a19c415583370e3632e40458c472832249c40187ef0de2227c4618d5b13b2198c31b87530bfa374c40f85b091f312943d788f9123a501400b822d172634ec38d8c75011630444678645096523e63d78017094a22e404588f8927f2dac0458b54923b161c322891c86db1bc41b6493b8b9602d472849398ae6283a49bc07907ee11445bf45d1815e1742498c57f0e3506be54b8a9915422a44226836907e2091c0d745d1848e3db21b6c75313b1042ea02810a85ef02cc1b642f585ea17447ef82f71fb1242e21b890a925b30ac2e58d1c925731d42e58bf8845b161c1164929860e31d2467cb25154e02d457348b9954e) (ReplayFast.packedGroup 6 0x1ebc6be410f8956250425587b50a62076c3d78b23045616441a28dfd04ce18ec37884ad021e22b416c45338d961e0a298c94123621e3a255c91f1bfa18ec2594337866e12aa259c1350eb90ac615891ac89570aac49344959a2e1a4c610438f88da0e3a23ec47717790a3e1478fcc889305bc72d443d86d2098430b81691d39079616589c503c90e3e10c838e88733d2c7ae84ed1e8d10ce00480050325107620e8433053209fc8894433a1d60a34862441da29e434c14190fc880723347a643f3808a13321f4cf5322fe0a3c88643e38da21a520c7c18f25250f8603581c68107020c9814269886209a2074c64d01d21dc40b288508767105422c87570ec6204a1d4c3a90352067c78743a99e82067482c439788f605a43b8927d02cd0e0e06c936486cf16844ff431f87fa4092184d3af11e505ae208840102d50ae6221831f07d107b623281ec855b10dc21e836f064909d629187990c56073409c859f07921fcc3ff889b112206142b585330b5d09163cc859f1062059a0a2c0d90cdd04f609e8145004101461568763082e0f8c34f4015802a29c41d493c100a107c606b80d516b103f615c81848123192c9af4051935201445428b6304222d34a029395286226a45b18bd3150a1bf422c876312364eac9328f670be64e5c5da81f1173205a406983451f710146a02850d0de226a437e8459012203f43b193ab02a209149cb82751a1615d407387170e120d9c8f5809908720fac3c58149072e0e0c05482e706122384080916b00a10d9e30a863111fe143437c939708b24eac37e8763135203f417182df02920d9c1d98b9686cf0fac24a877506ce1d2c76c810103a229fc0fd8a7a87671b9427486bb089109d65b28a8704222d3a122c9a908b24eac04886fd0ec6143435788db0e0a1bb43758d0b0c2a0f541bc81490f160ecc1af827504890ece23f92590e96004492b8992829329dc5a0821116ad03f65468b5504222daa048c50d0de226a437e845926ea4e54a1881b101521d8c48d93ab01fa1c642f9939701320fac3c5866d012209cc2b8814907062d945cd840d176d0e0e3cc86270b3e0e0c0648b5887071c3c2cf86270f3203241c14149951a2e848f1834502910e0e5ac8b5d16b60e0c5ab439796a22e745d58b7d072e2f62128c25100410ea65388015075226a41d943c98c96502a1d9ce69232e02a41d98bbf16be2a045e3865501aa1c245a993c327fa22445e086f1110e189c4e943b3896608743d88a8c875329c44d48015123639a21cbc33f027240821c1c36903f50db61b683f324150db65b983f917450ce631685c6863714e430b42d588660ad42014175883a137a016c3690059050631586f3070500565388175002a05049cb8595280a0b545cc8bd7169a2a145d48bd103c61ffc8cf875913522d8a16ad4050b2a00540a093970a1a1bc422c863127564e4c4d4831b06720b545aa4339802a1654a028459275618c49c989a9063605049cb80e710821c2c06b87171f950c6e0c681510fe249247ff42d596d618ac058839681c30384396909081c3425439f90ba802b14340a0937505c602641cd91eb08fa0b9447e9395272e1bf422c94050f16038438c8e2304e61c5c120801510821f620a0c50d0dfa1abc38286eb0b2a50140a0891b02a20b545cc8bd7169a2ea45e8870b0272403216ac595280a054406583a905aa2e0c5c98b43170a2e3438581391ee90b5616a8339060e0aac47483c8828350142ca86fd0a1a1abc12b814102a2032c18d8b8b169a2ea45e88b79150a04e42e8431b8a1a236c37e86af0e0a1bac37683b3066205040658595280a0f841b68b55175e0c6c5c043e1875205445a18b851c062e321d9c47f26f221ba1b6c1410752143437883b306da0f264d48b3e87671bc41d9836d8c560db21d9c42114e505d6255817507922e1c5df8b95060e2d2454e83b2879314c41e487b117250b563798b4505aa24821e4c3e102ea0f2418387b116a90f860ba8a9d0792080c259417587c22efc5c386f3150202cc0ba853b169105d61f08a81177e05d45af8421178d0f8629883e10f622e4c37987b107522d54546853b8c563b221f0d3fd11b650543af875b07c211949e181750b2a18c49ff939324ca1f1424187b109662e4c5d78bdf17760d3c00e42d5900a18ac05a82d48a631ec45eb441d80961072259cb5f0f622daa255c631095619a438b865901ce0f2438687b91f9512ae231863124b61e9c37c8b970dce12ac16f842d21621c9483c90b505060c5484244aba11e1cfc8584449a1ce453481987d5230110b65c087b116e9107636992a506510f265ca87b117410ece1018b5e86db0db42e543a9875202cc0588b42875329cc05a8a78872f2e8454683450b810e0e2e580b506db201416ac88b13a5081e2c88af0829f20bc75b818a826b041c3d781350f6a36f209ac1070f5e04d41188b30826b061c08387af1bae4eb46d38165280a04d431f8e6725ce50c47b39040826b1ebc08381871bae4eb46d38135197250146e98165188e053c48f8d8a829f113c1f885e6826b5014103816508e615f430041078f6a061c08381350c7e1194a0a84a71bfa46843a9814f04621db2102c59f0c6e16c20a7c5850f5e0eca09ac107030e04d421687af0b0a188ca138a0f11f104d608381870b0a1ebc09a8227186d04d661b84630c46)) (q (ReplayFast.packedGroup 6 0x5f608d822d0462116411681350c761e943a99405040e046c1bb810902a205f434e80eb284a1fbc4cb88c30bfa1644166417d88b205f2116c44d023650140848537015e509440288031072212c3e68349045a04e43ea4207826604dc103411ba80a116408483771002160c4b587f10ca204d421a863b10061e9444f87530b6217f408d42218f5e2b520bec3770576091c1bc90028213082c084817d043e08ac12e822082fb4fa40be422d848e22d416386f108563a5c4ec417d82fa1ebca0282070c4209740848c1712622fe2103c7af189905f6084848b280a097411682f502fa1ebc0f187ef11861894103859118ea005c43a8662840f078c3ff919f0c4a0f7c1038d0f0e2a0dca0bec92f02fa0c1c3d087ff233e1dac3d78cbe860f1ebc6e942f585ea164429d87af09ce0c1c65c42f5a84a1ffc8cf83df0f5e081c31288bb062108b612e9405083211648fb800b0946100431d86f70f4a1d4c11682630582107c1d3879506be1b3424d85ef08ce056436582898f5e31d2131c7af1a7508b622c863b0f4a1d4c25186f1280a10640848337284a200c3f7889f118605f4160822d0d761632116c7af1aba0e846b3417d8f5e3592084c459083209743dd8109042a4eec24e817d0b050426105810882fb11fc2f9835e8213097442284190b0608b48e789430212116412e87bb0b06501440082890ffe467c20c800b094618ec3d28753058207441d0877b0f2a254c366817d0bde05643658eb308e62c5a116c25d0f76160ca02880105121fbc4618803113e1ffc09c896b039e211413182f50c6e250c1b98715065a1e6411642f58b06098c8fb894284c74eb412e884504c60426084863684c70974073871708b218ec3d2875305761eeca02841906ee19741af8379087a07441d082630b3615f487082f5048e220a21ec2c1087908161028d5286770cec69048199d2208dc6cc46478c86191c5ef47c18f82110a3ecc3ed0fb114ee321853a8ed31894a0c80af0ed22012196c59f065a198a40ac4110d7a1e52409c0d502c63ee2405c0d50fef045c9b681fc8cbf464c32f443d95e62c4421e8ace8fcb017c0c547158c86283c144462386a2087c31180b30e2a237c07943f9888e0fe41a984928fb3111c75047d58f5e2f7234ec7af180915ce6b8857319210e36226824707fa0e32322c6f10d3a2512244c8c30c8a15f433140838912020a084c62502111f1661b86250c86283c40c47b9886221da3dbc145240611f221ec3ef087911de7d681dd205510f623b843c8f6704d494347a78f5e338a3d1c7af18cd1dd60b792de8eb3180c2b347579d120b623a7c61717451cd60f18dd289cf139c642472982b24e220fdc36903f504f6204813c8b1b18842c647118712402a116c52d04590a8610d82a08ce718a472245bf842e2f2a2c2c585002914d61ac853483ab075440a4573843619ca095c12b0ae50ac605f82b0826b065409a45438a8616fa24cc62109311c3e31087f68ddb1c3460b46d3921246ac01046a39b22091c68042cb8de602cc16543a188b2002c20084a30dee1b9442f42c38da60e8416186a28da743945d6912e8d97192410a89bb05111aee2fe87a28d2f019c34b469f889a091c34f46a181aa2cc21a3c3f9068d1a7e1f7923e84cb10bc13246998e1a202a347c7530f45183e4678b3083f70fbc0fd44e79ab2139c6b34235845608d461b45b79bfa183c74482670ec61e443cb802911b61c1434786ed0b6e1e0a2a0c1691531080620b845f027a080217bc2f70a8231ba34bc79f25761b3c28f413d86d609b409e82b383b20aca349d2bb0651043e4e787048033043c349837700324e5c3ae469386ee00643b18da91d12505409a87b5177e2e1c5258b488cf7463438842bda4ae0af233bc35119990a8623982a08ce30d541a58ada8a7714ec16644f389e645ba32dcf591e1a174c7a444d989b224322c2c5850cb519ae705866b0e461ca48bf466ba30a1cd48c04639a2ca174c82d45e78fca09aa00cc5e7003118063d78bba8bcf099c3b1841508a61d5c04c8437106e3af465845c78d0219f43c141f188a224ea0d7c1f122d500663ae81af003204d20d7c5b31cce3a2409a87b516922efc1838b8680a3041c2e380510bce087c10a852d035e46c42c145e78bce1eec3d7822b17f1179e29691b1035d01462e385b300a2005c29681af23621ebc2c285d1119e0d1434b45d18f5e22e2028c5c70b66041c29681af236201443d7892917f1171e2e385d1043e3a2431b45d18ba2171c2d980171d1218dc8d886010bcd18de3d78b308c0319243b5880d0fde50943d78d368bcf1ebc62345d19d12061a2e3c1071d1220ea150c62105411706386912a8b6716cc08385c11cce171a2e0c5c1020e174420985e68b1b163433142078b0a081a2f3c5e71202164446986250f5e0c4468745e79cce1ebc60b45d18f6a24122e3c5c7042a087c54a45c797ce08ac55645c18b6616bc087ce890269041e3da810f020e170412e8d408b8325044824107821e1ed42d98e89123e041a2d9c7af1a9116be3d78ba08a772254a124107972a041c6a844958f6a0b62087c4950a76043c3da824b05b115ce3a783748ad702c40578d128a77043c24a91f7026a14e224ac7b5021e0b6405185310f5e125229cc7af175d14c63d78b0889571ebc61042278cf6089c1188a9685b3) (q (ReplayFast.packedGroup 6 0x1c5c07388468107042c041816d0f6205ca0bbc5710193189c064417388d611949b980a915f232141ac821d1be905b600b801f15ed020e08587b1021605b4041846526e6122c55f834127fa4b2c38b80e704f61a647f2408382e61ec4041417388ca4dcc24580d3068208749fe92cb13f1020e9ff846526e6122c0e98173282a020c9fe417388ca4dcc054844706864ff4378801315ce5004419883d03e9004e9fe863f07861be4009416d802e042c0b6801f157905b600b813d02da2c540b4836907da4ffca0a812f0ea611f477192d082db0d0c24591db27fa4b2c073879b01b21c347ef8fe51f821cf420892c10922446a09ec017003d042e105810b027a466419a836102bf039c38b87091fca20fc559871715da1c24655413d8216046c8ed93fd259604f45598c790e160d1438b80e7029720fc7f2413da3b64fec9ff813b27fa028496586f1282a02a4a18846506ee074c09e875b172e1c5c09a80e7107e104436980bb066a1c247f2413d8f322c7458d859f0c4e19b42b880c8826b4dac152410b82162194084410b8416042a08dc017003e2c82085d3fb01ce192c6548d591b8236f413d8717039e1c342cf86270a4619bc715935c8213005c00f8b3c820f148c2b340f3855e116c34683d305cd03ae0f18db6819f116c20482b3027a0dac97f826d04a1029e54780d717cd022e39180f280a30d641a78ae08033036454a4017802e014400c8e67092900663da8017003201443ce8107090e0b643ab8dfd0ec6099c25986090c1a105c04581eb03aa0abc4f789cb06de17b447d832502e60b8c053408b80a21e3c00b8757095a022c11582d90c8a099a045c0510ed900663da80170116014416c865d0b2237f430f80cf0eae12b4733878f0162087c00c841704ce1d8c22f859914963e044a2880705c607ac17282ad0749033e38d85b2811705dc028c08b00a23a24067891f0f65033e04584130766022a028c57d0116099c74480cf043e006402885b5082a0804229847f09360cc473386f10f5e03ac6088623188d03ae07580b1043e050474a8d1c81d734dc3508a6a80a3022c067821f0032005c0288413082a16da067c08b019e399c2c182151d520062067c08b1cce160c10a80191d1218dc00b85b30826399c2e8408b802e03ac04591f7021204d412e85388117022c07581090afe028c04580cf100a1fb4075810904ba005c11384ab0f4e1ebc68b8baf015e50aa084c0170f5e3242075c0170c92022c10f80eb23ee0dcc09a81090b22042c310871b0cc616cc460847f06b6467c69693790e9d042e00b810b0e364e5c2d94109a80a005c3d78d9081d75014045821f0c92005c07581090f4e046ca0a93fd0ebe1ebc2c88d911a2e2ebc1508621026a01e46b8800b0dee198c20786bd04de231c46283e50fda1fe40ac942b029606b208dc109011607dc00b80cf275a1ffc8cf87af0ae62eba084c45901d611fc0458017083234b424d833109561ebc2c88a631a2d03aea02808b002e16cc3d785911b22188438d40cf802e12aca1287af1a2d022e29880178cba022c0678945002e47dc2a684a70966190c3da87af095a0f1c3aa8b230b0e03ac61b941527fa1d4c3788109043e4ffc8ed85f30f3a04bc054816d0b32081438b83450b81042604587b50f5e033c4a28017094e190c591854d0eaa47dc256858701d61d9c61b40eb845617fc0f140cf8116033c3ae87b50f5e2c8c118859101d630dc232941523421d4c3aa81370e1e17dc67940eb81161ed43d78b23019e1d741188625086a1fbc24440cf8f5e1ed40458cf301161ed43d78b230b220aec32e8377048e033c9fe81ed05e1033e123808b0f6a1ebc591859101d61e7422683770f1e08d431280af062207943b480d10de2356418e84870f8a033c04340eb81161ed43d78b2306ee0aec07581ed19e60d9410f83bc81f31b3c1f240eb81161ed43d78b23043e1e3c0578b2306a20aec1bb836502be33ca045c11b011603ac09a91f701460a2432480eb011604d48fb89430462501413185910f5e126466640eb8116046c0848651045a1d0c310801723ee03e420386470b0a1ecc0c3821f0b5e198c8e788c1081e467c30b86008117046c0be80a3011608c4a0a8753280a16443d780eb0f4632fc03c83fd026e1c3c0da40eb8f5e022c2c8817d026a002c118811b282a1d4c32480eb0c4204dc37f849908161c3c38d8ceb0362220c20783a10f0233e40ac90bc81d7022c3d7817d04620ddc08d82bb03da501408480eb0d4601e40d58f1101521c4c2e441878c42161438d87b282fb0ddc08d82bb03da501408487cd048e05f433091db24ca43848d4882e82fb04243e6822d0c42022c08d93fd0de250543a9817d030e161420386470c0a198c09788c30b9220d405488b482fb04243e68247045a022c1bb811b057607b4a0a875327fa5014005859121c215242e4812f0e2618140d8817d0dca13620bec1090f9a091c1bb811b057607b404587af179e01f4793408b844204243288135280a200409b8621023650543a9838d07fa213c45187fb2572074404587bb0dfe086c4ea87af162e2cac20783a08237046ca02845902fa0b3409a8231040e47dc31d82630f4a1d4c17a85f70f5e333217ac5910e1d0b3608d81090a6e08ac312822d03c61fbc4618743002e47dc32385850cc508b6a0281090fa9) (ReplayFast.packedGroup 6 0x2c340c18c251a3202bc10d8da106a226a464a82fd1be9060e8e88d950436368458680a326ea325417e80a9030634641a88df48307086c8e88d9526ea02a40518c951b422c348fb93971b36069c6a5416d8432089454740c3899a19e4265405180a22c7205ec13d02f9020e061801680b3020c21583c4809f07ac1db90b4802f013c02c80170496051200bc145036a060c1158059009e005c10080bd082a089c0d6870b048607541fb82610e2e43fa00bc1df009e01640c1822b036a04cc1bb8481280a47ac0ea8151272e05b412180170e2e098480d4183828a013c0d68059081e060c9bc825d280a08040ea835b036a05443f887090e2e0c7a02cc04f028a120422c91eb093a01641af408388f20c243d6404f809e07b410183ff042a020a101c1ed043e081c1018145044e05b423f91ea842b0bcc10a41ed83be081c027822107fe06b423d8799039a3a249dd93a9275a47dc10a8201066211fc11581ed002e113c1b482ab070508860d6804f040e3a241008341044e1ec411093ad23ee08ac16d81ec86830bcc0a2821582da4eea027c04f0682087c0da81df028a11647449405275a080410a8e7f0bf608aa1a0c1df040e013c0da8341028b051411043418c564eb411581ad1c1220343f785cb0be207b4720820086770d142544337a3be0e72199c7c1065d0bc63b884750c960efc42a885b10ae1fcc45588f10bbe15840b342e58e6e0b941788f48865b1cb48384325831a24541db8d9d1ffd0c863168307a1be4e3214ac295060e433414f90ea860f0a641489136852b44748a7829521a5098e15d82630c1d04de09b8998860b2bb41128a9485eb02cc19d80af185d04de51b8045138d02ce05880b3026d06fe1d181be851f451414791530e664542147d145051e1c9c8a7428f8e424512141c2831dfa3f6c1408fd285070a3c77a82831de50a3e14d828e85e313c47a842e7a1c21f4c1be8f2c85cb13f427942e3a2a20a0c87f42d98d32086415242d3a29a067c83642cda20a44442e9904c85930db45d88ba4858f10bc6ef42b787120ada162c3db20810ade3888f1f03324102159c6570bd20aa63059392854b1c243868d5883ff18c46ad8657081e1dfc2e6842903fe490a144c63300260a2207cc41111fe0e4c343877d01f220520ffc7950a12254a0f5c43903d613d4277916883d745dc27d915682a716549e18152836711ec237418186d20fc4731413783d604dc4d48be4826f060409b8c08830306042a88b42830307ac9e08a93181a058c608865508f6085c0ff880f0ff207ac2ca8c0703662fea09bc7b1182101561fd813700a905b60b6845925e601661ad8497027a016437884a304a901661ad813d03da125c15283310566105409e81d508fe080422682470ea6016420784190f0e030c11581b503be1a7c099884d109e20e445182c9055250143bc875b0886085480183750c524ae4027818103a10ace1ad813d03da075424b8331082a080420784190456030c0da81df02662ddc05a8e7f043d0a961ad847f0566125c2b1813d03aa0a9402c89d91e121acc26382b710f50a9637882a485670d6c75593571e122762152c25508b20f5a151c5890ea10a8676c8fae85134e4c0e8426d815e47a2133d2010cf5098e46780af188d0956286821f0de607b20f0cc67042e2b520a2c13d0f6206b2061c2010456030c113847f23b602a49ff812f0c7e356c8f586f1272e07541988b7703d9030e0ea91db01524ffc097822b04020da4051820707de09540f680a1018606d410f81ad02c2078432a88590f92051212ac44d05560ccc12382d3058d09461d4909c846b02c431585890cbd08c628a8596845b144c01d84ce802f005c76e4015802e0052115c0171629089e00b8af68443005c590421f802e2cba10dc0171b3d085600b8b348417005c65e4207802e2af2102c0171b65080600b8b0683eb005c5e641ed802e2b920f5c017181d079600b8c3e83bf005c55241d5802e2b4a0dac017151506b600b8b3c830f005c6e7417d802e2ca20bbc45103bd05ce55f8bf9045232a20b8c0c72441057e32587ad11e223cc3e387c90eb217520a1c6530f6d04fe31888fe827736146e583871b4104d69b884e1244a0dc40e04119823242e2085c0130362502409e41098a3e050c28e40d38a8e4d2a060c403018245e427c915c818313f4151408381ce020a050c01303621f0c00981b102e24ffc8ed85ef0276028406040838e2e166404140a18c7e137447f4083802e2bdc59782c51579004e00991af010619b48d480a101a6004c8ed93fd060a1f3c75b88db06ca1a4a069c083172e0f0c8fc808d0c6623fc19083988193196412a40a1810619b48d4808308222e5c050801309060c141b2893481430f0c8cb813f017600443694083810646bc009408382121ec408d401f914a4b42009c01f1352020c00f940700264fec6a2859f23b602a46a4879918ee19b49fe88650ae21bc40648d428027082c00f86330976007c319940701a611848cb8013231e118431981d324b64ff4050813481a7034c19a83610f62057a069c10b003e501c0418c9101a635f2085c01f280e020c58493fb1352476c3cc8b03155e4ff4432866d0152167c37881771601007e04191b1002e007c583408381062a7409e810b0c6612ec041410b802e020c59e825d0f622c82069c21d01a6))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c0dd81bd082e1a2c05683df151e2fc45f983e582663ea407791bf1fd90f7e23b837507af4df47d440ad8d160f4c108821308ee0c9457e837501590f4e34583d311ce0f1c19243d38d1608741818c31078f04cc82d91bf14b10f16548821d18010f0e108821315910c1e0a281bd0c5a0c1c0a2862d020606f401d89ed077f18b43b243b78cda0512154c2a90bd50bb622d82ec83bf18340ef4103828a18bc9c98103067e021c1db821d04220ef661b80d50422087438485590822308a1dbc10302be021a1dac21d04220e9e1ab8c008207051413e83a5020605143178393272646fc0439225036a0e9a1d9c7b117d90e9e7d680ef1fdd0e961c983a3867e2acc3d88172874308a465143998c724552081c14504fa0cfc8fb8102867f0514144c10b051109c61388ac9067e2bb2138c357068a3342104c1bb028a1964104848704e24b521c9c9a902890156280805480ef01dc02a438f8dc201521c6c4fb00a901f603e8054871315e402a438789f201521c1c4f700a901d603a805486fb13d402a437989e201521bbc4ef00a90dd6276805486e713ac02a436f89fa01521b6c65310150dae84d881885ef0bdc8b74225919e089212ac6f104a90d9e0ce90b485ab0abc16a422d8d5608b21b0c595028909d632582748573120c15c42458c9a09121a4c3fb07ea336a164c36d05922dd21a3c2a725250d0ea02808686834a7c2d088a6867746641b0432d9ab6021a0afc01702be09f402a43259542084c58e415f802e18bc3348017002615e426a84e90c5e0c24384847b0b9e184c3d88595035a2a6c57e8135163a04e4815815f22e61dbc3b887171616120c20884490f221e540aa92ab0d9200f49008556863f2c2c1098a9886132a9c1098b22860732841088c2e85fb1ddc2d142f7a0d2174c8c1411982324102172c593002d098e31782eb0dea15520d4c1d70c5e187432c9256831f0a94117821e83131ec456441219e9206a48a040a384c61a140c780a300e314740d3859300e1028e090922b00da1e5420c840f082a028c0c4844102a1063e3cb8419081e1054051818e84c7098c3c286fc8147028ca048c7b0319098e1728419081e10543c5818f01465024131418f82a2063c316836685cb26a4172847f27520b9423f935b04c60bdc2ca815085ef4a74284890684c70a9c13142f381aa035c62b42e58dca026409f835e85c71a6410882ab8e121bb2131c121031a31ec181814c84bb1c2456a407b80f60152125d375002a19b42a4850c848715ec02a422b8ada0152037c6db00de195c8f8410d821a17d2113c3db12263c1a112c2631a6d08866778c5b084233ca0b6d27302da2acc1078a9a843f1c243868af8842b0b8c86a41298392064400a4125824a04a40ffc1c103fd0676836819d1ea9081634c8163095d0306060852100a907d6318814483e3483c9a1853f1d0907560ea873f0659075682a872520a506d626a805480ff01fc02a41a78a3e0b9402a418780da4bc20c1c74d00a9051609e8016826712dc02a40838bba17f42ed4017802e399c0a2801718f6020a05ec9ef019d02462cf809080ab04cc02a80bd1b6905f631583b4817b04cc02a8205035a015409980bd193e26a410240bd80aa04cc0f881a7163208440fb82050b2a205c3ff919f03a9015602a83b7135201540c381f1034e07d4111817c80ab02f44d480bd030e07c410a805508b218c4a02815127564e4c1924055842a061c5d3818703e2069c02a81e3280a2f2202ac0bd00aa060c4d482151911060e05e86311bfa02f402a87ff233e061c5d38d851d6624cc0da8d8280ab060c401889f0ffe467c05e818703e2069c37e89a9280a1d4c02a8b61195e19cc6564055817a01544d48eb3043e4eb46ce421f817a26a40c3821e83074eb40c180bd03e2069c401884b030e088400a89550739088656580bc843f2d845e7909b1505086e0588618830f4fa49dd8187043347dc1af42158b2a02f20f8c0bd0cda46a40c341d582660edc84d8c9e830f2e5c05e413b897a109c0f84133817a18c43d8939300ab04cc0d393c31b9a04ec5e781d50266069c6e58187153a16546598d850c9e01542028db518f6060a099c1d502762f3c6e681870b2a3614099844f042a372c37182c1100a200c3a9883910961bf49ee92f91b6a34c4378834719f108560d6818683ab0edc09d8bcf03aa36d405181a704462caa0eac22f165504ee10a813b1b6a373465983b700262cac0d3846d06b207546fa80af23ee34c209dcdcd030e08541db8cb30026069c56e94050b2a04ea10ac1870cda2bbc25d41d583aa3722103c56b15b1080e17b891d156d08060598c43015e34ca0ffc2b7002907b65548acf158a015456441eb87ee35aa0f2cb1d05822bf20efc6130cd1075610e846d03aa005408581a7084a1fbc3d8886d027a18c46fe8d8507f233e20eac13d06b2122c31885950f62361422383fb071e4e4c04341b582b205840ff8182834f079431881a709762fba0d3c1e50c624e4c61e81ad03ee069c1db8c410f621c24616831b15ba060a0d6c761063a23644f886830cd9069e5a581e50c624e4c61e8595183630ec0d380551859069e0f2859502a22d2c3189393275a26a419241838436060c4d483b68307060c61291d11b2a086c28686f1161a069c8fb93971b3626a46a5862b0162162419d8c94834f) (ReplayFast.packedGroup 6 0x106020854724e10a8e78c8f2106ea3c6a139c3a107bd098e15a82af018909861c8815484a30d641384245935204f2116c35706a20d64663420b8e1233ca104c20921460ddc854420986fa0e3484f411b86b2042c0fd89a9023507ee1ac83b503ef0d5c62d41e9836a3d220f2c8d9028907762c9813d05c906f632b8e8481cb039c07280650b1506ee02b83b90ee506ae1d482511e460684822417184fe44520afc74107c209ca099c07b1e0d016602c8ca30f6232fa02ccc610416057c02c8b6527760d6c0998c7f192e32fc38583612782322c0fd8cba80b3057c6308ab906ae082c0b88bf3281231ec65f93971976325c63f81650c9a1dc4130870b00b105c655c8c6100f2057c1ab822306c247dc6458cb5089e0a8a0afcc6118e215445b28ab906ae082c1b0850d19161bc40af8bf3272a4dd463d812f01522ddc64b415f8446048e05781aa817b120c05e40b5802e048c58e80b50c1218443b0831d0b86151433641358b2648e205acb1b0aea048c58e8135002e18243088761278646849f0831d0b860ce454d844515b61bc425a812f016a4e2a09ac62b27862a6a091c0170cae07442d481231502004c54d86290b3e19645598b2308f61e640e786410e1204d40af8b1b0a461fcc459824511de227c58587ad08221dbc1b087910d1e2bf209ac0170cae07442d481231502004c54d81350fde078c1b08afc826b048c54080170cae074459187090cb22acc18d8b0b0822004c54d847b0c8223bc3d6876f06c21e443a981e482472c7400b865915662c8c23d865703a20d8457e8123153618a42374123963a005c32b81d116460d8457e80e916161c2432c8ab302c606549fe94150d5e119430a823324ca4ffc83681230dd604d415c8716826b1d241f1413388aa4dba08fc369072d02b662c8ac519be2ffc108811e805b1064001c145037602b400192d504122b7a001c0ad000605140dd8411005a00ec09984cf0d0219f427182a90f0607da099c003028a06ec0de81e9244a0d0c0998118805b05140de8321000600b40a281bb037a04d40b888890f0e302c0434171a78232ea09ac003015a05c40c28417067e173c09a40ad82e200b4001833f028a06ec0de8073011e02b404381dd04fa19b4288850b064204643c390b7045a098c5f98ab9196a112c1ac82a284c716ac8054253a5ea0ca2116c659019248ec1b180e083bb105c0ee8ab317da316c6438357089e0a8c13e8ca083bb1964064923b06c609c4152909483af07640eb890882e305140b885150cd905c6001814503761e240b886690e0221740fb41718cae23b40fb402d828a06f40ee802d0f162364116402d828a19b4001802d02e20774912803b028a06ec05b8adf0b2e4b8c04382f10a8e14fc08c8611057e0c1c163836305d6098c7cb825309410b1e01d82af065e10bc24182c705de171c250430788224bd215fc3650a360afc9298cc70f623332178c02d09fe05120eec1dd02e2000c0dd885d0f1207de08c808683bb05c40168003244a06160c290b082e306ec0a2802d02e24e4a0c2d0a706ea42820b8c60b0e024e0c5f041338f0e2362016c17100060cfc0a2802d03ba06143368593026506160398145067e000c0b88087005a193c2368359030907760398145067e000c0b8802d010e193c0ee827d0cda15c4225846d06b20a8c1e087b10d4107760398145067e000c0b8802d010e193c0fb827d0cda15c4110835710f2047c6de402d810e0fac0ee82f11646104420b8b0b005a2bf2178c2f10f622b52178c44b08da0fac1aa849310d6467c30b841104931ec458b41dd95361ec4553418581aa253c1e04171828a06ec0564133985e108461b411f816203542bb81150fce1fa48cf87ef0207121439740ad8cae19b4334850b199d000e0a293c1067e0e4c00180ad02060ecc0b94103810e08741de40ad867e0e4c0018a8f15361ec4184409b878a2f8a001c0ad011a040c1c9833f028a06f41fd81330006026c0b88320813702a40ee83250452084404d8417190d026e29182110c5607340c287ff07921e640b9400387260e8c19f81030266397c04d80cb01520e4c1fd8145037606f41f582130786104420b831f15fa077423982bb0c9e05a400193e10649000e22783690c56073409c81850b3e38c43ff880310a6218c430811f10960eec29283850492000a099c0ad011a05140998171a62219b2099c33f072605140de813306420c92099c4170266084419f830904260e4c08183fb0c5607340a283eb15fa104418f836902e207769e0808682e31e642cf816905e104ce1d2833f0726040c1fd81bd045202c420b8c8702723dca056c10307260cfc0de80ad00c6025401d803502e20fec183832502660f5a0b8c0ad00c602540a281710c5a17142d0922482e30cfc1c981bb020602b41ef8063012a00d401d817107a60f945f8417187a62a3a056c10307260cfc0a281bb037a0edc0b883070d1602b40ee83f707be0e6447383c7151d0e661cc821d078e0c0a1cccbf102660dec1548399010d0fde1fd832502660fdc0588fa887ef409c09c83f70426105c57e43f78272105c55741dd87ee07741fd8133064b0e841928ab8874308441d043fb91ce08a418141dda05207747d543f7a2ba0f7c0998a9f07eb0c0c10e8bf087bf30c45f9821d15410aa632b82a8815b040c183833f02e2)) (q (ReplayFast.packedGroup 6 0x429c1bb90a081ef06d483040439f2e010c06040e586d22e2205dc2651e1902961c0909903424102050c2170d3102660a2828901324ffca1891db0cda46a44178152813304f49ba939501424e5c2f980bb01320e6c07293c30e2603da031c119147603ec031409f814a027c8f6408388f6193c3d688f111e61f1c3e485d50106180c0fc413f821609ca098c0e901b30fec1fa4017a80a04c41b093ad15f603a431580d9002a005c4d493c115622c5c0d981d081b304c41b093ad15f62c4400b80e913524f049d48ab1162e074423f80d9043e09d2098d40506c204c4141805908e6005c074862b160611649e081d108de05a400a93c508fe050c5794131802e26a41b083ad002e03a409893bb083218c46ad93a927822e5c23f81d10e2e087c0af835f027e0b7c3728203042a0fbc55781db15d1080e5548ac303b705a40a1413184f2076c2d481510262005400b80e90c561bf43a98285272e032c7b981db040e080c1078336850b087c8194279802e18c46ad86fd0dd61abc38293970e2d03a60748361160103a61418ab7002e09e4a02845916622cb41428b0f278207440748015278a11fc2068af0850b4eb413cc27916350a0e4d4801684f31ec4598426d86ca44b206cc0d915d509961ed8f3c84a706d48b7424b836a4492122ca9d0289090e36b8ac8844f0d54138418b818e48340c5420d8c5e47f20fbd10506ee3cba0f5cf3d227e0ddc8a041bb8d8a06ea0e5c7ab04f501960329124837f0c941ef40ff87e616ec007c67d01fe003c8ff41af8e1232a20a4c027068104b695293a725b24dc4876411ba4ba009208ad17f22e20df47a941139ea604468af838d22fd04367a9915f06ee45c2082c38722bd03fe33f84c50a5503ce0da856881bf06d404140dd8a7e16ea062c0af0fed013e0da804e80cb3cdc1bb9120809f1cc4854400b802a0d840058331028a47dc0328b85009e26a41258b5b175e29f45a3847b015e08446fa406580ca10b400a814523ee01945b6800b066226a41258a7702922d5c5c0826d168101960a28361002a18ec8fb81e70016013c37e845913520bec1db8593012e0f54207878b0f0e4f040c6846904f20e3c87182f7048e2e3a027c015001600fe8fb83648017051400a836123ee100412b80c5007e19b400a80650dfa1e2c3c3850d018a10041b091f704ae164c2a28097002a26a49bc800b23d64f0423f818d0e2e06bc07382830db6013c03184ae818b01941f5836116e210b4a0286fd26f226a41258b7b0ea62dcc5a083690292398a032c06501320054200836123ee095c01fc03f002a10041b091f704ae0d5486487b11726091c5d74065885a00548fb8b6d06c22dc422c93791352092c24d8b7316ae2e040a4847f05b62dba01fcb75170e2e9401ec34b048e432201bc07b03d1003601f8037076e05142c98015045a094401e822f0446085c1d3800d03ed00f60a28251045a0abc198803d00ca1964106406586620edc2b8803d00ca02a40fb82b501ee01cc08a87e7233e0daa032c03d006e031420d8064818b00fc1db814504a208b4157833108b61f7442182ad0d1a465c0df403d806e00f402ec361083500f601f83b7028a094411680370b26005419880c5020a03fc06f80dd01e6017401e9270820b03140a28251045a0abc01b8331001a0c0492b8e4f116e426401b83b7007e05142c982c5002903fe1db803f037e0512062c03700cb07ac84c403d807a0642031cffb1f76174c7f7403780c603fc01f810d011e023401680c502160914198822d04a20ad413282af06523a2c12986d1085e480417491d504b604b42d2803700ca0afc1428fd8818b031407fc245028a042c0df803e818b0514116803f00c6043401687950dca04fa031c10b048a072c2eb825f013e47dc0624037806e00540858245023500de07f81130662065403181eb020a08b401b88b71f8d04160318111022615c4198810d020a089c094406380c6065408985710662485c07f811300ba3f0a031c11102263c5a01fc2c9007e018c00a807b058e090c7a642c980c6165a106c4871d2608320f5c2c903d60d4c1a441eb859207ac67283f119b907ae5d881ea858f00fc04b41f786b207da15fcfe901f6425a086c331021a17d407d81131df1099601f8cf50f3e099415f86e50006147a15fc2650dca38ca132ccf5045a082609f8144821b0cc4039810c839733d40e58331045a09440fdc2af1dae1c0c3ee41cb848a33d4085811a837f164c08dc35700c901a6378821a80cb07ec1ac8220807f01a4032803f048a46fc19887e080d300fc03283310209019e11682eb067a0942032c59719ea018e8fb822c807f042c12280630bae018c122825f00c6091408d926d00d200fc67a810b076e01040fd9363041100fe122810b076e1524031928f24da004407382af00ca019c19882650396243c21b91c11dae4d3c01f81be823700d456f406399ea042c122811b006a02540638063056a090c7f84063806a025403180610662151c12882b506524d8c15ccfed1fde0dd47fa411b823633d412282b586b203540fb42a9836a021a08dccf50216046c0888331045a09447f882a91fda0e341bb8ff5056a3fba08dc11b1de10ad63cf936306510aa61578547087e031c2178e8a823733d408d42a5805a4f92151cfb11f520dd47d64013802606c2104c2090545) (ReplayFast.packedGroup 6 0x4494041838a80c70ad40708019056a081c133833f06724894043811902e61ec405a91bf00c5038600c803e800707d41c98019067e0ce40ca82670e2e000c08d81730f62039c38b801906c609c40a580b480070ce400c8003076e0d8c043817d06f60382059c0b31f3105f63ca885d0231035e0c292ab0f2d015e171821e80330edc00c93bb06620ce40e48013005a01cc2b8833715ba0bbc22c83930c8239ec457849d08ce11fc38b80e707aa1d048fb823103f20b8c4d6839308b2127423f82e307aa47dc073871705de1bc40fe8215280a01640f9805704f603bc06b80a70b3e1e64706817c83e71c5c0f982991fa907f61798be318be02c47b441f98e2e19d470382f30d323f2a0f9c7171f920b8c7fe41f18572061407782a280330ce40e893bb00260e4c56e93a908fe087c00c8219002d047e0e88aa9158e2b54562825d023d072620c93bb0392071c051835e80332a9c54c8a8f003215620f3c1ff005a070a0e5c2750526099a0ddc36102a1053676c814c8367301467e80b115a906660b68380800f001c15a405581820dcc0d34007876e00fc04b80550a8a1c7c00340558e5a1c7c0cc8006807b081c3d5831f067e0c2439687250e56015456a836123ee079c5848365007a2b9a02ac1b31952035448886531c5e1f9c3f58d99233e22043de81fd010e174c02a41b3835611b470341ab840e319c1b091f703ce32441b2803d18e9068e7aa87251ea106661018e5900c9063e35a8285263e12e4363855525f50586378810281af035c63e4149839200ec4f9413783e62c2c56483ef15f904ce1a0801282370c24009800a82272a9c3b88a988223063c005410d81ce3f040e59094820b46a40b640ff85ca4aa419240db8d4e1ba417288da81a70c5494640c386260c6a03bc7170356081410f80a10265008629385290d2a1374010407584f2052202bc5ad03a101361b2892306c50126554820f15210116553820f157d00a610b822317e9003e0d88c50800f001c08a8007021a003c35582bf06ba099a007c00722e2182413c800e804b30843d88c18801f06d41964007801e001c25a8112801f08344764007801e45fc0148025000d00a600791670d9a4cd482f88ed0b9e01149529103000e081c76a802907b2462437486ad0abe436c3a38281037500a613c82fd0a4e0b3c0148694800f011476a80070b2e04148ad4007933a09e402b80c3000e00148ff86910cfa13242dc8136808b003c7a28f5b0d561b340128049099900963558ed511da208c00284cf037a14fc0fc400f9ea60444007807b00ea01dc1b7917b008a09e476a92a5221a0134012805781fe1efa026c2790b9e0dbc8bd807f1daa081c29f861d07b2178c8c4906b037606643a390312556461a022c4e5221a1afc9b8899d00964b6483585471fee46147d982ff013a036a012c1a32061003e1b786df22f6003c27283e909ca44349b893a7133a012c83591890a8e3fdc02b811b1f65003e1b7917b1daa09e40f890e50536009413a85a10c3a14fc00784cd000e00143484025932a4a9488680d31f6609e42e78ed5040e14fc30e83d90bc6462483583b900ae20a441587f507ce013401290311fee01140d983aa82231b7c088415da0561574830415b96a20a7c61340db81b6056c0ae85e681b708ec29784db10561f8c135816101b506960d2903285f308bc1c1838506fa3fd417c9180870b3bec17c8f54870745cc17c8fee87033c7c858838d21410de6032836b8e5a0c168b9836b22c10a7e0b2816117e908be8968f3706fa4492049c2a70125064e0c991408407080c89641d9860a088c1178c128137026c0ec829e86ef42c478f837d214d0dce1b981f913390dce91484c90d16132c33e8049034d05b60b68e6886d70ddc7aa435f876e0d7c01f859686bf4fa41db82190b2d0d7610384c886131c240b9429f8786316a0c9c29f229105ce0b98192853f0dd489f420d841a0eda0b9c173043a084461b421b84f2081c133420d858e081c2cb41d98452495205fc51b268e02fc106401980322a3a0a1c20703b2470a081c21b110a22348cf8809020503660a1857701b1064e1848abe824b10cc0c984cb024a0d72148c29122b245541bc915c85230a448b6837522f10a461b9838322dd0516148829f21c5027e04f8144841b08340a24135826a05121aec3bf02890d4e9778144837b06f40a2434b8b1e0512037c06f0289028e051814480e301c40a241a9835205121a4d3db0289077e0ef814485670acc0a240c3818605121a0c8dd028904de09b8144835b06b40a24339a7820512064c0c902890cde6858144865f25a40a24325a5f20512190c35d02890c7e25d814484fb09f40a2431b91c60512183d39502890c0637e814485f71bd40a242f793e20512178c55b02890bbe286814485d34a6c0a242e5a7ba051216dd37302890b269ba8144858f4e4c0a242c598ba051215fd38d02890ad65cb8144855b4ec40a24289a5aa0512142c8f702890a0e93a814484f3195c0a242758c5a0512139c6590289099e334814484cb19940a242218c660512103c62f0289080e890838d1e6d07e694e814483b7051431786c904cd06ce33e84ce834742cc0d18f528143028410f41a18e4a0d9a0c4c2211591060e03d818882bf14740c140bb814a02ea0a9d1970289050e2ba80e8827b14640a240fb9e3e))) (q (q (ReplayFast.packedGroup 6 0x18419180658dca02aa030c133082e0714130848d1bd221c46f5405f855e081c2aa82ed0c360c5c1c884c70761014e01181dd0012146c01a8001034e1b9437d4035840e008c0ee828301ce002428d8f9724ae033c25f80190436023474d91a30b4e481c2aa81430972010c00683550169008e00480010046135c01a815f26c60d7c1bc403d844e010a011c009004600d67cb81cb2685008e0048001004600f401a815f244e0d7c194403d800200249b1815f006b00e4016803113e5008e00c8363044e010c03240098032000400480230436021c009803d09620ab401a9363036a00648b98309214d00d60118009007a12c4156806126121b3c018801903ba023c029803506ca1bec2d2854f0ee900d60118009007a12c415680612612014c04781dd0d9e29b42418031008600d415786fb05621694195854f0ddd00f601180090032081c0708043044e00d4157803d03ba144c141805303b60ca2029c09f234500f69b18329064e121c8df402380460eda01ac019045a19c2011c019040e008c16380868047000400480350046077401380531eb200240ee8001004600d40299363060a006401e4053836a014c86b8297050244ec956910080a7437414b828103d64ab40fb403583ba4d8c0118305004e00640ca82070bde0c7c08d80fa8047077435586e90d9e21fc2a2878b0649002600080090046069c2a3815e8047002400c8001040e00d410d802d0062004c001805f054a077428b81d70506152c74d8fd10046010c1b1836505c21694093826308860c2c18c867511521074184873302e20a3a011c3310d4a1cec14a400984fa00040618031005a086c00c852d01920e3c0638061012a0024011803b0546064c148902f21c605142b8837f047201cc1b18365015a235418982bb02f20ae404e80b90fae1f7c0298821049e179434d905d0d2a09bc30340c78002030c018802d0292031c0c940c98002030c018802d029207c40c98291237e05142b88073015a031e0638299051a43041ba90be818f438c13f910a818700640d381dd02be1514061836508c61b02061c15f003208bc17580b380ce19c2056c01901860d8a03bc16d0481008610386950df60932008c2070a4e46341e78964800309f4952807d015a18f4008801900420a7410d84e10096137c9b8800b000a0bc433e825b0d8e09640008076804302b403e82070042001492f878d058e4e9a055c69502f20962010c207058e1382008c0ad00fa008405592a50c7a0a7410380b306ca0b7c16e8557112e149c35b84e1274e137c9b88011000a1e4c33e825b0bda4d3c0e39323033102ae056863d00fa008410380b3058e18f495284e100964b6426f8175000a245c33e836504b6206c34680ab082e0662059c363044e080a056c07d254a086c912846880fb086c476402190d2141c952846900420bec35c80471f2e15bc12c4021804201f405686b90d8e0c82056c507254a11a203ec507254a12e41c482e68043141c95280210a8a01f2010c66b004219fca4a4021a592001400892d904f24a9428384cf00423a144fa8dee80fb0a1c03e912c81070594786407d9e6e0dbc8934043808601ce0168073003201f40eb808d011e000c041908f225a02b400980b3055a05bc04d88b105320f74864811d0f2608fc1cf931e816702b40098073211e01f4016808f003202cc458809b01921c5c898821f00320aac114820a816702b4847807d011e023400c81950e821b54064811b226102b6041802d0062006413b80ad2362042c09b40ad805a00c413b87db00e6423c03e808d0032026c45886d5061244c2041c02d223101f603e821b244a0064125808680fb165c8934073803201cc043821b008608c4893407380e6173c42e824a80e714541db40438ae20eda018c1b70005007e19c81ad003d00ae00f8003038e00ac3c583b70a1e0bda015c0190006071c2088087003e05cc184803111e61f2432681c1028e105c015807300861ea40ee84d3020e04c2039c003003e00ac00c81c70822021c0b98309006223cc3e4864d00e6134c3cf807c805700642b8802b01b101f6173856703ba148c098403182ce1ec40184073803e006418481730006071c20881c100e204f4234878d10e64adc97a82bf018e0404031c7b10169007e00181c7082e07041b8801f00c601cc0d3815f00e207743fe84d10d620c92039c019010e06fc2cf84d30c9605cc1848799076e15c40ee81310a46189c2b388910fe607340e783b280c7006404380030382071c3c4933b0dca26dc8f8834d059a0a0432d401f882e0dc400c81bf010e04bc20883eb003e1e2499d88bf069a196c1408a2d0599007e1c7859f003241a47a8807d00c601cc1aa801f04d901ce58581691565018e2a08a8e803f084c3148ab1155e0da41728753003e16c2018cb0b192608446114003800600c41398b2680630edc0318073011e077428a802d0062006419f830902e6026c09881e70f621e5c3ca81f506c2474c9a7826702aa02d4906925706ae02b410486d10db2020c10a40ad80320d94059408381060a648c040839faa03bc7c84031a16242640f3833f00321e5c9a79079053206240fa8361015a0fb4041836501f200c2041c48f211d018e1db808300c60ce4912802d03860dec06b4083856a018c19c922506be0064043833f036a0c240b9876f23ee) (ReplayFast.packedGroup 6 0x54c9e194150f160422017c27302da4ffc016c36127861c4a013c27302da4ffc1b091db27862462011c00504f2021c01181b52281008e1398005002a09e4043819f0046024c07b402384f2021c0da8120802b09cc00a802302da46a41db4023802a0edc0ee80210046025c07d4023876e09e4139801503ba0084013854500461e141924023802a0edc2a2827904e6077401080270d56021c08c82a7008d00860028279075e23b43ca401f81d2042c00f8c2f19de0d5c1c98ca11b7a11ec84d8df5101a0bd43f783610a9a03ac6ba401f872604c2008c3250de20d242319415060208043cb8ae101d22c740288aa107d604ea005c50f2451001e76c87e4800b0edc005833f0046002c1c98007000a0ddc20b815f1f2e104400c809b003e11a40dc85bd00d61a2433e800109920b14092400b8046002c0028007002200840168377063605b2016c005000e008c0af85970a8a0bba010c005000e008c0af80210592151c15a4021800a001c011815f0b2e00bc01c8279004d004600280070046057c00580110042165c0af802f04be057c016802f84e600e2016c15f0a7e00bc92b802d037a009a016c15f0a8e088445e402185924e5c2a392be80230014003802302be004411785970a8a1ce408a4011800a001c0118011082a002c23f840f005e0c3424b81df088600842cb4011800a001c011815f008200bc00585970a8a00b40188011062e0d9416886c08023057c2a2833d002100c60178431085e4b1c1ca8010805b001c00280230b2e057c0208f97007e00460af8545045e019c02182c300222b02010c12b03521d2c0bf878c8017002c2cb8207063e039a005c005000e0084011815f0b2e151c0188207005a001400383770e2e0be4025840f05920114005404b867605b2018c023005a001400382f106ee044438b8f5522e60df48c0402180460084002800702be00b400a8a7b0a8a151c38b8899022a3ed401880ed1ff100b60028007003200b2010c1f5004200140038195012e103c15a815f05e2151c1648045832a099c13c871706ee015c0c6819c8043065404b802080871514465402d86c600f41174021800a001c1bb819503b2091408282b4800b00b419c8007012e0014010804500860172022c363040600f6128803c8087012c0964021805a0ce4010800707d6105420780970076137c96c85970d12011403d81a2800b0ce401084df0b2e138433e8545000a011a016c3390042012c0038019002600b49b884df0b2e1384344867d000a000414480430a8a011e18e84ce8087026c1c0403d844e090a010c339000e0fac01e80430822105c06084df0042138402586890cfa081c0028001099e0a0c1c4811f1d7e178418e404380160ce4003803d01824e9c9b8878d25560e2443e403d8672489201bc249161500862cb8054800f1e2c00386cd1ec60c92003c789000e224c3c582b30012008419f8019076e04642cb820700020c7c04d40218f12001c00c833f0566224c01684110f1606e41db81e50b2e081c000831f013610cc3e580fa800f1e2c04b803d000e01d400488ed006e002a003d363007a025c005807b000e025c3c48893076e165c0009363007a002c03d8f59081e0d2c010807d00f60c143d581e119d6319c1b58e2e8043165c10388690a8a1f2c0668020807b1e2c04b8893007a010c19280db0102000412e8ad503063d52021c89300860fac20a840f056a0116000834b023d010e3c583250436036a01ec015000229da01dc019001500e60e9854705b6172422e80dd0a8500d600587090067011410b822317f100c67aa871d1ea100be7698ec506fa37ba006c597001a151c013801305f600bc01d80c301360dda017c00d104a133c3cb878d0822171a013c087001a0ad42a293fd02da013a006c15f0046064c0068031012d008e0168096801b00340438253004e008c019803521ba00bc0c2403587d6057c01c856480670034154402f892200ba013c03302bd008e8138375205500360af8019012d00261808086800309f4004800100460034013807f0015009e9b18007800e3d52011c00900160e3c006807f1ea100460af8365016608ba000c27d040e0b1c004800b00fe00440068001040e009c9b18f59069600847b186cf1eaa1cb439587ab1e6e3d342a48eed0046196c0c682a7081e32c443f402383a2003c8fb8666804307a41964011801a00240008207034e057c0ee85450436002c196807f03d1003600483b703ba025a004c0010012008c0ee800d0a2e0044373400d8046077400480010d72011c7cb851b006a0ac400680210086069c0168031011a075c4818745007a014c02d86d10652063c309832e80a7146c7cb845b007a46cc0fd831906161b7201ec01906c600f2021c0090d72146c011800d03ba1b94010400d801a008c0ee800100121ae43638019044e010c0d380470e2e0192006c0090a360b5c35c86c7006a3e5c103802303ba006400080bd001a3a2c3548e9300a6017a006c0091f2e146c05e86b90d8e081c01181dd0032000403081a7001a010a030c43b00123e5c28d80bd008e081c01181dd00320004289805300be4c9c20b828a80bf0ba404385331475014e103800d801a0d5405a8264806b008c25f80090a363e5c02386b9040e0774141800124ae039c06782af006a069c34b8053017e038c8de805f010a)) (q (ReplayFast.packedGroup 6 0xd5c33b401d803a09cc6338003004609e4660803b00324e5c63a801f082a103c648818d0b8e3274123825702ca40ea011c27301ce1c5c34c88bb1f95007e2a98002803b42e4006c76f001a09cc0098bf9000600ec6338079003a11542298c750246324200ec003275609cc13c8cc1000600640c68c9d076e000c01d801901060464285809680270264001400d8006160413c803b01aa003400785bf10221fb400d80991809003606a858104f200340098d3d06860c443148dda8027003406a8581000600ec32085bf02c620443f6801b199a0d4406240118c820cc490e87f6801b03542c08003007609cc3208455001616fc40887ed0f92006c006801106b6039c38b884719b1004613c8003007616fc40887c902c603543b78581003209cc9da818d0026004467e401382c61604383872d03aa413c409932b1475004611581dd20c5003606a81030162022c88f400b84f2182419691f70de2040c6eb4003801609cc00682790026182401180030f6205cc5fc8011197210940a0880518ea222c0348a40802309cc00680030f6206aa001c0110046002c139800d06c209e4009808717da321c00e80f5003e09f40108005036a06b4001805902b204e40ae8f48803f008c008801d01de09cc0068ca90f32002c1b08c8704f2004c5f6883f01a2021c32086090c220c0c00f813f0a9a468418e8365085e50d4087401f839a167c07e401d801a09e4005801304e62fb41b08c87089e073465487990046021c00e8ca10c56148c0a0815718d61ffc2a683c900b10076139800d19521c2413c800b00262fb40118581010e007c314801d00b21f240b588f302ce324a00fc023001a09e4005801304e62fb48fb8c6b015e32a438480870c2223243ff88eb02ce324c11e800118b500760068279010e09cc32086110bf218a42b38059036a1d8431a401180460034139801f035e008c00f872b0e5a00740058273001a09e400980870c821ec45fc8535089632e48fb8c75015e1b0c08b85f90c521f9c3f48059111e1fbc00880f280470034139859d0169007e00e800b04e600341b082790026190400f87b106b22fe464882350b0232e48fb91c718e9007e1b0800d04f2002c00982730c8216045f68c87089e14f465091f718d60d448e3401d801609cc006836104f2004c043864102e60c241db87990f6215c405a8bed190e073400e83030c56148c88f80911122026c09f883505961534635401d86c2321c13e91f7045606b4635889100b202bc187400d84f2002c009808704e618440068173003e02d455383611612008c573834f028200740748037047a000456a4023803e00340058361161209e40098aa704e605cc043854d05ca2cdc3a982c0803f09cc13c800b002600340b9864101aa16040118c37003e34a41a880af08a2340a00fc2790016004c0068023003e30da011c0d504e609e40058013001a05cc2368237101a467c3f7886b0046009429a91f706c2153439a8d8a804b09cc13c800b002605cc012402388da09cc13c800b002600340b98359046e467c4358df5044a008c012c361004a0fe46024023846e467c435880d0fde0d64236801506c2345c3ec81e31a3a05ac69d401f84e605cc30491f7148205846de401586a247ba006c00d00c500460ee87d0801b003406a847b0e5e20443e48011001610843d8827d003d004613c80870e1208aa001c003038d003623d82790016004c04382730c220c2403180d5043a08442ac8c23047a026c10e82790016004c13980d5061219040008303056a2d4c394802a8017002c0068011000a182430883b70a06170c3b0800c802300448e9800c80230034005801504f2182430886cd105a23b428291f10b8601b43c580ba801b0d84005801504f200340a8801104e600340b68023001601bc00a8279010e0a9c0c682bd00da48ac0c3937123e21b941db827d0f2a142c0c583cb263e013403b80f103d9003600a8609004e05ec0f7800d03220adc0168004801b002c13c800c804f002c037801504f209cc38c9269228e4bc427080e327fa50c48ed83b714d2142c1948367040a00f416c903c8047002c13c802300621c648f891f3004e1382018c00b002a09e4304817b03de0044005827926e200b613e80308047002c00a827902a2008c036922b26e247c4013c6e50f19008e13c8011856e0036912850b076d002e00a8279010e09cc011800b004e0edc08c8361001a505419282e502a20adc0cd80b7000a1e2444481dd00b2004406581631eed00361b0802304f2021c0058119004e00543c3819b02a209e4011808700160edc08c8785002a1e1c0cd8273004e00340168070804f0edc0058023002a009c0528f1f06c200540058023004e066c9e182a0804f00143088609004609e4043800b02321e1c2e1851109861e2485881dd002a153418e80890341002e13c82730c121844013800b076e00e4260876113fd00e6139801504f200bc1b08346805f09e4139861106a60644288809280170edc013827904e60a9c91e8023005e0af40c6801503ba002c01c819102be0f441e6878b21720b9407f836506520cd4086403984f209cc003400b83ba002c433878d07a21e5a018c27904e6053a017c27904e60a9c04980fb0f960dda011c27302da008c013c361278608ca011c02f00460edc0ee827302da0054a1880270176) (q (ReplayFast.packedGroup 5 0xec1398009006600340028223042e002c9d58bb3093a2fac5f483eb01c900360048003003209cc01a8007802600160018009076e000401d801904e618543048007001a028401a847f272e0b2422b935b176600140ee8827105e0b5475b8332801b002c13c8003007609cc003847100320634000906c800f000c00483b7000209e401d801904e6103c63d88a1006a0b4c1a381a5005e1fc48124001801e00348eb8717001209e4001803b003209cc00893ab081e4de44508315009209a40008347000e04a2008c00304e609e401d800d001600640c68471002209f401080f6802309e497a80030e2e4e5c007800d23aa002c00b82550112044c8c4400f80061c5c23f91d70c2a0c1c22b8c7b1766127c9b592ae801b000c04c87170006006413c8273001a003c00892f527562284207937908620d1c0694011800609e401d8273001200cc111821700160064008818d17d6059425240118006006413c82732756228420783470f71003613c8003007600240cb82730066088c10b800b003200340c692f5094a2faa007c00304f2003c9d692f4801f0024001803b044609cc0198217001640d43b893ad17d5002e0048279000600ec13981d1036200a2004c00308b24eac0048003003209e400781b106c20d0c0a8803b084609cc0c6815b1ffd002613c800f06c20d0c0048753000600ec139800b197632340c08c988017003c13c81b1000600ec1b083430846182419686f100121d4c0e8800b08f61cbc081880d0fde21240bb80111b0e0e746d1401184f200243ad91f700023322007c279000600641398015001a003c001803b04e611c4820400f800600ec00c800f00f6025c78f400f876e000c01d80190c12184400780990022006c0cd80a51e3e14442e292eb0299006e001803b0032028c01740118006003c13c801904e6004400ad3ad031900460018099007600640dd819a801f0edc13c8003003209cc2078415031a003c008850b02321e1c180401184e6000c00c8279031a00ec15b809902a1003ea028002801709cc0058abf04f2000c01d81d102c60064006818d208100369d680028017000c01d86410c261604006801d01aa004400585bf02c60054408880f06da1fb43e380a90036037c2ec82c91a0204d40d9400b84f2002c0074015868a0d5c0018011272e3362008c01f003a09e4001803b003209cc011818d002200540b1903c802b007413c8d3d002a003a008c01d000609e404c801118a234f400acdab08e60052011c00304f2184463d80230022314469e8d05047a05040008dd68023160400e80d5000600ec2df816310221fb400d80111809008e9bc8002803f) (ReplayFast.packedGroup 1 0xcdc003800d0012000c01d80050446085c00082730016039c0538ff88017000c23f84590006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31895 : (runProg 6 (evenMask 217) (s31895,get4 s31895 0) p31895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [12] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  intro h39 h44 h56 h64 h72 h80 h84 h103 h108 h120 h124 h126 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R (R Z7181 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z748,Z4422,Z748,Z748⟩,⟨(R Z1437 u60 60),(R Z5077 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2305 45),Z6055,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z162,Z3654,(R Z7412 u80 80),Z162⟩,⟨Z992,(R Z4740 u72 72),Z992,Z992⟩,⟨(R u93 Z1582 93),Z5229,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z6386,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z364,(R Z3979 u72 72),Z7588,Z364⟩,⟨Z1169,(R Z4829 u72 72),Z1169,Z1169⟩,⟨(R Z1843 u44 44),(R (R Z5402 u84 84) u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2779,(R Z6749 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z551,Z4162,(R (R Z7819 u44 44) u108 108),Z551⟩,⟨Z1322,(R (R Z4951 u84 84) u127 127),Z1322,Z1322⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5610,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z3045,(R Z6938 u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7234,(R u65 Z34 65)⟩,⟨Z787,Z4487,Z787,Z787⟩,⟨(R u29 Z1470 29),(R Z5126 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6134,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3712,(R (R (R Z7446 u44 44) u80 80) u108 108),(R u65 Z226 65)⟩,⟨Z1008,(R Z4761 u72 72),Z1008,Z1008⟩,⟨(R (R Z1657 u80 80) u128 128),Z5259,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2530 49),Z6470,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4015 u72 72),(R (R Z7645 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1193,(R Z4854 u72 72),Z1193,Z1193⟩,⟨(R Z1870 u108 108),Z5455,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2843 56),(R Z6787 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z573,Z4210,Z573,Z573⟩,⟨Z1353,(R Z4978 u127 127),Z1353,Z1353⟩,⟨(R u109 Z2110 109),(R Z5671 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z6979,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3539,(R (R (R Z7300 u44 44) u80 80) u108 108),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4552 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5156 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6210,Z2382,Z2382⟩⟩,⟨⟨Z290,Z3758,Z7492,Z290⟩,⟨Z1108,(R (R Z4784 u72 72) u84 84),Z1108,Z1108⟩,⟨Z1751,(R Z5302 u127 127),Z1751,Z1751⟩,⟨(R u49 Z2588 49),Z6554,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z497,(R Z4060 u84 84),(R (R Z7698 u44 44) u108 108),Z497⟩,⟨Z1209,(R Z4905 u84 84),Z1209,Z1209⟩,⟨Z1960,Z5510,Z1960,Z1960⟩,⟨(R u56 Z2859 56),Z6835,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4252 u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1384,Z5005,Z1384,Z1384⟩,⟨Z2182,(R Z5737 u127 127),Z2182,Z2182⟩,⟨Z3321,(R Z7070 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R (R Z7363 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z941,(R Z4671 u127 127),Z941,Z941⟩,⟨(R u93 Z1534 93),(R Z5201 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 Z2455 64),(R Z6309 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R Z347 u72 72),Z3857,(R (R Z7539 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1135,(R Z4806 u72 72),Z1135,Z1135⟩,⟨(R Z1813 u103 103),(R Z5347 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2647 56),Z6666,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z518,Z4122,(R (R Z7750 u44 44) u108 108),Z518⟩,⟨(R (R Z1251 u72 72) u120 120),Z4927,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z1989 39),(R Z5558 u127 127),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z6886 u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z693,Z4343,Z693,Z693⟩,⟨Z1408,(R Z5050 u127 127),Z1408,Z1408⟩,⟨Z2229,Z5907,Z2229,Z2229⟩,⟨Z3382,(R (R Z7111 u44 44) u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z7194 u80 80),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z4442,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1442,Z5091,Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R (R Z6074 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z166,Z3674,(R Z7419 u80 80),Z166⟩,⟨Z996,(R Z4745 u72 72),Z996,Z996⟩,⟨(R Z1604 u127 127),Z5237,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2512 113),Z6410,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z368,(R (R Z3986 u72 72) u84 84),Z7608,Z368⟩,⟨Z1173,(R (R Z4837 u72 72) u127 127),Z1173,Z1173⟩,⟨Z1850,Z5420,Z1850,Z1850⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6765,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z559,Z4171,(R (R Z7825 u44 44) u108 108),Z559⟩,⟨Z1330,Z4956,Z1330,Z1330⟩,⟨(R u56 Z2046 56),Z5620,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3087 124),Z6947,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,Z7251,(R u1 Z39 1)⟩,⟨Z791,Z4518,Z791,Z791⟩,⟨(R u29 Z1476 29),Z5133,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2336 45),Z6154,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z247,Z3718,(R Z7455 u80 80),Z247⟩,⟨Z1042,(R (R Z4768 u72 72) u84 84),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5267 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6502,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4030 u72 72),Z7661,(R u65 Z447 65)⟩,⟨Z1197,(R Z4863 u72 72),Z1197,Z1197⟩,⟨(R u109 Z1906 109),(R Z5463 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2847 56),Z6806,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z582,Z4216,Z582,Z582⟩,⟨Z1357,Z4982,Z1357,Z1357⟩,⟨Z2136,Z5688,Z2136,Z2136⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z6994 u44 44) u108 108),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z7308,Z88⟩,⟨Z897,(R Z4587 u127 127),Z897,Z897⟩,⟨(R u29 Z1502 29),Z5172,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6246,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3763,(R (R Z7505 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1117,(R (R Z4788 u72 72) u84 84),Z1117,Z1117⟩,⟨Z1759,(R Z5321 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2602 113),Z6586,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,Z4075,(R (R Z7712 u44 44) u108 108),Z501⟩,⟨Z1213,Z4910,Z1213,Z1213⟩,⟨Z1966,(R Z5520 u127 127),Z1966,Z1966⟩,⟨(R u113 Z2921 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4258 u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1389,Z5014,Z1389,Z1389⟩,⟨(R Z2186 u108 108),(R Z5760 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3335,(R Z7076 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R (R Z7377 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z960,(R Z4692 u127 127),Z960,Z960⟩,⟨(R u29 Z1554 29),Z5209,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6318 u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3875,(R (R Z7550 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1143,(R Z4813 u72 72),Z1143,Z1143⟩,⟨Z1818,(R Z5358 u84 84),Z1818,Z1818⟩,⟨(R (R Z2677 u84 84) u120 120),Z6719,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z531,(R Z4128 u84 84),Z7755,Z531⟩,⟨(R u29 Z1255 29),Z4932,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1999 39),(R Z5580 u127 127),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2988 124),Z6897,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z714,Z4378,Z714,Z714⟩,⟨Z1412,Z5060,Z1412,Z1412⟩,⟨(R Z2236 u108 108),Z5978,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3393,Z7120,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,Z7210,(R u65 Z25 65)⟩,⟨Z779,Z4452,Z779,Z779⟩,⟨(R u124 Z1449 124),(R Z5101 u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2318 109),Z6102,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3682,(R Z7428 u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z1000,(R (R Z4752 u72 72) u84 84),Z1000,Z1000⟩,⟨(R u64 Z1625 64),(R Z5246 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2516 113),Z6426,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z372,(R Z3994 u72 72),(R (R Z7616 u44 44) u108 108),Z372⟩,⟨Z1179,(R Z4842 u72 72),Z1179,Z1179⟩,⟨Z1857,Z5432,Z1857,Z1857⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6779 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z563,(R Z4190 u84 84),Z563,Z563⟩,⟨Z1341,Z4961,Z1341,Z1341⟩,⟨(R u56 Z2050 56),(R Z5637 u127 127),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6955,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R (R Z7273 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z795,Z4527,Z795,Z795⟩,⟨(R u93 Z1485 93),Z5141,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6171,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z262,Z3724,(R (R (R Z7468 u44 44) u80 80) u108 108),Z262⟩,⟨(R u93 Z1076 93),(R Z4772 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5272,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z6526,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z466,(R (R Z4047 u72 72) u127 127),(R (R Z7669 u44 44) u108 108),Z466⟩,⟨Z1201,(R (R Z4875 u72 72) u127 127),Z1201,Z1201⟩,⟨Z1931,(R Z5472 u127 127),Z1931,Z1931⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6812,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z589 u44 44),Z4227,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1369,Z4991,Z1369,Z1369⟩,⟨(R Z2159 u44 44),Z5710,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R (R Z7016 u44 44) u108 108),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,(R (R Z7336 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z926,Z4599,Z926,Z926⟩,⟨(R u29 Z1508 29),(R Z5182 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6266 u44 44) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z300,Z3799,(R (R Z7515 u44 44) u108 108),Z300⟩,⟨Z1122,(R (R Z4793 u72 72) u84 84),Z1122,Z1122⟩,⟨Z1763,(R Z5329 u84 84),Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z6614,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z508,Z4087,Z7719,Z508⟩,⟨(R u56 Z1217 56),Z4915,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1972,Z5533,Z1972,Z1972⟩,⟨(R Z2942 u125 125),(R (R Z6863 u44 44) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4270 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1396,Z5022,Z1396,Z1396⟩,⟨Z2205,Z5797,Z2205,Z2205⟩,⟨Z3352,(R (R Z7088 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3633,Z7384,Z139⟩,⟨Z982,(R Z4708 u127 127),Z982,Z982⟩,⟨(R u29 Z1564 29),Z5215,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6350,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z356,Z3883,Z7570,Z356⟩,⟨Z1147,(R Z4817 u72 72),Z1147,Z1147⟩,⟨Z1824,(R Z5368 u84 84),Z1824,Z1824⟩,⟨Z2734,(R Z6733 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z542,Z4138,(R (R Z7777 u44 44) u108 108),Z542⟩,⟨(R u93 Z1292 93),(R Z4939 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,(R Z5597 u127 127),Z2030,Z2030⟩,⟨Z3018,Z6905,Z3018,Z3018⟩⟩,⟨⟨(R Z720 u80 80),Z4383,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1416,Z5064,Z1416,Z1416⟩,⟨(R Z2240 u108 108),Z6006,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3399,(R (R Z7145 u44 44) u108 108),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3488,Z7222,(R u65 Z29 65)⟩,⟨Z783,Z4470,Z783,Z783⟩,⟨(R u124 Z1458 124),Z5116,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2324 109),Z6118,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3688,(R (R (R Z7437 u44 44) u80 80) u108 108),(R (R Z193 u72 72) u84 84)⟩,⟨Z1004,(R Z4756 u72 72),Z1004,Z1004⟩,⟨(R Z1653 u80 80),Z5252,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2521 113),Z6454,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z378,(R Z4007 u72 72),(R (R Z7636 u44 44) u108 108),Z378⟩,⟨Z1183,(R Z4849 u72 72),Z1183,Z1183⟩,⟨(R Z1866 u108 108),Z5444,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6783 u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z567,Z4202,Z567,Z567⟩,⟨Z1348,Z4970,Z1348,Z1348⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5662 u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6975 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,Z7283,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4535,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),Z5148,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z6187,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z270,Z3738,(R (R (R Z7472 u44 44) u80 80) u108 108),Z270⟩,⟨Z1091,(R Z4777 u72 72),Z1091,Z1091⟩,⟨Z1734,(R Z5284 u127 127),Z1734,Z1734⟩,⟨(R u113 Z2558 113),Z6539,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z478,Z4054,Z7674,Z478⟩,⟨(R u56 Z1205 56),(R Z4889 u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1947,Z5489,Z1947,Z1947⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6823,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z594,Z4235,Z594,Z594⟩,⟨Z1380,Z4997,Z1380,Z1380⟩,⟨Z2170,Z5719,Z2170,Z2170⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3577,Z7349,(R u1 Z103 1)⟩,⟨(R Z932 u84 84),(R Z4620 u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5195 u84 84),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2412 109),(R Z6298 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3830,(R (R Z7524 u44 44) u108 108),(R u39 Z320 39)⟩,⟨Z1128,(R Z4800 u72 72),Z1128,Z1128⟩,⟨Z1799,(R (R Z5339 u84 84) u127 127),Z1799,Z1799⟩,⟨(R u113 Z2616 113),(R (R Z6642 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z4103,(R (R Z7741 u44 44) u108 108),Z512⟩,⟨(R u56 Z1221 56),Z4923,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1976,(R Z5541 u127 127),Z1976,Z1976⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z6867 u44 44) u108 108),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4314,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1404,Z5036,Z1404,Z1404⟩,⟨(R Z2212 u44 44),(R Z5810 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3373,Z7099,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z158,Z3644,(R (R (R Z7404 u44 44) u80 80) u108 108),Z158⟩,⟨(R Z986 u84 84),(R Z4736 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1568 29),Z5224,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2499 49),Z6362,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z360,Z3887,(R (R Z7581 u44 44) u108 108),Z360⟩,⟨Z1158,(R (R Z4825 u72 72) u127 127),Z1158,Z1158⟩,⟨Z1831,(R (R Z5381 u84 84) u127 127),Z1831,Z1831⟩,⟨(R u126 Z2769 126),Z6740,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z546,Z4147,(R (R Z7797 u44 44) u108 108),Z546⟩,⟨Z1309,(R Z4943 u84 84),Z1309,Z1309⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5602,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3029 124),(R Z6932 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z729,Z4396,Z729,Z729⟩,⟨Z1424,(R Z5072 u127 127),Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R Z6042 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3434,(R (R Z7154 u44 44) u108 108),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R Z7188 u80 80),(R u1 Z18 1)⟩,⟨Z750,Z4426,Z750,Z750⟩,⟨(R Z1438 u60 60),(R Z5083 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2306 45),Z6062,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z163,Z3656,(R Z7415 u80 80),Z163⟩,⟨Z993,(R Z4741 u72 72),Z993,Z993⟩,⟨(R u93 Z1590 93),Z5230,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6394,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z365,(R Z3980 u72 72),Z7592,Z365⟩,⟨Z1170,(R Z4831 u72 72),Z1170,Z1170⟩,⟨Z1845,(R Z5403 u84 84),Z1845,Z1845⟩,⟨(R u126 Z2780 126),Z6750,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z555,Z4163,(R (R Z7821 u44 44) u108 108),Z555⟩,⟨Z1327,Z4952,Z1327,Z1327⟩,⟨(R u56 Z2042 56),Z5611,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3051 u127 127),(R Z6941 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3496,(R (R Z7241 u44 44) u108 108),Z35⟩,⟨Z788,(R Z4511 u127 127),Z788,Z788⟩,⟨(R u29 Z1472 29),Z5127,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z6138,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3713,(R Z7447 u80 80),(R u65 Z232 65)⟩,⟨Z1009,(R Z4762 u72 72),Z1009,Z1009⟩,⟨(R (R Z1658 u80 80) u128 128),Z5261,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2531 49),Z6478,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4016 u72 72),Z7647,(R u65 Z440 65)⟩,⟨Z1194,(R (R Z4858 u72 72) u127 127),Z1194,Z1194⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5457,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2844 56),(R Z6789 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z576,Z4211,Z576,Z576⟩,⟨Z1354,Z4979,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z5674,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z6984,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R Z7301 u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4553,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5158,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2383 45),Z6218,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z293,Z3759,(R (R Z7494 u44 44) u108 108),Z293⟩,⟨Z1111,(R (R Z4785 u72 72) u84 84),Z1111,Z1111⟩,⟨Z1752,(R Z5306 u127 127),Z1752,Z1752⟩,⟨(R u49 Z2589 49),Z6570,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z498,Z4062,Z7706,Z498⟩,⟨(R u56 Z1210 56),Z4906,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1961,Z5512,Z1961,Z1961⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (R Z6841 u44 44) u108 108),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4254 u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1385,Z5006,Z1385,Z1385⟩,⟨(R Z2183 u108 108),Z5738,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3325,(R Z7071 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R (R Z7370 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z944,(R Z4672 u127 127),Z944,Z944⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5202 u84 84),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2457 u44 44),(R Z6310 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3861,(R (R Z7546 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1137,(R Z4807 u72 72),Z1137,Z1137⟩,⟨(R Z1814 u103 103),(R (R Z5351 u84 84) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2652 u60 60),Z6694,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z519,Z4123,(R (R Z7751 u44 44) u108 108),Z519⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4928,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1994 39),Z5567,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z6887,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z694,Z4351,Z694,Z694⟩,⟨Z1409,(R Z5057 u84 84),Z1409,Z1409⟩,⟨Z2230,Z5939,Z2230,Z2230⟩,⟨Z3384,Z7112,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R (R (R Z7195 u44 44) u80 80) u108 108),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),Z4443,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u124 Z1443 124),Z5092,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2314 109),Z6078,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z167,Z3675,(R Z7423 u80 80),Z167⟩,⟨Z997,(R Z4746 u72 72),Z997,Z997⟩,⟨Z1606,Z5240,Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6414,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z369,(R (R Z3988 u72 72) u84 84),(R (R Z7612 u44 44) u108 108),Z369⟩,⟨Z1175,(R Z4838 u72 72),Z1175,Z1175⟩,⟨Z1851,Z5421,Z1851,Z1851⟩,⟨(R u56 Z2796 56),Z6767,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z560,(R Z4186 u127 127),(R (R Z7827 u44 44) u108 108),Z560⟩,⟨Z1332,Z4957,Z1332,Z1332⟩,⟨(R u56 Z2047 56),(R Z5624 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3093 124),Z6948,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R (R Z7258 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z792,Z4519,Z792,Z792⟩,⟨(R u29 Z1477 29),(R Z5137 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z6155,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z251,Z3719,(R Z7456 u80 80),Z251⟩,⟨(R u29 Z1044 29),(R Z4769 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5268,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6506 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4031 u72 72),Z7663,(R u65 Z452 65)⟩,⟨Z1198,(R (R Z4867 u72 72) u127 127),Z1198,Z1198⟩,⟨(R Z1920 u103 103),Z5464,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6807,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z586,Z4219,Z586,Z586⟩,⟨Z1359,Z4985,Z1359,Z1359⟩,⟨Z2156,(R Z5697 u127 127),Z2156,Z2156⟩,⟨(R u64 Z3216 64),Z6995,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R (R Z7313 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z906,(R Z4588 u127 127),Z906,Z906⟩,⟨(R u29 Z1503 29),Z5173,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6250,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3764,Z7506,(R Z297 u72 72)⟩,⟨Z1118,(R (R Z4789 u72 72) u84 84),Z1118,Z1118⟩,⟨Z1760,(R Z5322 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2603 113),Z6594,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z504,Z4079,(R (R Z7713 u44 44) u108 108),Z504⟩,⟨(R u56 Z1214 56),Z4911,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1969,Z5522,Z1969,Z1969⟩,⟨(R u113 Z2928 113),Z6852,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,(R Z4260 u84 84),Z618,Z618⟩,⟨Z1392,Z5015,Z1392,Z1392⟩,⟨Z2187,(R Z5773 u127 127),Z2187,Z2187⟩,⟨Z3337,(R Z7078 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R (R Z7378 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z962,(R Z4705 u127 127),Z962,Z962⟩,⟨(R u29 Z1555 29),Z5211,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (R Z6322 u44 44) u80 80) u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3880,Z7552,(R Z352 u103 103)⟩,⟨Z1144,(R Z4814 u72 72),Z1144,Z1144⟩,⟨Z1819,(R (R Z5362 u84 84) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z6723,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z536,Z4132,Z7760,Z536⟩,⟨(R u93 Z1281 93),(R Z4936 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2001 39),Z5587,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u126 Z2990 126),(R Z6902 u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z715,Z4379,Z715,Z715⟩,⟨Z1413,Z5061,Z1413,Z1413⟩,⟨(R Z2237 u108 108),Z5982,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3394,Z7124,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7211,(R u65 Z26 65)⟩,⟨Z780,(R Z4466 u127 127),Z780,Z780⟩,⟨Z1451,Z5104,Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z6106,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3683,(R Z7429 u80 80),(R Z189 u72 72)⟩,⟨Z1001,(R Z4753 u72 72),Z1001,Z1001⟩,⟨Z1627,Z5247,Z1627,Z1627⟩,⟨(R u113 Z2517 113),Z6434,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z373,(R Z3996 u72 72),Z7618,Z373⟩,⟨Z1180,(R Z4843 u72 72),Z1180,Z1180⟩,⟨Z1860,Z5434,Z1860,Z1860⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6780 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z564,(R Z4192 u84 84),Z564,Z564⟩,⟨Z1343,(R Z4965 u127 127),Z1343,Z1343⟩,⟨Z2067,(R Z5646 u127 127),Z2067,Z2067⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6960,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R (R Z7274 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z796,Z4530,Z796,Z796⟩,⟨(R u93 Z1486 93),Z5142,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6178,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z263,Z3733,(R (R (R Z7469 u44 44) u80 80) u108 108),Z263⟩,⟨(R u93 Z1077 93),(R Z4773 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5276 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z6534,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z471,(R (R Z4048 u72 72) u127 127),(R (R Z7670 u44 44) u108 108),Z471⟩,⟨Z1202,(R Z4883 u72 72),Z1202,Z1202⟩,⟨Z1937,Z5474,Z1937,Z1937⟩,⟨(R u56 Z2852 56),Z6818,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z590 u44 44),Z4230,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1370,Z4992,Z1370,Z1370⟩,⟨(R Z2160 u44 44),Z5712,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u64 Z3274 64),(R (R Z7017 u44 44) u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,Z7337,(R u1 Z99 1)⟩,⟨Z927,Z4603,Z927,Z927⟩,⟨(R u93 Z1527 93),(R Z5186 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6270,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z308,Z3813,Z7517,Z308⟩,⟨Z1124,(R (R Z4794 u72 72) u84 84),Z1124,Z1124⟩,⟨Z1765,(R Z5333 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z509,Z4088,Z7723,Z509⟩,⟨Z1218,Z4916,Z1218,Z1218⟩,⟨Z1973,Z5535,Z1973,Z1973⟩,⟨Z2946,(R (R Z6864 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4272 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1400,Z5023,Z1400,Z1400⟩,⟨Z2209,(R Z5801 u127 127),Z2209,Z2209⟩,⟨Z3355,Z7089,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7398 u80 80),Z141⟩,⟨(R Z983 u84 84),(R Z4733 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1565 29),Z5217,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z6353,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z357,Z3884,(R (R Z7571 u44 44) u108 108),Z357⟩,⟨Z1148,(R Z4819 u72 72),Z1148,Z1148⟩,⟨Z1825,(R (R Z5372 u84 84) u127 127),Z1825,Z1825⟩,⟨(R u56 Z2750 56),Z6734,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z543,Z4142,(R (R Z7778 u44 44) u108 108),Z543⟩,⟨(R u93 Z1293 93),(R Z4940 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2032 39),Z5598,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z3023 u60 60),(R (R Z6910 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4386,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1418,Z5066,Z1418,Z1418⟩,⟨Z2241,Z6014,Z2241,Z2241⟩,⟨Z3401,Z7148,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,Z7223,(R u65 Z30 65)⟩,⟨Z784,Z4471,Z784,Z784⟩,⟨(R Z1460 u84 84),Z5117,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2326 109),Z6122,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z194,Z3707,(R Z7438 u80 80),Z194⟩,⟨Z1005,(R Z4757 u72 72),Z1005,Z1005⟩,⟨(R Z1654 u128 128),Z5253,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2522,Z6458,Z2522,Z2522⟩⟩,⟨⟨Z379,(R Z4008 u72 72),Z7637,Z379⟩,⟨Z1184,(R Z4850 u72 72),Z1184,Z1184⟩,⟨Z1867,Z5449,Z1867,Z1867⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6784 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z568,Z4203,Z568,Z568⟩,⟨Z1349,Z4972,Z1349,Z1349⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5663,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6976,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R Z7293 u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1491 93),Z5150,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6198,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z281,Z3739,(R Z7475 u80 80),Z281⟩,⟨Z1095,(R Z4778 u72 72),Z1095,Z1095⟩,⟨Z1735,Z5292,Z1735,Z1735⟩,⟨Z2575,(R (R Z6541 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z486,Z4055,Z7688,Z486⟩,⟨Z1206,(R (R Z4893 u72 72) u127 127),Z1206,Z1206⟩,⟨Z1948,(R Z5493 u127 127),Z1948,Z1948⟩,⟨(R u56 Z2856 56),Z6825,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z599,Z4236,Z599,Z599⟩,⟨Z1381,(R Z5001 u127 127),Z1381,Z1381⟩,⟨Z2171,Z5720,Z2171,Z2171⟩,⟨Z3318,(R (R Z7061 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R Z7355 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R Z933 u84 84),Z4651,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1531 93),(R Z5197 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R Z6301 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z321,Z3847,Z7526,Z321⟩,⟨Z1131,(R Z4802 u72 72),Z1131,Z1131⟩,⟨Z1801,(R Z5340 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2617 113),(R (R Z6646 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z513,Z4104,Z7743,Z513⟩,⟨Z1229,Z4924,Z1229,Z1229⟩,⟨(R u39 Z1983 39),Z5545,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6869,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨Z1405,Z5037,Z1405,Z1405⟩,⟨(R Z2213 u44 44),(R Z5842 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3375,Z7101,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3649,(R Z7405 u80 80),Z159⟩,⟨Z988,(R Z4737 u72 72),Z988,Z988⟩,⟨(R u29 Z1569 29),Z5225,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z6366,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z361,(R Z3974 u72 72),Z7582,Z361⟩,⟨Z1160,(R Z4826 u72 72),Z1160,Z1160⟩,⟨Z1834,(R Z5385 u84 84),Z1834,Z1834⟩,⟨Z2770,(R (R Z6741 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z547,Z4148,(R (R Z7798 u44 44) u108 108),Z547⟩,⟨Z1310,(R Z4945 u84 84),Z1310,Z1310⟩,⟨(R u39 Z2037 39),Z5603,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3033 124),(R Z6933 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z745,Z4403,Z745,Z745⟩,⟨Z1425,(R Z5073 u84 84),Z1425,Z1425⟩,⟨(R u45 Z2300 45),Z6046,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3437,(R (R Z7156 u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R Z7189 u80 80),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4431,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1439 u60 60),(R (R Z5087 u84 84) u127 127),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2308 45),Z6066,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z164,Z3671,(R (R (R Z7416 u44 44) u80 80) u108 108),Z164⟩,⟨Z994,(R Z4742 u72 72),Z994,Z994⟩,⟨(R u93 Z1591 93),(R Z5234 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6402,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z366,(R Z3983 u72 72),(R (R Z7598 u44 44) u108 108),Z366⟩,⟨Z1171,(R Z4832 u72 72),Z1171,Z1171⟩,⟨Z1847,(R (R Z5407 u84 84) u127 127),Z1847,Z1847⟩,⟨(R Z2783 u120 120),(R (R Z6757 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z556,Z4167,(R (R Z7823 u44 44) u108 108),Z556⟩,⟨Z1328,Z4953,Z1328,Z1328⟩,⟨(R u56 Z2044 56),(R Z5616 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3080 124),(R Z6942 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7244,(R u1 Z36 1)⟩,⟨Z789,Z4515,Z789,Z789⟩,⟨(R u29 Z1473 29),Z5128,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R (R Z6142 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3715,(R Z7453 u80 80),(R u65 Z233 65)⟩,⟨Z1014,(R Z4763 u72 72),Z1014,Z1014⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5262,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6486,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4022 u72 72),(R (R Z7653 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1195,(R Z4859 u72 72),Z1195,Z1195⟩,⟨(R u45 Z1879 45),Z5458,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6794,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z577,Z4212,Z577,Z577⟩,⟨Z1355,Z4980,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5675,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z6988,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R Z7303 u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4556,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,Z5160,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6238,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3760,Z7496,(R Z294 u72 72)⟩,⟨Z1114,(R (R Z4786 u72 72) u84 84),Z1114,Z1114⟩,⟨Z1755,(R Z5313 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z499,Z4070,Z7707,Z499⟩,⟨(R u56 Z1211 56),Z4907,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1962,Z5514,Z1962,Z1962⟩,⟨(R u56 Z2863 56),Z6843,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4256 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1386,Z5007,Z1386,Z1386⟩,⟨(R Z2184 u108 108),(R Z5742 u127 127),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3328,(R Z7074 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,Z7373,(R u65 Z125 65)⟩,⟨Z957,(R Z4690 u127 127),Z957,Z957⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5203 u84 84),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6311 u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3866,(R (R Z7547 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1140,(R Z4808 u72 72),Z1140,Z1140⟩,⟨Z1815,(R Z5352 u84 84),Z1815,Z1815⟩,⟨(R u124 Z2662 124),Z6714,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z522,Z4124,(R (R Z7752 u44 44) u108 108),Z522⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4930,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1996 39),(R Z5571 u127 127),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2986 124),Z6889,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z695,(R Z4366 u127 127),Z695,Z695⟩,⟨Z1410,Z5058,Z1410,Z1410⟩,⟨Z2232,Z5954,Z2232,Z2232⟩,⟨Z3385,Z7114,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7198 u80 80),(R u65 Z23 65)⟩,⟨Z776,Z4446,Z776,Z776⟩,⟨Z1445,Z5096,Z1445,Z1445⟩,⟨(R u109 Z2315 109),Z6085,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z176,Z3679,(R Z7426 u80 80),Z176⟩,⟨Z998,(R (R Z4750 u72 72) u127 127),Z998,Z998⟩,⟨Z1623,Z5241,Z1623,Z1623⟩,⟨(R u113 Z2514 113),Z6418,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z370,(R Z3990 u72 72),(R (R Z7613 u44 44) u108 108),Z370⟩,⟨Z1177,(R Z4839 u72 72),Z1177,Z1177⟩,⟨Z1854,Z5426,Z1854,Z1854⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z6772 u44 44) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z561,(R Z4187 u127 127),Z561,Z561⟩,⟨Z1333,Z4959,Z1333,Z1333⟩,⟨Z2048,Z5632,Z2048,Z2048⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z6952 u44 44) u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R (R Z7265 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z793,Z4520,Z793,Z793⟩,⟨(R u29 Z1483 29),Z5138,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z6158,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z255,Z3721,(R (R (R Z7461 u44 44) u80 80) u108 108),Z255⟩,⟨Z1065,(R Z4770 u72 72),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5270,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z6510,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z455,(R Z4032 u72 72),(R (R Z7667 u44 44) u108 108),Z455⟩,⟨Z1199,(R Z4869 u72 72),Z1199,Z1199⟩,⟨Z1924,Z5467,Z1924,Z1924⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6810,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z587 u44 44),Z4220,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1360,Z4986,Z1360,Z1360⟩,⟨(R Z2157 u44 44),(R Z5701 u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3237,(R (R Z7002 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3568,(R (R Z7325 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z907,Z4594,Z907,Z907⟩,⟨(R u29 Z1505 29),(R Z5177 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),Z6258,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z298,Z3765,Z7507,Z298⟩,⟨Z1119,(R (R Z4790 u72 72) u84 84),Z1119,Z1119⟩,⟨Z1761,(R (R Z5326 u84 84) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z506,Z4083,(R (R Z7714 u44 44) u108 108),Z506⟩,⟨Z1215,Z4912,Z1215,Z1215⟩,⟨Z1970,Z5527,Z1970,Z1970⟩,⟨(R u113 Z2934 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4262 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1394,Z5016,Z1394,Z1394⟩,⟨(R Z2188 u108 108),(R Z5778 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3339,Z7082,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R (R Z7379 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z979,(R Z4706 u127 127),Z979,Z979⟩,⟨(R u29 Z1556 29),Z5212,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z6326 u80 80),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z354,Z3881,Z7553,Z354⟩,⟨Z1145,(R Z4815 u72 72),Z1145,Z1145⟩,⟨Z1821,(R Z5363 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z539,Z4134,(R (R Z7769 u44 44) u108 108),Z539⟩,⟨(R u93 Z1286 93),(R Z4937 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2002 39),Z5588,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u126 Z2991 126),Z6903,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z718 u80 80),Z4381,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1414,Z5062,Z1414,Z1414⟩,⟨(R Z2238 u108 108),Z5986,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3395,(R (R Z7130 u44 44) u108 108),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,Z7213,(R u65 Z27 65)⟩,⟨Z781,(R Z4467 u127 127),Z781,Z781⟩,⟨(R u124 Z1452 124),Z5110,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2321 109),(R Z6110 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3684,(R Z7430 u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨Z1002,(R Z4754 u72 72),Z1002,Z1002⟩,⟨Z1637,Z5248,Z1637,Z1637⟩,⟨(R u113 Z2518 113),Z6442,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z375,(R Z3998 u72 72),Z7619,Z375⟩,⟨Z1181,(R Z4844 u72 72),Z1181,Z1181⟩,⟨Z1863,Z5438,Z1863,Z1863⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6781 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z565,Z4194,Z565,Z565⟩,⟨Z1344,Z4968,Z1344,Z1344⟩,⟨(R (R Z2077 u103 103) u120 120),Z5653,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6971,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R (R Z7276 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z797,Z4531,Z797,Z797⟩,⟨(R u93 Z1487 93),Z5143,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z6182,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z267,Z3735,(R (R (R Z7470 u44 44) u80 80) u108 108),Z267⟩,⟨(R u93 Z1082 93),(R Z4774 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,Z5278,Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z6537,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z472,Z4050,(R (R Z7671 u44 44) u108 108),Z472⟩,⟨Z1203,(R Z4884 u72 72),Z1203,Z1203⟩,⟨Z1945,Z5476,Z1945,Z1945⟩,⟨(R u56 Z2853 56),Z6821,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z591 u44 44),Z4231,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1375,Z4993,Z1375,Z1375⟩,⟨Z2161,(R Z5716 u127 127),Z2161,Z2161⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (R Z7018 u44 44) u108 108),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,Z7339,(R u1 Z100 1)⟩,⟨(R Z930 u84 84),(R Z4618 u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1528 93),(R Z5193 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z6278,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3823,Z7518,(R u39 Z309 39)⟩,⟨Z1125,(R (R (R Z4798 u72 72) u84 84) u127 127),Z1125,Z1125⟩,⟨(R u39 Z1770 39),(R Z5334 u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2614 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z510,Z4094,(R (R Z7734 u44 44) u108 108),Z510⟩,⟨(R u56 Z1219 56),(R Z4920 u127 127),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1974,Z5536,Z1974,Z1974⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6865 u44 44) u108 108),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4296 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1401,Z5024,Z1401,Z1401⟩,⟨(R Z2210 u44 44),Z5802,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3357,Z7091,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z150,Z3641,(R Z7399 u80 80),Z150⟩,⟨(R Z984 u84 84),(R Z4734 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1566 29),(R Z5221 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),Z6354,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z358,Z3885,Z7572,Z358⟩,⟨Z1154,(R Z4820 u72 72),Z1154,Z1154⟩,⟨Z1828,(R Z5376 u84 84),Z1828,Z1828⟩,⟨(R Z2759 u62 62),Z6735,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z544,Z4143,(R (R Z7779 u44 44) u108 108),Z544⟩,⟨Z1304,(R Z4941 u84 84),Z1304,Z1304⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5599,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z3025,Z6913,Z3025,Z3025⟩⟩,⟨⟨Z722,Z4388,Z722,Z722⟩,⟨Z1419,Z5067,Z1419,Z1419⟩,⟨(R u45 Z2297 45),Z6030,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3427,(R (R Z7152 u44 44) u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3491,Z7225,(R u65 Z31 65)⟩,⟨Z785,Z4475,Z785,Z785⟩,⟨(R u29 Z1468 29),Z5121,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6126,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u1 Z195 1),Z3708,(R Z7440 u80 80),(R u1 Z195 1)⟩,⟨Z1006,(R Z4758 u72 72),Z1006,Z1006⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5257 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2525 49),Z6462,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4011 u72 72),Z7638,(R u1 Z408 1)⟩,⟨Z1186,(R Z4852 u72 72),Z1186,Z1186⟩,⟨(R Z1868 u108 108),(R Z5453 u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2841 56),(R Z6785 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z570,Z4206,Z570,Z570⟩,⟨Z1350,Z4973,Z1350,Z1350⟩,⟨(R (R Z2082 u72 72) u120 120),Z5666,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6977,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R Z7295 u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4550 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1493 93),Z5151,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6202,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z282,Z3741,Z7489,Z282⟩,⟨Z1102,(R Z4779 u72 72),Z1102,Z1102⟩,⟨Z1736,Z5293,Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R (R Z6542 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z488,Z4056,Z7689,Z488⟩,⟨Z1207,(R (R Z4897 u72 72) u127 127),Z1207,Z1207⟩,⟨Z1950,(R Z5498 u127 127),Z1950,Z1950⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z6832 u44 44) u108 108),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z605,(R Z4250 u127 127),Z605,Z605⟩,⟨Z1382,Z5002,Z1382,Z1382⟩,⟨Z2179,(R Z5724 u127 127),Z2179,Z2179⟩,⟨Z3319,(R Z7068 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,Z7356,(R u65 Z115 65)⟩,⟨Z934,Z4655,Z934,Z934⟩,⟨(R u93 Z1532 93),(R Z5198 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,(R Z6302 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z340,Z3854,(R (R Z7532 u44 44) u108 108),Z340⟩,⟨Z1133,(R Z4803 u72 72),Z1133,Z1133⟩,⟨Z1811,(R Z5341 u84 84),Z1811,Z1811⟩,⟨Z2626,Z6658,Z2626,Z2626⟩⟩,⟨⟨Z515,(R Z4119 u127 127),(R (R Z7748 u44 44) u108 108),Z515⟩,⟨(R (R Z1248 u72 72) u84 84),Z4925,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z1984 39),(R Z5550 u127 127),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2976 124),Z6870,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z682,Z4326,Z682,Z682⟩,⟨Z1406,(R Z5041 u127 127),Z1406,Z1406⟩,⟨(R Z2214 u44 44),(R Z5846 u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3376,Z7107,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z160,Z3652,(R Z7406 u80 80),Z160⟩,⟨Z990,(R Z4738 u72 72),Z990,Z990⟩,⟨(R u93 Z1580 93),Z5226,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R (R Z6374 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z362,(R Z3976 u72 72),Z7583,Z362⟩,⟨Z1165,(R Z4827 u72 72),Z1165,Z1165⟩,⟨Z1837,(R (R Z5389 u84 84) u127 127),Z1837,Z1837⟩,⟨(R u126 Z2777 126),Z6742,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z548,Z4151,(R (R Z7799 u44 44) u108 108),Z548⟩,⟨Z1315,(R Z4946 u84 84),Z1315,Z1315⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z5607 u127 127),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3034 124),(R Z6934 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z746,(R Z4418 u127 127),Z746,Z746⟩,⟨Z1427,(R Z5074 u84 84),Z1427,Z1427⟩,⟨(R u45 Z2302 45),Z6050,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3439,Z7159,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z7190 u80 80),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z4434,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1440,Z5089,Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z6070,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z165,Z3672,(R Z7417 u80 80),Z165⟩,⟨Z995,(R Z4744 u72 72),Z995,Z995⟩,⟨(R u93 Z1593 93),Z5236,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z367,(R Z3984 u72 72),Z7606,Z367⟩,⟨Z1172,(R Z4833 u72 72),Z1172,Z1172⟩,⟨Z1848,(R (R Z5411 u84 84) u127 127),Z1848,Z1848⟩,⟨Z2787,(R Z6764 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z557,Z4170,(R (R Z7824 u44 44) u108 108),Z557⟩,⟨Z1329,Z4955,Z1329,Z1329⟩,⟨Z2045,Z5619,Z2045,Z2045⟩,⟨(R u124 Z3082 124),(R Z6943 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R (R Z7250 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z790,Z4516,Z790,Z790⟩,⟨(R u29 Z1474 29),Z5132,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),Z6146,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z244,Z3716,(R (R (R Z7454 u44 44) u80 80) u108 108),Z244⟩,⟨Z1015,(R (R Z4767 u72 72) u127 127),Z1015,Z1015⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5263,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6498,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4023 u72 72),(R (R Z7660 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1196,(R Z4862 u72 72),Z1196,Z1196⟩,⟨(R u109 Z1905 109),Z5459,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2846 56),(R (R Z6799 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z579,Z4215,Z579,Z579⟩,⟨Z1356,Z4981,Z1356,Z1356⟩,⟨Z2133,(R Z5679 u127 127),Z2133,Z2133⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z6990,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,(R Z7305 u80 80),(R u65 Z71 65)⟩,⟨Z894,Z4563,Z894,Z894⟩,⟨(R u29 Z1501 29),(R Z5164 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6242,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3761,Z7501,(R Z295 u72 72)⟩,⟨Z1116,(R (R Z4787 u72 72) u84 84),Z1116,Z1116⟩,⟨Z1756,(R Z5316 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2591 49),Z6578,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,Z4071,Z7708,Z500⟩,⟨Z1212,Z4908,Z1212,Z1212⟩,⟨Z1963,Z5516,Z1963,Z1963⟩,⟨(R u49 Z2895 49),Z6844,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4257 u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1388,(R Z5011 u127 127),Z1388,Z1388⟩,⟨(R Z2185 u108 108),(R Z5746 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3333,(R (R (R Z7075 u44 44) u80 80) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z7375,(R u65 Z126 65)⟩,⟨Z959,(R Z4691 u127 127),Z959,Z959⟩,⟨Z1553,(R (R Z5207 u84 84) u127 127),Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6314 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3868,(R (R Z7548 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1142,(R (R Z4812 u72 72) u127 127),Z1142,Z1142⟩,⟨(R Z1817 u103 103),(R Z5357 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2668 124),(R Z6716 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z524,(R Z4126 u84 84),Z7754,Z524⟩,⟨Z1254,Z4931,Z1254,Z1254⟩,⟨(R u39 Z1998 39),(R Z5576 u127 127),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2987 124),Z6893,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z696,(R Z4367 u127 127),Z696,Z696⟩,⟨Z1411,Z5059,Z1411,Z1411⟩,⟨Z2235,(R Z5970 u80 80),Z2235,Z2235⟩,⟨Z3392,Z7116,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7203,(R u65 Z24 65)⟩,⟨Z778,Z4450,Z778,Z778⟩,⟨(R u124 Z1446 124),Z5097,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2317 109),Z6086,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z182,Z3680,(R (R (R Z7427 u44 44) u80 80) u108 108),Z182⟩,⟨Z999,(R Z4751 u72 72),Z999,Z999⟩,⟨(R u64 Z1624 64),Z5242,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2515 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z371,(R Z3991 u72 72),(R (R Z7614 u44 44) u108 108),Z371⟩,⟨Z1178,(R Z4840 u72 72),Z1178,Z1178⟩,⟨Z1856,(R Z5430 u127 127),Z1856,Z1856⟩,⟨(R u39 Z2807 39),Z6775,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z562,(R Z4188 u127 127),Z562,Z562⟩,⟨Z1335,Z4960,Z1335,Z1335⟩,⟨(R u56 Z2049 56),Z5633,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6954,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R (R Z7272 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z794,Z4526,Z794,Z794⟩,⟨(R u93 Z1484 93),Z5139,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6162,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z261,Z3722,(R Z7464 u80 80),Z261⟩,⟨(R u93 Z1070 93),(R Z4771 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5271,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z6518,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z459,(R (R Z4046 u72 72) u127 127),(R (R Z7668 u44 44) u108 108),Z459⟩,⟨Z1200,(R Z4871 u72 72),Z1200,Z1200⟩,⟨Z1925,Z5468,Z1925,Z1925⟩,⟨(R u56 Z2850 56),(R (R Z6811 u44 44) u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z588 u44 44),Z4226,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1368,(R Z4990 u127 127),Z1368,Z1368⟩,⟨(R Z2158 u44 44),Z5708,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (R Z7009 u44 44) u108 108),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,Z7335,(R u1 Z91 1)⟩,⟨Z908,Z4595,Z908,Z908⟩,⟨(R u29 Z1506 29),Z5178,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),Z6262,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3794,Z7508,(R Z299 u72 72)⟩,⟨Z1121,(R (R Z4792 u72 72) u84 84),Z1121,Z1121⟩,⟨Z1762,(R Z5327 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2605 113),Z6606,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z507,Z4086,Z7718,Z507⟩,⟨(R u56 Z1216 56),Z4914,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1971,(R Z5531 u127 127),Z1971,Z1971⟩,⟨(R u113 Z2939 113),Z6857,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4266 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1395,(R Z5020 u127 127),Z1395,Z1395⟩,⟨Z2189,(R Z5782 u127 127),Z2189,Z2189⟩,⟨Z3351,Z7083,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R Z7381 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z980,(R Z4707 u127 127),Z980,Z980⟩,⟨(R u29 Z1557 29),Z5213,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z6334 u80 80),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z355,Z3882,Z7567,Z355⟩,⟨Z1146,(R Z4816 u72 72),Z1146,Z1146⟩,⟨Z1822,(R Z5364 u84 84),Z1822,Z1822⟩,⟨(R Z2731 u125 125),Z6727,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z541,Z4136,(R (R Z7776 u44 44) u108 108),Z541⟩,⟨(R u93 Z1287 93),(R Z4938 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2003 39),Z5593,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2999,Z6904,Z2999,Z2999⟩⟩,⟨⟨(R Z719 u80 80),Z4382,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1415,Z5063,Z1415,Z1415⟩,⟨(R Z2239 u108 108),(R (R Z6002 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3397,(R (R Z7138 u44 44) u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3472,Z7221,(R u65 Z28 65)⟩,⟨Z782,(R Z4468 u127 127),Z782,Z782⟩,⟨(R u124 Z1455 124),(R Z5114 u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3686,(R Z7436 u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨Z1003,(R Z4755 u72 72),Z1003,Z1003⟩,⟨Z1643,Z5251,Z1643,Z1643⟩,⟨(R u113 Z2519 113),Z6450,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z377,(R Z4006 u72 72),Z7635,Z377⟩,⟨Z1182,(R (R Z4848 u72 72) u127 127),Z1182,Z1182⟩,⟨(R Z1865 u108 108),(R Z5442 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6782 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z566,Z4200,Z566,Z566⟩,⟨Z1347,Z4969,Z1347,Z1347⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5658,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6974,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,Z7281,(R u65 Z63 65)⟩,⟨Z798,Z4534,Z798,Z798⟩,⟨(R u93 Z1489 93),(R Z5147 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6186,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z268,Z3737,(R (R (R Z7471 u44 44) u80 80) u108 108),Z268⟩,⟨(R u93 Z1083 93),(R Z4775 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,Z5280,Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z6538,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z475,Z4051,Z7673,Z475⟩,⟨Z1204,(R (R Z4888 u72 72) u127 127),Z1204,Z1204⟩,⟨Z1946,(R Z5480 u127 127),Z1946,Z1946⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R Z6822 u44 44) u108 108),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z593,Z4234,Z593,Z593⟩,⟨Z1376,Z4995,Z1376,Z1376⟩,⟨(R Z2162 u44 44),Z5718,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u64 (R (R Z3287 u60 60) u62 62) 64),Z7039,(R u64 (R (R Z3287 u60 60) u62 62) 64),(R u64 (R (R Z3287 u60 60) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,(R (R Z7346 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R Z931 u84 84),(R Z4619 u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1529 93),(R Z5194 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R Z6294 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u39 Z310 39),Z3829,Z7522,(R u39 Z310 39)⟩,⟨Z1127,(R Z4799 u72 72),Z1127,Z1127⟩,⟨Z1789,(R Z5335 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z511,Z4095,Z7737,Z511⟩,⟨(R u56 Z1220 56),(R Z4921 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1975,Z5537,Z1975,Z1975⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z6866 u44 44) u108 108),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4311 u84 84) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1403,(R Z5028 u127 127),Z1403,Z1403⟩,⟨(R Z2211 u44 44),(R Z5806 u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3372,Z7095,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z156,Z3642,(R Z7400 u80 80),Z156⟩,⟨(R Z985 u84 84),(R (R Z4735 u72 72) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1567 29),Z5222,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),Z6358,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z359,Z3886,Z7580,Z359⟩,⟨Z1155,(R Z4821 u72 72),Z1155,Z1155⟩,⟨Z1830,(R Z5377 u84 84),Z1830,Z1830⟩,⟨(R u126 Z2768 126),Z6736,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z545,Z4146,Z7783,Z545⟩,⟨Z1307,(R Z4942 u84 84),Z1307,Z1307⟩,⟨(R u39 Z2034 39),Z5601,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z3028 124),(R Z6917 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z724,Z4395,Z724,Z724⟩,⟨Z1421,Z5068,Z1421,Z1421⟩,⟨(R u45 Z2298 45),Z6038,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3433,(R (R Z7153 u44 44) u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3493,Z7227,(R u65 Z32 65)⟩,⟨Z786,Z4479,Z786,Z786⟩,⟨(R u29 Z1469 29),Z5122,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z6130,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R Z7444 u80 80),(R u65 Z221 65)⟩,⟨Z1007,(R Z4759 u72 72),Z1007,Z1007⟩,⟨(R (R Z1656 u80 80) u128 128),Z5258,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2526 49),(R (R Z6466 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z429,(R Z4012 u72 72),Z7639,Z429⟩,⟨Z1187,(R Z4853 u72 72),Z1187,Z1187⟩,⟨(R Z1869 u108 108),Z5454,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z571,Z4207,Z571,Z571⟩,⟨Z1351,Z4974,Z1351,Z1351⟩,⟨(R u45 Z2084 45),Z5667,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z3202 126),Z6978,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3538,(R Z7296 u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4551 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1494 93),Z5152,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6206 u44 44) u108 108),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z283,Z3756,Z7491,Z283⟩,⟨Z1107,(R (R Z4783 u72 72) u127 127),Z1107,Z1107⟩,⟨Z1749,(R Z5297 u127 127),Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6546,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z496,(R Z4058 u84 84),(R (R Z7690 u44 44) u108 108),Z496⟩,⟨(R u56 Z1208 56),Z4904,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1951,(R Z5502 u127 127),Z1951,Z1951⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6833,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4251 u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1383,Z5003,Z1383,Z1383⟩,⟨Z2180,Z5733,Z2180,Z2180⟩,⟨Z3320,(R Z7069 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,Z7357,(R u65 Z116 65)⟩,⟨Z936,(R Z4670 u127 127),Z936,Z936⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5199 u84 84),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u64 Z2451 64),(R Z6303 u80 80),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z343,Z3856,Z7533,Z343⟩,⟨Z1134,(R Z4804 u72 72),Z1134,Z1134⟩,⟨(R Z1812 u103 103),(R Z5343 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z6662,Z2628,Z2628⟩⟩,⟨⟨Z517,(R Z4120 u127 127),(R (R Z7749 u44 44) u108 108),Z517⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4926,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1987 39),Z5554,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6884,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z692,Z4342,Z692,Z692⟩,⟨Z1407,(R Z5046 u127 127),Z1407,Z1407⟩,⟨Z2215,Z5899,Z2215,Z2215⟩,⟨Z3378,Z7110,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z161,Z3653,(R Z7411 u80 80),Z161⟩,⟨Z991,(R Z4739 u72 72),Z991,Z991⟩,⟨(R u93 Z1581 93),Z5228,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6378,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z363,(R Z3978 u72 72),Z7584,Z363⟩,⟨Z1167,(R Z4828 u72 72),Z1167,Z1167⟩,⟨(R Z1840 u44 44),(R Z5398 u84 84),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u126 Z2778 126),Z6744,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z550,Z4156,(R (R Z7818 u44 44) u108 108),Z550⟩,⟨Z1321,(R Z4947 u84 84),Z1321,Z1321⟩,⟨(R u39 Z2039 39),Z5608,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3035 124),(R Z6935 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z747,(R Z4420 u127 127),Z747,Z747⟩,⟨Z1430,(R Z5075 u84 84),Z1430,Z1430⟩,⟨(R u45 Z2303 45),Z6054,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3451,(R Z7173 u80 80),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31895 ok31895)
